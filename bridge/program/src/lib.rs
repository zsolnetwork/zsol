//! SOL escrow for the bridge. The same program runs on both sides, under two different program ids:
//! * on Solana mainnet it holds deposits (`supply` 0). Deposit = bridge in, Release = bridge home.
//! * on our chain it holds the reserve (`supply` = the coins set aside at genesis). Release = credit
//!   a mainnet deposit, Deposit = send coins back. No key can move the reserve: only M of N
//!   attestors, through Release.
//!
//! The two ids must differ. A release signed for one chain could otherwise be valid on the other.
//!
//! Trust, stated plainly:
//! * Whoever controls M of the N attestor keys can release SOL from the vault, up to the limits
//!   below. The program cannot see our chain; it only counts attestor signatures.
//! * Whoever holds the program's upgrade authority can replace this code, and so everything it
//!   protects. That is a trust point until the authority is handed to a multisig or removed.
//! * The admin can pause, lower limits at once, and propose new attestors or higher limits, which
//!   take effect only after the timelock. There is no instruction that pays the admin.
//!
//! First byte of instruction data is the tag, the rest is little-endian fixed fields.
//!
//! | tag | name             | data                                            | accounts |
//! |-----|------------------|-------------------------------------------------|----------|
//! | 0   | Init             | admin 32, timelock i64, per_tx, per_day, cap, supply u64, m, n, keys | upgrade authority (s,w), config w, vault w, program data, system |
//! | 1   | Deposit          | lamports u64, dest 32                           | depositor (s,w), config w, vault w, system |
//! | 2   | Release          | withdrawal id 32, lamports u64                  | payer (s,w), config w, vault w, record w, dest w, system, attestors (s)... |
//! | 3   | SetPaused        | flags (1 deposits, 2 releases)                  | admin (s), config w |
//! | 4   | ProposeAttestors | m, n, keys                                      | admin (s), config w |
//! | 5   | ApplyAttestors   |                                                 | config w |
//! | 6   | SetLimits        | per_tx, per_day, cap u64                        | admin (s), config w |
//! | 7   | ApplyLimits      |                                                 | config w |
//! | 8   | CancelPending    | flags (1 attestors, 2 limits)                   | admin (s), config w |
#![no_std]

use pinocchio::{
    cpi::{invoke_signed, Seed, Signer},
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    sysvars::{clock::Clock, rent::Rent, Sysvar},
    AccountView, Address, ProgramResult,
};

#[cfg(all(not(feature = "no-entrypoint"), target_os = "solana"))]
mod entry {
    pinocchio::program_entrypoint!(crate::process);
    pinocchio::no_allocator!();
    pinocchio::nostd_panic_handler!();
}

/// Who to write to, in the form that block explorers read out of a program.
#[cfg(target_os = "solana")]
#[used]
static SECURITY_TXT: &str = concat!(
    "=======BEGIN SECURITY.TXT V1=======\0",
    "name\0ZSOL bridge\0",
    "project_url\0https://zsol.network\0",
    "contacts\0email:zsol@zsol.network,link:https://x.com/zsolnetwork\0",
    "policy\0https://github.com/zsolnetwork/zsol/blob/main/docs/SECURITY.md\0",
    "source_code\0https://github.com/zsolnetwork/zsol\0",
    "=======END SECURITY.TXT V1=======\0"
);

pub const MAX_ATTESTORS: usize = 8;
/// Shortest delay between proposing and applying new attestors or higher limits.
pub const MIN_TIMELOCK: i64 = 24 * 60 * 60;
pub const MAX_TIMELOCK: i64 = 30 * 24 * 60 * 60;
/// Above the rent minimum of an empty account, so every credit and release can land.
pub const MIN_DEPOSIT: u64 = 1_000_000;
const DAY: u64 = 86_400;

const PAUSE_DEPOSITS: u8 = 1;
const PAUSE_RELEASES: u8 = 2;
const CONFIG_TAG: u8 = 1;
const RECORD_TAG: u8 = 2;
/// tag 1, dest 32, lamports 8, slot 8
pub const RECORD_LEN: usize = 49;

const SYSTEM: Address = Address::new_from_array([0; 32]);
/// BPFLoaderUpgradeab1e11111111111111111111111
const LOADER_V3: Address = Address::new_from_array([
    2, 168, 246, 145, 78, 136, 161, 176, 226, 16, 21, 62, 247, 99, 174, 43, 0, 194, 185, 61, 22,
    193, 36, 210, 192, 83, 122, 16, 4, 128, 0, 0,
]);

#[repr(u32)]
#[derive(Clone, Copy)]
pub enum E {
    BadData = 1,
    MissingSignature = 2,
    BadAccount = 3,
    AlreadyInitialized = 4,
    NotUpgradeAuthority = 5,
    BadAttestorSet = 6,
    BadLimits = 7,
    BadTimelock = 8,
    Paused = 9,
    BelowMinimum = 10,
    OverDepositCap = 11,
    NotAnAttestor = 12,
    BelowThreshold = 13,
    OverTxLimit = 14,
    OverDayLimit = 15,
    AlreadyReleased = 16,
    ExceedsDeposits = 17,
    VaultShort = 18,
    NotAdmin = 19,
    NothingPending = 20,
    TimelockActive = 21,
    Overflow = 22,
}
impl From<E> for ProgramError {
    fn from(e: E) -> Self {
        ProgramError::Custom(e as u32)
    }
}

/// Little-endian integers with alignment 1, so account bytes can be viewed in place.
#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct U64([u8; 8]);
impl U64 {
    fn get(self) -> u64 {
        u64::from_le_bytes(self.0)
    }
    fn set(&mut self, v: u64) {
        self.0 = v.to_le_bytes()
    }
}
#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct I64([u8; 8]);
impl I64 {
    fn get(self) -> i64 {
        i64::from_le_bytes(self.0)
    }
    fn set(&mut self, v: i64) {
        self.0 = v.to_le_bytes()
    }
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Limits {
    per_tx: U64,
    per_day: U64,
    /// Most SOL the vault may owe at any time (deposited minus released).
    cap: U64,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Set {
    m: u8,
    n: u8,
    keys: [[u8; 32]; MAX_ATTESTORS],
}

#[repr(C)]
pub struct Config {
    tag: u8,          // 0
    paused: u8,       // 1
    admin: [u8; 32],  // 2
    vault: [u8; 32],  // 34
    timelock: I64,    // 66
    limits: Limits,   // 74
    pending_limits: Limits, // 98
    limits_eta: I64,  // 122, 0 when nothing is pending
    deposited: U64,   // 130
    released: U64,    // 138
    deposits: U64,    // 146
    releases: U64,    // 154
    day: U64,         // 162
    day_released: U64, // 170
    set_version: U64, // 178
    set: Set,         // 186
    set_eta: I64,     // 444, 0 when nothing is pending
    pending_set: Set, // 452
    supply: U64,      // 710, part of `deposited` that was there at init
    base: U64,        // 718, vault lamports at init beyond the supply (its rent), never paid out
}
pub const CONFIG_LEN: usize = core::mem::size_of::<Config>();
const _: () = assert!(CONFIG_LEN == 726 && core::mem::align_of::<Config>() == 1);

pub fn process(program: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let (tag, data) = data.split_first().ok_or(E::BadData)?;
    match tag {
        0 => init(program, accounts, data),
        1 => deposit(program, accounts, data),
        2 => release(program, accounts, data),
        3 => set_paused(program, accounts, data),
        4 => propose_set(program, accounts, data),
        5 => apply_set(program, accounts, data),
        6 => set_limits(program, accounts, data),
        7 => apply_limits(program, accounts, data),
        8 => cancel(program, accounts, data),
        _ => Err(E::BadData.into()),
    }
}

// ---------------------------------------------------------------- instructions

fn init(program: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [authority, config, vault, program_data, _system, ..] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let mut r = Reader(data);
    let admin = r.bytes32()?;
    let timelock = r.i64()?;
    let limits = r.limits()?;
    let supply = r.u64()?;
    let set = r.set()?;
    r.end()?;
    if supply > limits.cap.get() {
        return Err(E::BadLimits.into());
    }

    signer(authority)?;
    // Only the upgrade authority may initialise, so nobody can slip in between deploy and init.
    let (pd, _) = Address::find_program_address(&[program.as_array()], &LOADER_V3);
    if program_data.address() != &pd || !program_data.owned_by(&LOADER_V3) {
        return Err(E::BadAccount.into());
    }
    {
        // ProgramData: u32 tag = 3, u64 slot, u8 is_some, 32 bytes authority
        let d = program_data.try_borrow()?;
        if d.len() < 45
            || d[..4] != [3, 0, 0, 0]
            || d[12] != 1
            || d[13..45] != authority.address().as_array()[..]
        {
            return Err(E::NotUpgradeAuthority.into());
        }
    }
    if config.owned_by(program) {
        return Err(E::AlreadyInitialized.into());
    }
    if admin == [0; 32] {
        return Err(E::BadData.into());
    }
    if !(MIN_TIMELOCK..=MAX_TIMELOCK).contains(&timelock) {
        return Err(E::BadTimelock.into());
    }
    let (config_key, config_bump) = Address::find_program_address(&[b"config"], program);
    let (vault_key, vault_bump) = Address::find_program_address(&[b"vault"], program);
    if config.address() != &config_key || vault.address() != &vault_key {
        return Err(E::BadAccount.into());
    }
    let b = [config_bump];
    create_pda(program, authority, config, CONFIG_LEN, &[Seed::from(b"config"), Seed::from(&b)])?;
    let b = [vault_bump];
    create_pda(program, authority, vault, 0, &[Seed::from(b"vault"), Seed::from(&b)])?;

    let c = config_unchecked(config)?;
    // The account was just created, so every other field is already zero.
    c.tag = CONFIG_TAG;
    c.admin = admin;
    c.vault = vault_key.to_bytes();
    c.timelock.set(timelock);
    c.limits = limits;
    c.set = set;
    c.set_version.set(1);
    c.supply.set(supply);
    c.deposited.set(supply);
    // The supply must already be here; nothing is minted by writing a number.
    vault_covers(vault, supply)?;
    c.base.set(vault.lamports().checked_sub(supply).ok_or(E::VaultShort)?);
    Ok(())
}

fn deposit(program: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [depositor, config, vault, _system, ..] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let mut r = Reader(data);
    let lamports = r.u64()?;
    let dest = r.bytes32()?;
    r.end()?;

    signer(depositor)?;
    let c = load_config(program, config)?;
    check_vault(program, c, vault)?;
    if c.paused & PAUSE_DEPOSITS != 0 {
        return Err(E::Paused.into());
    }
    if dest == [0; 32] {
        return Err(E::BadData.into());
    }
    if lamports < MIN_DEPOSIT {
        return Err(E::BelowMinimum.into());
    }
    let owed = add(owed(c)?, lamports)?;
    if owed > c.limits.cap.get() {
        return Err(E::OverDepositCap.into());
    }
    let total = add(c.deposited.get(), lamports)?;
    let count = add(c.deposits.get(), 1)?;
    c.deposited.set(total);
    c.deposits.set(count);

    transfer(depositor, vault, lamports)?;
    vault_covers(vault, owed)
}

fn release(program: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [payer, config, vault, record, dest, _system, attestors @ ..] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let mut r = Reader(data);
    let id = r.bytes32()?;
    let lamports = r.u64()?;
    r.end()?;

    signer(payer)?;
    let c = load_config(program, config)?;
    check_vault(program, c, vault)?;
    if c.paused & PAUSE_RELEASES != 0 {
        return Err(E::Paused.into());
    }
    if lamports == 0 {
        return Err(E::BelowMinimum.into());
    }

    // Each attestor is one bit, so the same key listed twice still counts once.
    let mut seen = 0u32;
    for a in attestors.iter() {
        signer(a)?;
        let i = c.set.keys[..c.set.n as usize]
            .iter()
            .position(|k| k == a.address().as_array())
            .ok_or(E::NotAnAttestor)?;
        seen |= 1 << i;
    }
    if seen.count_ones() < c.set.m as u32 {
        return Err(E::BelowThreshold.into());
    }

    // Program accounts can never be the destination: the money would leave the books.
    if dest.owned_by(program) || dest.address() == record.address() {
        return Err(E::BadAccount.into());
    }

    if lamports > c.limits.per_tx.get() {
        return Err(E::OverTxLimit.into());
    }
    let clock = Clock::get()?;
    let today = u64::try_from(clock.unix_timestamp).map_err(|_| E::Overflow)? / DAY;
    // Only ever move forward, so a clock that steps back cannot open a fresh allowance.
    let used = if today > c.day.get() { 0 } else { c.day_released.get() };
    let used = add(used, lamports)?;
    if used > c.limits.per_day.get() {
        return Err(E::OverDayLimit.into());
    }

    // find (not create) forces the canonical bump: one id, one record address.
    let (record_key, bump) = Address::find_program_address(&[b"w", &id[..]], program);
    if record.address() != &record_key {
        return Err(E::BadAccount.into());
    }
    if record.owned_by(program) {
        return Err(E::AlreadyReleased.into());
    }
    let owed = owed(c)?.checked_sub(lamports).ok_or(E::ExceedsDeposits)?;

    if today > c.day.get() {
        c.day.set(today);
    }
    c.day_released.set(used);
    let total = add(c.released.get(), lamports)?;
    let count = add(c.releases.get(), 1)?;
    c.released.set(total);
    c.releases.set(count);

    // The payer funds the record's rent; the vault never pays rent for anybody.
    let b = [bump];
    create_pda(
        program,
        payer,
        record,
        RECORD_LEN,
        &[Seed::from(b"w"), Seed::from(&id), Seed::from(&b)],
    )?;
    {
        let mut d = record.try_borrow_mut()?;
        d[0] = RECORD_TAG;
        d[1..33].copy_from_slice(dest.address().as_array());
        d[33..41].copy_from_slice(&lamports.to_le_bytes());
        d[41..49].copy_from_slice(&clock.slot.to_le_bytes());
    }

    let left = vault.lamports().checked_sub(lamports).ok_or(E::VaultShort)?;
    vault.set_lamports(left);
    let got = add(dest.lamports(), lamports)?;
    dest.set_lamports(got);
    vault_covers(vault, owed)
}

fn set_paused(program: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [flags] = data else {
        return Err(E::BadData.into());
    };
    if flags & !(PAUSE_DEPOSITS | PAUSE_RELEASES) != 0 {
        return Err(E::BadData.into());
    }
    as_admin(program, accounts)?.paused = *flags;
    Ok(())
}

fn propose_set(program: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let mut r = Reader(data);
    let set = r.set()?;
    r.end()?;
    let c = as_admin(program, accounts)?;
    let eta = eta(c)?;
    c.pending_set = set;
    c.set_eta.set(eta);
    Ok(())
}

fn apply_set(program: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    Reader(data).end()?;
    let c = load_config(program, accounts.first_mut().ok_or(ProgramError::NotEnoughAccountKeys)?)?;
    ready(c.set_eta)?;
    c.set = c.pending_set;
    c.set_eta.set(0);
    let v = add(c.set_version.get(), 1)?;
    c.set_version.set(v);
    Ok(())
}

fn set_limits(program: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let mut r = Reader(data);
    let new = r.limits()?;
    r.end()?;
    let c = as_admin(program, accounts)?;
    let raises = new.per_tx.get() > c.limits.per_tx.get()
        || new.per_day.get() > c.limits.per_day.get()
        || new.cap.get() > c.limits.cap.get();
    if raises {
        let eta = eta(c)?;
        c.pending_limits = new;
        c.limits_eta.set(eta);
    } else {
        // Lowering is immediate and drops any raise that was waiting.
        c.limits = new;
        c.limits_eta.set(0);
    }
    Ok(())
}

fn apply_limits(program: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    Reader(data).end()?;
    let c = load_config(program, accounts.first_mut().ok_or(ProgramError::NotEnoughAccountKeys)?)?;
    ready(c.limits_eta)?;
    c.limits = c.pending_limits;
    c.limits_eta.set(0);
    Ok(())
}

fn cancel(program: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [flags] = data else {
        return Err(E::BadData.into());
    };
    let c = as_admin(program, accounts)?;
    if flags & 1 != 0 {
        c.set_eta.set(0);
    }
    if flags & 2 != 0 {
        c.limits_eta.set(0);
    }
    Ok(())
}

// --------------------------------------------------------------------- helpers

fn add(a: u64, b: u64) -> Result<u64, ProgramError> {
    a.checked_add(b).ok_or(E::Overflow.into())
}

fn owed(c: &Config) -> Result<u64, ProgramError> {
    c.deposited.get().checked_sub(c.released.get()).ok_or(E::Overflow.into())
}

fn signer(a: &AccountView) -> ProgramResult {
    if a.is_signer() {
        Ok(())
    } else {
        Err(E::MissingSignature.into())
    }
}

fn eta(c: &Config) -> Result<i64, ProgramError> {
    let now = Clock::get()?.unix_timestamp;
    now.checked_add(c.timelock.get()).ok_or(E::Overflow.into())
}

fn ready(eta: I64) -> ProgramResult {
    match eta.get() {
        0 => Err(E::NothingPending.into()),
        t if Clock::get()?.unix_timestamp < t => Err(E::TimelockActive.into()),
        _ => Ok(()),
    }
}

/// The vault must always hold its own rent plus every lamport still owed to depositors.
fn vault_covers(vault: &AccountView, owed: u64) -> ProgramResult {
    let need = add(Rent::get()?.try_minimum_balance(0)?, owed)?;
    if vault.lamports() < need {
        return Err(E::VaultShort.into());
    }
    Ok(())
}

fn config_unchecked(a: &mut AccountView) -> Result<&mut Config, ProgramError> {
    if a.data_len() != CONFIG_LEN || !a.is_writable() {
        return Err(E::BadAccount.into());
    }
    // SAFETY: length checked, Config has alignment 1 and no invalid bit patterns, and every
    // caller borrows the config account once and never touches it through another view.
    Ok(unsafe { &mut *(a.data_mut_ptr() as *mut Config) })
}

/// Only `init` creates an account with this tag, and only at the config address, so owner plus tag
/// identify it.
fn load_config<'a>(
    program: &Address,
    a: &'a mut AccountView,
) -> Result<&'a mut Config, ProgramError> {
    if !a.owned_by(program) {
        return Err(E::BadAccount.into());
    }
    let c = config_unchecked(a)?;
    if c.tag != CONFIG_TAG {
        return Err(E::BadAccount.into());
    }
    Ok(c)
}

fn check_vault(program: &Address, c: &Config, vault: &AccountView) -> ProgramResult {
    if vault.address().as_array() != &c.vault || !vault.owned_by(program) {
        return Err(E::BadAccount.into());
    }
    Ok(())
}

fn as_admin<'a>(
    program: &Address,
    accounts: &'a mut [AccountView],
) -> Result<&'a mut Config, ProgramError> {
    let [admin, config, ..] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    signer(admin)?;
    let c = load_config(program, config)?;
    if admin.address().as_array() != &c.admin {
        return Err(E::NotAdmin.into());
    }
    Ok(c)
}

struct Reader<'a>(&'a [u8]);
impl Reader<'_> {
    fn take<const N: usize>(&mut self) -> Result<[u8; N], ProgramError> {
        let (head, rest) = self.0.split_first_chunk::<N>().ok_or(E::BadData)?;
        self.0 = rest;
        Ok(*head)
    }
    fn bytes32(&mut self) -> Result<[u8; 32], ProgramError> {
        self.take()
    }
    fn u64(&mut self) -> Result<u64, ProgramError> {
        Ok(u64::from_le_bytes(self.take()?))
    }
    fn i64(&mut self) -> Result<i64, ProgramError> {
        Ok(i64::from_le_bytes(self.take()?))
    }
    fn end(&self) -> ProgramResult {
        if self.0.is_empty() {
            Ok(())
        } else {
            Err(E::BadData.into())
        }
    }
    fn limits(&mut self) -> Result<Limits, ProgramError> {
        let l = Limits { per_tx: U64(self.take()?), per_day: U64(self.take()?), cap: U64(self.take()?) };
        if l.per_tx.get() == 0 || l.per_tx.get() > l.per_day.get() {
            return Err(E::BadLimits.into());
        }
        Ok(l)
    }
    /// 2 <= m <= n <= 8, m a strict majority, keys distinct and non zero.
    fn set(&mut self) -> Result<Set, ProgramError> {
        let [m, n] = self.take()?;
        if m < 2 || m > n || n as usize > MAX_ATTESTORS || 2 * m <= n {
            return Err(E::BadAttestorSet.into());
        }
        let mut s = Set { m, n, keys: [[0; 32]; MAX_ATTESTORS] };
        for i in 0..n as usize {
            let k = self.bytes32()?;
            if k == [0; 32] || s.keys[..i].contains(&k) {
                return Err(E::BadAttestorSet.into());
            }
            s.keys[i] = k;
        }
        Ok(s)
    }
}

// ------------------------------------------------------------- system program

fn system<const N: usize>(
    metas: [InstructionAccount; N],
    views: [&AccountView; N],
    data: &[u8],
    signers: &[Signer],
) -> ProgramResult {
    invoke_signed(&InstructionView { program_id: &SYSTEM, accounts: &metas, data }, &views, signers)
}

fn transfer(from: &AccountView, to: &AccountView, lamports: u64) -> ProgramResult {
    let mut d = [0u8; 12];
    d[0] = 2;
    d[4..].copy_from_slice(&lamports.to_le_bytes());
    system(
        [InstructionAccount::writable_signer(from.address()), InstructionAccount::writable(to.address())],
        [from, to],
        &d,
        &[],
    )
}

/// Creates a program account at a derived address. Uses transfer + allocate + assign rather than
/// CreateAccount, which fails if somebody has already sent a lamport to the address: that would let
/// anyone block a withdrawal or the first init.
fn create_pda(
    program: &Address,
    payer: &AccountView,
    target: &AccountView,
    space: usize,
    seeds: &[Seed],
) -> ProgramResult {
    let need = Rent::get()?.try_minimum_balance(space)?;
    let have = target.lamports();
    if have < need {
        transfer(payer, target, need - have)?;
    }
    let sign = [Signer::from(seeds)];
    let mut d = [0u8; 12];
    d[0] = 8;
    d[4..].copy_from_slice(&(space as u64).to_le_bytes());
    system([InstructionAccount::writable_signer(target.address())], [target], &d, &sign)?;
    let mut d = [0u8; 36];
    d[0] = 1;
    d[4..].copy_from_slice(program.as_array());
    system([InstructionAccount::writable_signer(target.address())], [target], &d, &sign)
}
