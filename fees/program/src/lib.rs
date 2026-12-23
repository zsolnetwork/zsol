//! The ZSOL fee vault.
//!
//! Trading the coin earns fees in two currencies. This program is where both end up, and the rules for what may
//! happen next are the whole point of it:
//!
//!   the quote   what the coin is traded against, ZEC for ours. It waits in the vault. Only the custodian can withdraw
//!               it, and only into a token account of the custodian's own.
//!   the coin    is burned. There is no code path that moves a coin to any other account.
//!
//! The vault is an address derived from this program, so no private key for it exists. It is entered at Raydium as
//! platform owner, as creator of the pool and as holder of the locked liquidity's fee position.
//!
//! ```text
//! op  name      signer                      accounts
//! 10  Open      upgrade authority           signer w, ledger w, vault w, quote, program data, platform w, pool settings, launchlab, system
//! 11  Register  launcher or custodian       signer, ledger w, coin, launch
//! 12  Collect   none                        ledger, vault w, purse, raydium program, ...accounts of the raydium call
//! 14  Burn      none                        ledger w, vault, coin w, coin account w, token program, furnace
//! 15  Withdraw  custodian                   signer, ledger w, vault, mint, from w, to w, token program
//! ```
//! The purse is the vault's own token account for the quote.
//!
//! Replacing this code takes the upgrade authority. It belongs with the custodian once the coin is out.
#![no_std]

mod calls;
mod ledger;
mod raydium;

use calls::{Token, ASSOCIATED, LOADER, SYSTEM, WRAPPED_SOL};
use ledger::{load, Ledger, LEDGER_LEN};
use pinocchio::{
    cpi::{invoke_signed_with_bounds, Seed, Signer},
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    AccountView, Address, ProgramResult,
};

#[cfg(target_os = "solana")]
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
    "name\0ZSOL fee vault\0",
    "project_url\0https://zsol.network\0",
    "contacts\0email:zsol@zsol.network,link:https://x.com/zsolnetwork\0",
    "policy\0https://github.com/zsolnetwork/zsol/blob/main/docs/SECURITY.md\0",
    "source_code\0https://github.com/zsolnetwork/zsol\0",
    "=======END SECURITY.TXT V1=======\0"
);

/// SOL given to the vault at the start and never taken out: rent for the platform account and for the token accounts
/// that Raydium opens in the vault's name.
pub const RENT_FUND: u64 = 15_000_000;
/// The rent of two token accounts, the most that one Collect may cost the vault.
const COLLECT_COST: u64 = 4_500_000;
const MAX_CALL_ACCOUNTS: usize = 24;

pub enum Fault {
    UnknownOp,
    Malformed,
    MissingSignature,
    WrongAccount,
    AlreadyOpen,
    NotDeployer,
    BadCustodian,
    CallNotListed,
    PaysSomeoneElse,
    VaultTouched,
    CoinAlreadyRegistered,
    NoCoinYet,
    NotOurCoin,
    BurnMismatch,
    NotCustodian,
    MoreThanHeld,
    NotWithdrawable,
    NumberTooLarge,
}
impl From<Fault> for ProgramError {
    fn from(f: Fault) -> Self {
        ProgramError::Custom(6100 + f as u32)
    }
}
type Res<T> = Result<T, ProgramError>;

fn ensure(ok: bool, or: Fault) -> ProgramResult {
    if ok {
        Ok(())
    } else {
        Err(or.into())
    }
}
fn derive(seeds: &[&[u8]], program: &Address) -> (Address, u8) {
    match *seeds {
        [a] => Address::find_program_address(&[a], program),
        [a, b] => Address::find_program_address(&[a, b], program),
        [a, b, c] => Address::find_program_address(&[a, b, c], program),
        _ => (SYSTEM, 0),
    }
}

/// Proof that an account is the vault, and the means to sign as it.
struct Vault {
    bump: [u8; 1],
}
impl Vault {
    fn check(program: &Address, account: &AccountView) -> Res<Self> {
        let (address, bump) = derive(&[b"vault"], program);
        ensure(account.address() == &address, Fault::WrongAccount)?;
        Ok(Vault { bump: [bump] })
    }
    fn sign<T>(&self, call: impl FnOnce(&[Signer]) -> T) -> T {
        let seeds = [Seed::from(b"vault"), Seed::from(&self.bump)];
        call(&[Signer::from(&seeds)])
    }
}

pub fn process(program: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let (op, body) = data.split_first().ok_or(Fault::UnknownOp)?;
    // Only Open, Collect and Withdraw take parameters.
    if matches!(op, 11 | 14) {
        ensure(body.is_empty(), Fault::Malformed)?;
    }
    match op {
        10 => open(program, accounts, body),
        11 => register(program, accounts),
        12 => collect(program, accounts, body),
        14 => burn(program, accounts),
        15 => withdraw(program, accounts, body),
        _ => Err(Fault::UnknownOp.into()),
    }
}

/// Runs once. `body` is the custodian's address, then Raydium's own "create platform" data.
///
/// The signer has to hold the upgrade authority, so a stranger who watches the deployment cannot open the vault first.
#[inline(never)]
fn open(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    let [launcher, ledger, vault, quote, program_data, platform, pool_settings, launchlab, system, ..] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let (custodian, platform_data) = body.split_first_chunk::<32>().ok_or(Fault::Malformed)?;
    ensure(platform_data.starts_with(&raydium::CREATE_PLATFORM), Fault::Malformed)?;
    ensure(launcher.is_signer(), Fault::MissingSignature)?;
    ensure(launchlab.address() == &raydium::LAUNCHLAB && system.address() == &SYSTEM, Fault::WrongAccount)?;

    ensure(program_data.address() == &derive(&[program.as_ref()], &LOADER).0, Fault::WrongAccount)?;
    ensure(calls::upgrade_authority_is(program_data, launcher.address())?, Fault::NotDeployer)?;

    let (ledger_address, bump) = derive(&[b"ledger"], program);
    ensure(ledger.address() == &ledger_address, Fault::WrongAccount)?;
    ensure(!ledger.owned_by(program), Fault::AlreadyOpen)?;
    let seat = Vault::check(program, vault)?;

    let quote_kind = Token::of(quote)?;

    // What goes to any of these could never be withdrawn, or could be by the wallet that launches.
    for refused in [&SYSTEM, launcher.address(), ledger.address(), vault.address(), program] {
        ensure(custodian != refused.as_array(), Fault::BadCustodian)?;
    }

    let bump = [bump];
    calls::create(program, launcher, ledger, LEDGER_LEN, &[Seed::from(b"ledger"), Seed::from(&bump)])?;
    let book = Ledger::fresh(ledger)?;
    book.custodian = *custodian;
    book.launcher = launcher.address().to_bytes();
    book.quote = quote.address().to_bytes();
    book.set_quote_kind(quote_kind);

    calls::send_sol(launcher, vault, RENT_FUND, &[])?;
    seat.sign(|by| raydium::create_platform(vault, platform, pool_settings, system, platform_data, by))
}

/// Runs once, after the launch. The coin has to have been launched on our platform with the vault as its creator.
/// Strangers can launch such coins too, which is why this one needs a signature.
#[inline(never)]
fn register(program: &Address, accounts: &mut [AccountView]) -> ProgramResult {
    let [signer, ledger, coin, launch, ..] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let book = load(program, ledger)?;
    ensure(signer.is_signer(), Fault::MissingSignature)?;
    let who = signer.address().as_array();
    ensure(who == &book.launcher || who == &book.custodian, Fault::MissingSignature)?;
    ensure(!book.has_coin(), Fault::CoinAlreadyRegistered)?;

    Token::of(coin)?;
    let vault = derive(&[b"vault"], program).0;
    let quote = Address::new_from_array(book.quote);
    // Neither currency that Withdraw may pay out can ever be the one that Burn destroys.
    ensure(coin.address() != &WRAPPED_SOL && coin.address() != &quote, Fault::NotOurCoin)?;
    ensure(raydium::launched_by(launch, coin.address(), &quote, &vault)?, Fault::NotOurCoin)?;
    book.coin = coin.address().to_bytes();
    Ok(())
}

/// Forwards one of three Raydium calls with the vault's signature. `body` is that call's data.
#[inline(never)]
fn collect(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    let [ledger, vault, purse, target, forwarded @ ..] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let seat = Vault::check(program, vault)?;
    let book = load(program, ledger)?;
    let quote = Address::new_from_array(book.quote);
    let expected = derive(&[vault.address().as_ref(), book.quote_kind().id().as_ref(), quote.as_ref()], &ASSOCIATED).0;
    ensure(purse.address() == &expected, Fault::WrongAccount)?;
    let count = forwarded.len();
    ensure((1..=MAX_CALL_ACCOUNTS).contains(&count), Fault::Malformed)?;

    let call = raydium::find(target.address(), body).ok_or(Fault::CallNotListed)?;
    for payout in call.payouts {
        let (Some(to), Some(mint)) = (forwarded.get(payout.account), forwarded.get(payout.mint)) else {
            return Err(Fault::Malformed.into());
        };
        let ours = derive(&[vault.address().as_ref(), Token::of(mint)?.id().as_ref(), mint.address().as_ref()], &ASSOCIATED).0;
        ensure(to.address() == &ours, Fault::PaysSomeoneElse)?;
    }

    let metas: [InstructionAccount; MAX_CALL_ACCOUNTS] = core::array::from_fn(|i| {
        let a = &forwarded[i.min(count - 1)];
        InstructionAccount::new(a.address(), a.is_writable(), a.address() == vault.address())
    });
    let before = vault.lamports();
    let held = calls::untouched(purse, &quote, vault.address())?;
    seat.sign(|by| {
        let instruction = InstructionView { program_id: target.address(), accounts: &metas[..count], data: body };
        invoke_signed_with_bounds::<MAX_CALL_ACCOUNTS, _>(&instruction, &*forwarded, by)
    })?;

    // Raydium can change its programs. Look at the vault again instead of trusting what the call did: it is still a
    // plain address, it paid for a token account or two at most, and its purse holds no less and answers to nobody else.
    ensure(vault.owned_by(&SYSTEM) && vault.is_data_empty(), Fault::VaultTouched)?;
    ensure(before.saturating_sub(vault.lamports()) <= COLLECT_COST, Fault::VaultTouched)?;
    ensure(calls::untouched(purse, &quote, vault.address())? >= held, Fault::VaultTouched)
}

/// Destroys the vault's whole balance of the coin. The furnace is an empty address that takes no part: naming it makes
/// every burn easy to find in the chain's history.
#[inline(never)]
fn burn(program: &Address, accounts: &mut [AccountView]) -> ProgramResult {
    let [ledger, vault, coin, from, token, furnace, ..] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let seat = Vault::check(program, vault)?;
    let book = load(program, ledger)?;
    ensure(book.has_coin(), Fault::NoCoinYet)?;
    ensure(&book.coin == coin.address().as_array(), Fault::NotOurCoin)?;
    let kind = Token::of(coin)?;
    ensure(token.address() == kind.id() && from.owned_by(kind.id()), Fault::WrongAccount)?;
    ensure(furnace.address() == &derive(&[b"furnace"], program).0, Fault::WrongAccount)?;

    let amount = calls::balance(from, coin.address(), vault.address())?;
    if amount == 0 {
        return Ok(());
    }
    let supply = calls::supply(coin)?;
    seat.sign(|by| calls::burn(kind, from, coin, vault, amount, by))?;

    // The ledger counts what really left the supply, not what was asked for.
    let gone = supply.checked_sub(calls::supply(coin)?);
    ensure(gone == Some(amount) && calls::balance(from, coin.address(), vault.address())? == 0, Fault::BurnMismatch)?;
    book.burned.add(amount)?;
    book.burns.add(1)
}

/// `body` is an amount in the smallest unit of the mint, or empty for everything. The mint is the quote, or wrapped SOL:
/// strangers can launch coins against SOL on our platform, and their fees arrive here too. It can never be the coin.
///
/// Uses no other program than the token program, so Raydium cannot get in the way.
#[inline(never)]
fn withdraw(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    let [custodian, ledger, vault, mint, from, to, token, ..] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let seat = Vault::check(program, vault)?;
    let book = load(program, ledger)?;
    ensure(custodian.is_signer() && custodian.address().as_array() == &book.custodian, Fault::NotCustodian)?;
    let is_quote = mint.address().as_array() == &book.quote;
    ensure(is_quote || mint.address() == &WRAPPED_SOL, Fault::NotWithdrawable)?;
    let kind = Token::of(mint)?;
    ensure(token.address() == kind.id() && from.owned_by(kind.id()) && to.owned_by(kind.id()), Fault::WrongAccount)?;

    let held = calls::balance(from, mint.address(), vault.address())?;
    calls::balance(to, mint.address(), custodian.address())?; // an account of the custodian for the same mint
    let amount = match body {
        [] => held,
        _ => u64::from_le_bytes(body.try_into().map_err(|_| Fault::Malformed)?),
    };
    ensure((1..=held).contains(&amount), Fault::MoreThanHeld)?;
    if is_quote {
        book.withdrawn.add(amount)?;
    }
    seat.sign(|by| calls::send_token(kind, from, mint, to, vault, amount, by))
}
