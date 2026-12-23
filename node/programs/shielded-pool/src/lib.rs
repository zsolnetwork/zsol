#![cfg(feature = "agave-unstable-api")]
#![forbid(unsafe_code)]
//! The shielded pool: a native program through which every validator checks hash-node block proofs.
//!
//! All consensus data lives in accounts (see `ledger` for the layouts):
//!
//! | Account     | Address                 | Holds                                         |
//! |-|-|-|
//! | `pool`      | PDA `["pool"]`          | the lamports, admin, caps, totals, chain head |
//! | `mints`     | PDA `["mints"]`         | ring of deposits waiting for a block          |
//! | `unshields` | PDA `["unshields"]`     | withdrawals waiting for Claim                 |
//! | `state i`   | PDA `["state", [i]]`    | the engine's serialized chain, in segments    |
//! | buffer      | any, made by the sender | one uploaded block                            |
//!
//! Genesis creates every account but the buffers, owned by this program. The pool's admin field
//! then holds the one key that may run Init, so nobody can take the admin role by being first.
//!
//! Instructions: first byte is the tag, then little-endian fields. Accounts in order.
//!
//! ```text
//! 0 Init        admin[32] cap_total:u64 cap_tx:u64   pool w, initializer s, state 0.. w
//! 1 Shield      lamports:u64 addr_len:u16 addr       payer s w, pool w, mints w, system program
//! 2 BufferWrite offset:u32 len:u32 data              buffer w, authority s
//! 3 SubmitBlock block_len:u32                        sender s w, pool w, mints w, unshields w, buffer, state 0.. w
//! 4 Claim       index:u64                            pool w, unshields w, destination w
//! 5 SetPaused   paused:u8                            pool w, admin s
//! 6 SetCaps     cap_total:u64 cap_tx:u64             pool w, admin s
//! 7 ExtendState segment:u8 bytes:u16                 payer s w, state segment w, system program
//! 8 BufferClose                                      buffer w, authority s w
//! ```
//!
//! 2 and 3 run only as top level instructions, so the blocks can be read back from transactions.
//! Fees go to the sender of the block, who must also own the buffer.
//!
//! 7 exists because an instruction may grow an account by at most 10 KiB. Anyone may pay for it.
//! No instruction lets the admin, or anyone, take pool funds outside Claim.

pub mod ledger;

// Tests of the plumbing use a stand-in engine. Every other build links the real verifier.
#[cfg(test)]
use mock_engine as engine;
#[cfg(not(test))]
use shielded_core as engine;
use {
    agave_reserved_account_keys::ReservedAccountKeys,
    ledger::{Fault, Pool},
    log::error,
    solana_instruction_error::InstructionError,
    solana_program_runtime::{declare_process_instruction, invoke_context::InvokeContext},
    solana_pubkey::Pubkey,
    solana_sdk_ids::system_program,
    solana_svm_log_collector::ic_msg,
    solana_system_interface::instruction as system_instruction,
    solana_transaction_context::{IndexOfAccount, instruction::InstructionContext},
    std::{
        panic::{AssertUnwindSafe, catch_unwind},
        sync::LazyLock,
    },
};

solana_pubkey::declare_id!("ShieLdedPooLPQ11111111111111111111111111111");

/// State segments of up to 10 MiB each.
pub const STATE_SEGMENTS: u8 = 4;

/// Compute units. SubmitBlock is a fixed price whatever the block holds: nearly a whole
/// transaction's budget, so a transaction carries one block at most and must ask for the maximum.
pub const SUBMIT_BLOCK_COMPUTE_UNITS: u64 = 1_300_000;
pub const INIT_COMPUTE_UNITS: u64 = 100_000;
pub const SHIELD_COMPUTE_UNITS: u64 = 20_000;
pub const CLAIM_COMPUTE_UNITS: u64 = 10_000;
pub const SMALL_COMPUTE_UNITS: u64 = 3_000;

pub static POOL: LazyLock<Pubkey> = LazyLock::new(|| pda(&[b"pool"]));
pub static MINTS: LazyLock<Pubkey> = LazyLock::new(|| pda(&[b"mints"]));
pub static UNSHIELDS: LazyLock<Pubkey> = LazyLock::new(|| pda(&[b"unshields"]));
pub static STATES: LazyLock<Vec<Pubkey>> =
    LazyLock::new(|| (0..STATE_SEGMENTS).map(|i| pda(&[b"state", &[i]])).collect());

fn pda(seeds: &[&[u8]]) -> Pubkey {
    Pubkey::find_program_address(seeds, &id()).0
}

/// The engine runs on its own threads. Their name tells the validator's panic hook that a panic
/// there is caught below and must not end the process.
static VERIFIER: LazyLock<Option<rayon::ThreadPool>> = LazyLock::new(|| {
    rayon::ThreadPoolBuilder::new()
        .thread_name(|i| format!("{}{i:02}", solana_metrics::metrics::CONTAINED_PANIC_THREAD_PREFIX))
        .stack_size(64 << 20)
        .build()
        .map_err(|e| error!("shielded pool verifier threads: {e}"))
        .ok()
});

/// Can Claim credit this address? Reserved keys (sysvars, builtins) are never writable, and the
/// program's own accounts are not destinations.
pub fn payable(dest: &[u8; 32]) -> bool {
    static RESERVED: LazyLock<ReservedAccountKeys> =
        LazyLock::new(ReservedAccountKeys::new_all_activated);
    let k = Pubkey::from(*dest);
    !is_fixed(&k) && !RESERVED.is_reserved(&k)
}

fn top_level(c: &InvokeContext) -> Out {
    if c.get_stack_height() > 1 { Err(InstructionError::CallDepth) } else { Ok(()) }
}

/// Runs engine code on bytes anyone may have written. A panic becomes `None`.
fn contained<T: Send>(f: impl FnOnce() -> T + Send) -> Option<T> {
    let run = || catch_unwind(AssertUnwindSafe(f)).ok();
    match &*VERIFIER {
        Some(pool) => pool.install(run),
        None => run(),
    }
}

/// Builds the engine's fixed tables ahead of the first block. False means that this machine cannot
/// verify blocks, and so must not run a node.
#[must_use]
pub fn warm() -> bool {
    #[cfg(not(test))]
    return VERIFIER.is_some() && contained(shielded_core::warm).is_some();
    #[cfg(test)]
    true
}

impl From<Fault> for InstructionError {
    fn from(f: Fault) -> Self {
        InstructionError::Custom(6000u32.saturating_add(f as u32))
    }
}
/// The engine refused the block, or panicked on it.
pub const BLOCK_REFUSED: u32 = 6100;

struct Data<'a>(&'a [u8]);
impl<'a> Data<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], InstructionError> {
        let (a, b) = self.0.split_at_checked(n).ok_or(InstructionError::InvalidInstructionData)?;
        self.0 = b;
        Ok(a)
    }
    fn array<const N: usize>(&mut self) -> Result<[u8; N], InstructionError> {
        self.take(N)?.try_into().map_err(|_| InstructionError::InvalidInstructionData)
    }
    fn u8(&mut self) -> Result<u8, InstructionError> {
        Ok(self.array::<1>()?[0])
    }
    fn u16(&mut self) -> Result<u16, InstructionError> {
        self.array().map(u16::from_le_bytes)
    }
    fn u32(&mut self) -> Result<u32, InstructionError> {
        self.array().map(u32::from_le_bytes)
    }
    fn u64(&mut self) -> Result<u64, InstructionError> {
        self.array().map(u64::from_le_bytes)
    }
    fn end(self) -> Result<(), InstructionError> {
        if self.0.is_empty() { Ok(()) } else { Err(InstructionError::InvalidInstructionData) }
    }
}

type Out<T = ()> = Result<T, InstructionError>;

/// The account at `i` must be this address and belong to this program.
fn owned(ix: &InstructionContext, i: IndexOfAccount, key: &Pubkey) -> Out {
    let a = ix.try_borrow_instruction_account(i)?;
    if a.get_key() != key {
        return Err(InstructionError::InvalidArgument);
    }
    if a.get_owner() != &id() {
        return Err(InstructionError::InvalidAccountOwner);
    }
    Ok(())
}

fn signer(ix: &InstructionContext, i: IndexOfAccount) -> Out<[u8; 32]> {
    if !ix.is_instruction_account_signer(i)? {
        return Err(InstructionError::MissingRequiredSignature);
    }
    Ok(ix.get_key_of_instruction_account(i)?.to_bytes())
}

fn read_pool(ix: &InstructionContext, i: IndexOfAccount) -> Out<Pool> {
    owned(ix, i, &POOL)?;
    Ok(Pool::read(ix.try_borrow_instruction_account(i)?.get_data())?)
}

/// Every write of the pool passes here, so every write is checked for solvency.
fn write_pool(ix: &InstructionContext, i: IndexOfAccount, pool: &Pool) -> Out {
    let mut a = ix.try_borrow_instruction_account(i)?;
    pool.check_solvent(a.get_lamports())?;
    pool.write(a.get_data_mut()?)?;
    Ok(())
}

/// The state segments start at account `from` and must be segments 0, 1, .. in order.
fn segments(ix: &InstructionContext, from: IndexOfAccount) -> Out<Vec<IndexOfAccount>> {
    let all: Vec<_> = (from..ix.get_number_of_instruction_accounts()).collect();
    if all.is_empty() {
        return Err(InstructionError::MissingAccount);
    }
    for (n, i) in all.iter().enumerate() {
        owned(ix, *i, STATES.get(n).ok_or(InstructionError::InvalidArgument)?)?;
    }
    Ok(all)
}

fn write_state(ix: &InstructionContext, at: &[IndexOfAccount], state: &[u8]) -> Out {
    let mut sizes = Vec::new();
    for i in at {
        sizes.push(ix.try_borrow_instruction_account(*i)?.get_data().len());
    }
    for (i, part) in at.iter().zip(ledger::split_state(state, &sizes)?) {
        if !part.is_empty() {
            let mut a = ix.try_borrow_instruction_account(*i)?;
            a.get_data_mut()?
                .get_mut(..part.len())
                .ok_or(InstructionError::AccountDataTooSmall)?
                .copy_from_slice(&part);
        }
    }
    Ok(())
}

fn charge(c: &InvokeContext, units: u64) -> Out {
    c.consume_checked(units).map_err(|_| InstructionError::ComputationalBudgetExceeded)
}

declare_process_instruction!(Entrypoint, 0, |invoke_context| {
    let ix = invoke_context.transaction_context.get_current_instruction_context()?;
    let mut data = Data(ix.get_instruction_data());
    match data.u8()? {
        0 => {
            charge(invoke_context, INIT_COMPUTE_UNITS)?;
            let (admin, cap_total, cap_tx) = (data.array()?, data.u64()?, data.u64()?);
            data.end()?;
            init(invoke_context, admin, cap_total, cap_tx)
        }
        1 => {
            charge(invoke_context, SHIELD_COMPUTE_UNITS)?;
            let (lamports, n) = (data.u64()?, data.u16()?);
            let addr = data.take(n as usize)?.to_vec();
            data.end()?;
            shield(invoke_context, lamports, addr)
        }
        2 => {
            charge(invoke_context, SMALL_COMPUTE_UNITS)?;
            let (offset, n) = (data.u32()?, data.u32()?);
            let bytes = data.take(n as usize)?;
            data.end()?;
            top_level(invoke_context)?;
            buffer_write(&ix, offset as usize, bytes)
        }
        3 => {
            charge(invoke_context, SUBMIT_BLOCK_COMPUTE_UNITS)?;
            let n = data.u32()?;
            data.end()?;
            submit_block(invoke_context, n as usize)
        }
        4 => {
            charge(invoke_context, CLAIM_COMPUTE_UNITS)?;
            let index = data.u64()?;
            data.end()?;
            claim(invoke_context, index)
        }
        5 => {
            charge(invoke_context, SMALL_COMPUTE_UNITS)?;
            let paused = match data.u8()? {
                0 => false,
                1 => true,
                _ => return Err(InstructionError::InvalidInstructionData),
            };
            data.end()?;
            as_admin(&ix, |p| p.paused = paused)
        }
        6 => {
            charge(invoke_context, SMALL_COMPUTE_UNITS)?;
            let (cap_total, cap_tx) = (data.u64()?, data.u64()?);
            data.end()?;
            as_admin(&ix, |p| (p.cap_total, p.cap_tx) = (cap_total, cap_tx))
        }
        7 => {
            charge(invoke_context, SMALL_COMPUTE_UNITS)?;
            let (segment, more) = (data.u8()?, data.u16()?);
            data.end()?;
            extend_state(invoke_context, segment, more as usize)
        }
        8 => {
            charge(invoke_context, SMALL_COMPUTE_UNITS)?;
            data.end()?;
            buffer_close(&ix)
        }
        _ => Err(InstructionError::InvalidInstructionData),
    }
});

fn init(c: &InvokeContext, admin: [u8; 32], cap_total: u64, cap_tx: u64) -> Out {
    let ix = c.transaction_context.get_current_instruction_context()?;
    let mut pool = read_pool(&ix, 0)?;
    if pool.init {
        return Err(Fault::AlreadyInit.into());
    }
    if signer(&ix, 1)? != pool.admin {
        return Err(InstructionError::MissingRequiredSignature);
    }
    let at = segments(&ix, 2)?;
    let state = contained(engine::genesis).ok_or(InstructionError::Custom(BLOCK_REFUSED))?;
    write_state(&ix, &at, &state)?;
    pool = Pool {
        init: true,
        admin,
        cap_total,
        cap_tx,
        reserve: ix.try_borrow_instruction_account(0)?.get_lamports(),
        ..Pool::default()
    };
    write_pool(&ix, 0, &pool)?;
    ic_msg!(c, "shield:init state={}", state.len());
    Ok(())
}

fn shield(c: &mut InvokeContext, lamports: u64, addr: Vec<u8>) -> Out {
    let ix = c.transaction_context.get_current_instruction_context()?;
    let payer = Pubkey::from(signer(&ix, 0)?);
    let mut pool = read_pool(&ix, 1)?.live()?;
    owned(&ix, 2, &MINTS)?;
    if payer == *POOL {
        return Err(InstructionError::InvalidArgument);
    }
    if addr.len() > ledger::MAX_ADDR_LEN || contained(|| engine::valid_address(&addr)) != Some(true) {
        return Err(Fault::BadAddress.into());
    }
    let index = {
        let mut mints = ix.try_borrow_instruction_account(2)?;
        pool.shield(mints.get_data_mut()?, lamports, &addr)?
    };
    let before = ix.try_borrow_instruction_account(1)?.get_lamports();
    c.native_invoke_signed(system_instruction::transfer(&payer, &POOL, lamports), &[])?;
    let ix = c.transaction_context.get_current_instruction_context()?;
    let after = ix.try_borrow_instruction_account(1)?.get_lamports();
    if before.checked_add(lamports) != Some(after) {
        return Err(InstructionError::UnbalancedInstruction);
    }
    write_pool(&ix, 1, &pool)?;
    ic_msg!(c, "shield:mint index={} lamports={}", index, lamports);
    Ok(())
}

/// Buffer: magic, authority, then the block. The first write claims an all-zero buffer, so create
/// the account and write to it in one transaction.
fn buffer_write(ix: &InstructionContext, offset: usize, bytes: &[u8]) -> Out {
    let authority = signer(ix, 1)?;
    let mut a = ix.try_borrow_instruction_account(0)?;
    if a.get_owner() != &id() {
        return Err(InstructionError::InvalidAccountOwner);
    }
    let d = a.get_data();
    let head = d.get(..ledger::BUFFER_HEADER).ok_or(InstructionError::AccountDataTooSmall)?;
    let fresh = head.iter().all(|b| *b == 0) && !is_fixed(a.get_key());
    let mine = head[..8] == ledger::BUFFER_MAGIC[..] && head[8..] == authority;
    if !fresh && !mine {
        return Err(InstructionError::IncorrectAuthority);
    }
    let d = a.get_data_mut()?;
    d[..8].copy_from_slice(ledger::BUFFER_MAGIC);
    d[8..ledger::BUFFER_HEADER].copy_from_slice(&authority);
    let from = offset.saturating_add(ledger::BUFFER_HEADER);
    d.get_mut(from..from.saturating_add(bytes.len()))
        .ok_or(InstructionError::AccountDataTooSmall)?
        .copy_from_slice(bytes);
    Ok(())
}

/// The program's own accounts can never be used as buffers.
fn is_fixed(key: &Pubkey) -> bool {
    *key == *POOL || *key == *MINTS || *key == *UNSHIELDS || STATES.contains(key)
}

fn buffer_close(ix: &InstructionContext) -> Out {
    let authority = signer(ix, 1)?;
    let mut a = ix.try_borrow_instruction_account(0)?;
    let head = a.get_data().get(..ledger::BUFFER_HEADER).ok_or(InstructionError::InvalidAccountData)?;
    if a.get_owner() != &id()
        || is_fixed(a.get_key())
        || head[..8] != ledger::BUFFER_MAGIC[..]
        || head[8..] != authority
    {
        return Err(InstructionError::IncorrectAuthority);
    }
    let lamports = a.get_lamports();
    ix.try_borrow_instruction_account(1)?.checked_add_lamports(lamports)?;
    a.set_lamports(0)?;
    a.set_data_length(0)?;
    a.set_owner(system_program::id().as_ref())
}

fn submit_block(c: &InvokeContext, len: usize) -> Out {
    let ix = c.transaction_context.get_current_instruction_context()?;
    top_level(c)?;
    let sender = signer(&ix, 0)?;
    let mut pool = read_pool(&ix, 1)?.live()?;
    owned(&ix, 2, &MINTS)?;
    owned(&ix, 3, &UNSHIELDS)?;
    let at = segments(&ix, 5)?;
    if pool.paused {
        return Err(Fault::Paused.into());
    }
    let slot = c.environment_config.sysvar_cache().get_clock()?.slot;
    pool.check_gap(slot, ledger::GAP_PAYMENTS)?;
    let block = {
        let a = ix.try_borrow_instruction_account(4)?;
        let d = a.get_data();
        if a.get_owner() != &id() || d.get(..8) != Some(&ledger::BUFFER_MAGIC[..]) {
            return Err(InstructionError::InvalidAccountOwner);
        }
        if d.get(8..ledger::BUFFER_HEADER) != Some(&sender[..]) {
            return Err(InstructionError::IncorrectAuthority);
        }
        let end = ledger::BUFFER_HEADER.saturating_add(len);
        d.get(ledger::BUFFER_HEADER..end).ok_or(InstructionError::AccountDataTooSmall)?.to_vec()
    };
    let state = {
        let refs = at
            .iter()
            .map(|i| ix.try_borrow_instruction_account(*i))
            .collect::<Result<Vec<_>, _>>()?;
        ledger::read_state(&refs.iter().map(|a| a.get_data()).collect::<Vec<_>>())?
    };
    let offered = pool.waiting(ix.try_borrow_instruction_account(2)?.get_data())?;
    let mints: Vec<engine::Mint> = offered
        .iter()
        .map(|(addr, lamports)| engine::Mint { addr: addr.clone(), lamports: *lamports })
        .collect();
    let verdict =
        contained(|| engine::apply_block(&state, &block, &engine::Ctx { mints: &mints }));
    let new = match verdict {
        Some(Ok(new)) => new,
        Some(Err(why)) => {
            ic_msg!(c, "shield:refused {}", why);
            return Err(InstructionError::Custom(BLOCK_REFUSED));
        }
        None => {
            ic_msg!(c, "shield:refused malformed");
            return Err(InstructionError::Custom(BLOCK_REFUSED));
        }
    };
    let paid = new.payments;
    pool.check_policy(slot, new.mints_used, &new.unshields, new.fees, paid, payable)
        .inspect_err(|e| {
            ic_msg!(c, "shield:refused {:?}", e);
        })?;
    {
        let mut u = ix.try_borrow_instruction_account(3)?;
        pool.block(
            u.get_data_mut()?,
            &offered,
            new.mints_used,
            &new.unshields,
            new.fees,
            new.height,
            new.head,
            new.payments,
        )?;
    }
    // Two books are kept, the engine's and this program's. They must agree to the lamport.
    if contained(|| engine::info(&new.state).map(|i| i.supply)) != Some(Ok(pool.supply)) {
        ic_msg!(c, "shield:refused supply mismatch");
        return Err(Fault::Insolvent.into());
    }
    pool.last_slot = slot;
    write_state(&ix, &at, &new.state)?;
    if new.fees > 0 {
        ix.try_borrow_instruction_account(1)?.checked_sub_lamports(new.fees)?;
        ix.try_borrow_instruction_account(0)?.checked_add_lamports(new.fees)?;
    }
    write_pool(&ix, 1, &pool)?;
    ic_msg!(
        c,
        "shield:block height={} head={} payments={} mints={} unshields={} state={}",
        new.height,
        new.head.iter().map(|b| format!("{b:02x}")).collect::<String>(),
        new.payments,
        new.mints_used,
        new.unshields.len(),
        new.state.len()
    );
    Ok(())
}

/// Anyone may call it; the money only goes to the address that the block named.
fn claim(c: &InvokeContext, index: u64) -> Out {
    let ix = c.transaction_context.get_current_instruction_context()?;
    let mut pool = read_pool(&ix, 0)?.live()?;
    owned(&ix, 1, &UNSHIELDS)?;
    let (dest, lamports) = {
        let mut u = ix.try_borrow_instruction_account(1)?;
        pool.claim(u.get_data_mut()?, index)?
    };
    if ix.get_key_of_instruction_account(2)?.to_bytes() != dest || is_fixed(&Pubkey::from(dest)) {
        return Err(InstructionError::InvalidArgument);
    }
    ix.try_borrow_instruction_account(0)?.checked_sub_lamports(lamports)?;
    ix.try_borrow_instruction_account(2)?.checked_add_lamports(lamports)?;
    write_pool(&ix, 0, &pool)?;
    ic_msg!(c, "shield:claim index={} lamports={}", index, lamports);
    Ok(())
}

fn as_admin(ix: &InstructionContext, f: impl FnOnce(&mut Pool)) -> Out {
    let mut pool = read_pool(ix, 0)?.live()?;
    if signer(ix, 1)? != pool.admin {
        return Err(InstructionError::MissingRequiredSignature);
    }
    f(&mut pool);
    write_pool(ix, 0, &pool)
}

fn extend_state(c: &mut InvokeContext, segment: u8, more: usize) -> Out {
    let ix = c.transaction_context.get_current_instruction_context()?;
    let payer = Pubkey::from(signer(&ix, 0)?);
    let key = *STATES.get(segment as usize).ok_or(InstructionError::InvalidArgument)?;
    owned(&ix, 1, &key)?;
    let (len, lamports) = {
        let a = ix.try_borrow_instruction_account(1)?;
        (a.get_data().len().saturating_add(more), a.get_lamports())
    };
    let need = c.environment_config.sysvar_cache().get_rent()?.minimum_balance(len);
    if need > lamports {
        let pay = need.saturating_sub(lamports);
        c.native_invoke_signed(system_instruction::transfer(&payer, &key, pay), &[])?;
    }
    let ix = c.transaction_context.get_current_instruction_context()?;
    ix.try_borrow_instruction_account(1)?.set_data_length(len)
}

#[cfg(test)]
mod mock_engine;
#[cfg(test)]
mod tests;
