//! The few things asked of Solana's own programs.
use crate::{ensure, Fault, Res};
use pinocchio::{
    cpi::{invoke_signed, Seed, Signer},
    instruction::{InstructionAccount, InstructionView},
    sysvars::{rent::Rent, Sysvar},
    AccountView, Address, ProgramResult,
};

pub const SYSTEM: Address = Address::new_from_array([0; 32]);
pub const LOADER: Address = Address::from_str_const("BPFLoaderUpgradeab1e11111111111111111111111");
pub const ASSOCIATED: Address = Address::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
const TOKEN: Address = Address::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const TOKEN_2022: Address = Address::from_str_const("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
pub const WRAPPED_SOL: Address = Address::from_str_const("So11111111111111111111111111111111111111112");

/// Which token program a mint belongs to. Raydium launches coins of both kinds.
#[derive(Clone, Copy)]
pub enum Token {
    Classic,
    Extended,
}
impl Token {
    pub fn of(mint: &AccountView) -> Res<Self> {
        if mint.owned_by(&TOKEN) {
            Ok(Token::Classic)
        } else if mint.owned_by(&TOKEN_2022) {
            Ok(Token::Extended)
        } else {
            Err(Fault::WrongAccount.into())
        }
    }
    pub fn id(self) -> &'static Address {
        match self {
            Token::Classic => &TOKEN,
            Token::Extended => &TOKEN_2022,
        }
    }
}

fn number(account: &AccountView, at: usize) -> Res<u64> {
    let data = account.try_borrow()?;
    let bytes = data.get(at..at + 8).and_then(|b| b.first_chunk::<8>()).ok_or(Fault::WrongAccount)?;
    Ok(u64::from_le_bytes(*bytes))
}
/// Token account: mint, owner, amount. Refuses an account of another mint or another owner.
pub fn balance(account: &AccountView, mint: &Address, owner: &Address) -> Res<u64> {
    {
        let data = account.try_borrow()?;
        ensure(data.len() >= 165 && data[..32] == *mint.as_ref() && data[32..64] == *owner.as_ref(), Fault::WrongAccount)?;
    }
    number(account, 64)
}
/// The balance of the vault's purse, 0 while it is not open. Refuses one that somebody else could spend from or close:
/// after the amount come an optional delegate at 72 and an optional close authority at 129.
pub fn untouched(purse: &AccountView, mint: &Address, owner: &Address) -> Res<u64> {
    if purse.owned_by(&SYSTEM) {
        return Ok(0);
    }
    ensure(purse.owned_by(&TOKEN) || purse.owned_by(&TOKEN_2022), Fault::VaultTouched)?;
    let amount = balance(purse, mint, owner)?;
    let data = purse.try_borrow()?;
    ensure(data[72..76] == [0; 4] && data[129..133] == [0; 4], Fault::VaultTouched)?;
    Ok(amount)
}
/// Mint: an optional authority in 36 bytes, then the supply.
pub fn supply(mint: &AccountView) -> Res<u64> {
    number(mint, 36)
}

pub fn send_sol(from: &AccountView, to: &AccountView, lamports: u64, by: &[Signer]) -> ProgramResult {
    let [a, b, c, d, e, f, g, h] = lamports.to_le_bytes();
    let metas = [InstructionAccount::writable_signer(from.address()), InstructionAccount::writable(to.address())];
    invoke_signed(&InstructionView { program_id: &SYSTEM, accounts: &metas, data: &[2, 0, 0, 0, a, b, c, d, e, f, g, h] }, &[from, to], by)
}

/// Makes a program account at a derived address. The single step "create account" refuses an address that already holds
/// a lamport, which would let anybody stand in the way, so this tops up, sizes and hands over separately.
pub fn create(program: &Address, payer: &AccountView, target: &AccountView, space: usize, seeds: &[Seed]) -> ProgramResult {
    let missing = Rent::get()?.try_minimum_balance(space)?.saturating_sub(target.lamports());
    if missing > 0 {
        send_sol(payer, target, missing, &[])?;
    }
    let by = [Signer::from(seeds)];
    let metas = [InstructionAccount::writable_signer(target.address())];
    let step = |data: &[u8]| invoke_signed(&InstructionView { program_id: &SYSTEM, accounts: &metas, data }, &[target], &by);
    let mut size = [0; 12];
    size[0] = 8;
    size[4..].copy_from_slice(&(space as u64).to_le_bytes());
    step(&size)?;
    let mut hand_over = [0; 36];
    hand_over[0] = 1;
    hand_over[4..].copy_from_slice(program.as_ref());
    step(&hand_over)
}

/// The checked transfer names the mint, so the token program compares it with both accounts once more.
pub fn send_token(kind: Token, from: &AccountView, mint: &AccountView, to: &AccountView, owner: &AccountView, amount: u64, by: &[Signer]) -> ProgramResult {
    let decimals = *mint.try_borrow()?.get(44).ok_or(Fault::WrongAccount)?;
    let mut data = [12; 10];
    data[1..9].copy_from_slice(&amount.to_le_bytes());
    data[9] = decimals;
    let metas = [
        InstructionAccount::writable(from.address()),
        InstructionAccount::readonly(mint.address()),
        InstructionAccount::writable(to.address()),
        InstructionAccount::readonly_signer(owner.address()),
    ];
    invoke_signed(&InstructionView { program_id: kind.id(), accounts: &metas, data: &data }, &[from, mint, to, owner], by)
}

pub fn burn(kind: Token, from: &AccountView, mint: &AccountView, owner: &AccountView, amount: u64, by: &[Signer]) -> ProgramResult {
    let mut data = [8; 9];
    data[1..].copy_from_slice(&amount.to_le_bytes());
    let metas = [InstructionAccount::writable(from.address()), InstructionAccount::writable(mint.address()), InstructionAccount::readonly_signer(owner.address())];
    invoke_signed(&InstructionView { program_id: kind.id(), accounts: &metas, data: &data }, &[from, mint, owner], by)
}

/// Program data of the upgradeable loader: kind 3, slot, then the authority as an option.
pub fn upgrade_authority_is(program_data: &AccountView, who: &Address) -> Res<bool> {
    ensure(program_data.owned_by(&LOADER), Fault::WrongAccount)?;
    let data = program_data.try_borrow()?;
    Ok(data.len() >= 45 && data[..4] == [3, 0, 0, 0] && data[12] == 1 && data[13..45] == *who.as_ref())
}
