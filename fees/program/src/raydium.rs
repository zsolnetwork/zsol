//! What this program knows about Raydium: the calls it is willing to sign, and how to recognise its own launch.
use crate::{calls::SYSTEM, derive, Res};
use pinocchio::{
    cpi::{invoke_signed, Signer},
    instruction::{InstructionAccount, InstructionView},
    AccountView, Address, ProgramResult,
};

pub const LAUNCHLAB: Address = Address::from_str_const("LanMV9sAd7wArD4vJFi2qDdfnVhFxYSUg6eADduJ3uj");
const POOLS: Address = Address::from_str_const("CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C");
const LOCKER: Address = Address::from_str_const("LockrWmn6K5twhz3y9w1dQERbmgSaRkfnTeTKbpofwE");

/// An account that the call pays into and the account of the mint it is paid in, by position.
pub struct Payout {
    pub account: usize,
    pub mint: usize,
}
pub struct Call {
    program: Address,
    selector: [u8; 8],
    pub payouts: &'static [Payout],
}

/// The complete list. Anchor selectors: the first eight bytes of sha256("global:<name>").
static CALLS: [Call; 3] = [
    // claim_platform_fee_from_vault: our part of the fee while the coin is on its launch curve, in the quote
    Call { program: LAUNCHLAB, selector: 0x75f1_c6a8_f8da_501d_u64.to_be_bytes(), payouts: &[Payout { account: 4, mint: 5 }] },
    // collect_creator_fee: the creator's part of every trade in the pool
    Call {
        program: POOLS,
        selector: 0x1416_567b_c61c_db84_u64.to_be_bytes(),
        payouts: &[Payout { account: 8, mint: 6 }, Payout { account: 9, mint: 7 }],
    },
    // collect_cp_fees: what the locked liquidity earned, in both currencies
    Call {
        program: LOCKER,
        selector: 0x081e_33c7_d1b8_f785_u64.to_be_bytes(),
        payouts: &[Payout { account: 8, mint: 12 }, Payout { account: 9, mint: 13 }],
    },
];
pub fn find(program: &Address, data: &[u8]) -> Option<&'static Call> {
    CALLS.iter().find(|c| program == &c.program && data.starts_with(&c.selector))
}

/// create_platform_config
pub const CREATE_PLATFORM: [u8; 8] = 0xb05a_c4af_fd71_dc14_u64.to_be_bytes();

/// Creates the launch platform with the vault in every role it has.
pub fn create_platform(vault: &AccountView, platform: &AccountView, pool_settings: &AccountView, system: &AccountView, data: &[u8], by: &[Signer]) -> ProgramResult {
    let v = vault.address();
    let metas = [
        InstructionAccount::writable_signer(v),   // owner, pays the rent
        InstructionAccount::readonly(v),          // receives the fees
        InstructionAccount::readonly(v),          // receives the position of the locked liquidity
        InstructionAccount::writable(platform.address()),
        InstructionAccount::readonly(pool_settings.address()),
        InstructionAccount::readonly(&SYSTEM),
        InstructionAccount::readonly(v),          // transfer fees, not used by this kind of coin
        InstructionAccount::readonly(v),          // vesting, not used
    ];
    invoke_signed(
        &InstructionView { program_id: &LAUNCHLAB, accounts: &metas, data },
        &[vault, vault, vault, platform, pool_settings, system, vault, vault],
        by,
    )
}

/// Is `launch` the launch of `coin` against `quote`, on the vault's platform, with the vault as creator?
pub fn launched_by(launch: &AccountView, coin: &Address, quote: &Address, vault: &Address) -> Res<bool> {
    // sha256("account:PoolState"), and the three fields that matter
    const KIND: [u8; 8] = 0xf7ed_e3f5_d7c3_de46_u64.to_be_bytes();
    const PLATFORM: usize = 173;
    const MINT: usize = 205;
    const CREATOR: usize = 333;

    if !launch.owned_by(&LAUNCHLAB) || launch.address() != &derive(&[b"pool", coin.as_ref(), quote.as_ref()], &LAUNCHLAB).0 {
        return Ok(false);
    }
    let platform = derive(&[b"platform_config", vault.as_ref()], &LAUNCHLAB).0;
    let data = launch.try_borrow()?;
    let field = |at: usize| data.get(at..at + 32);
    Ok(data.starts_with(&KIND) && field(PLATFORM) == Some(platform.as_ref()) && field(MINT) == Some(coin.as_ref()) && field(CREATOR) == Some(vault.as_ref()))
}
