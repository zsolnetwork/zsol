//! The one account this program keeps. 160 bytes, little endian:
//!
//! ```text
//!   0  version 1, then 1 if the quote belongs to Token 2022
//!   8  quote withdrawn    16  coins burned    24  number of burns
//!  32  coin          64  quote              96  custodian      128  launcher
//! ```
//! `coin` is zero until Register. What the vault holds is not written down here: it is the balance of its purse, and that
//! plus what was withdrawn is everything it ever received.
use crate::{calls::Token, ensure, Fault, Res};
use pinocchio::{error::ProgramError, AccountView, Address, ProgramResult};

pub const LEDGER_LEN: usize = core::mem::size_of::<Ledger>();

/// Bytes rather than a u64, so the struct can sit at any address.
#[repr(transparent)]
pub struct Counter([u8; 8]);
impl Counter {
    pub fn get(&self) -> u64 {
        u64::from_le_bytes(self.0)
    }
    pub fn add(&mut self, n: u64) -> ProgramResult {
        self.0 = self.get().checked_add(n).ok_or(Fault::NumberTooLarge)?.to_le_bytes();
        Ok(())
    }
}

#[repr(C)]
pub struct Ledger {
    version: [u8; 8],
    pub withdrawn: Counter,
    pub burned: Counter,
    pub burns: Counter,
    pub coin: [u8; 32],
    pub quote: [u8; 32],
    pub custodian: [u8; 32],
    pub launcher: [u8; 32],
}
const _: () = assert!(LEDGER_LEN == 160 && core::mem::align_of::<Ledger>() == 1);

impl Ledger {
    pub fn set_quote_kind(&mut self, kind: Token) {
        self.version[1] = matches!(kind, Token::Extended) as u8;
    }
    pub fn quote_kind(&self) -> Token {
        if self.version[1] == 1 { Token::Extended } else { Token::Classic }
    }
    pub fn has_coin(&self) -> bool {
        self.coin != [0; 32]
    }
    fn view(account: &mut AccountView) -> Res<&mut Ledger> {
        ensure(account.data_len() == LEDGER_LEN, Fault::WrongAccount)?;
        // SAFETY: the length matches, every bit pattern is valid, the alignment is 1, and each instruction makes this
        // view once and reads the account through nothing else.
        Ok(unsafe { &mut *account.data_mut_ptr().cast() })
    }
    /// For an account that was created a moment ago and is all zero.
    pub fn fresh(account: &mut AccountView) -> Res<&mut Ledger> {
        let l = Self::view(account)?;
        l.version[0] = 1;
        Ok(l)
    }
}

/// Only Open makes accounts for this program and it makes one, so the owner and the version are proof enough.
pub fn load<'a>(program: &Address, account: &'a mut AccountView) -> Result<&'a mut Ledger, ProgramError> {
    ensure(account.owned_by(program), Fault::WrongAccount)?;
    let l = Ledger::view(account)?;
    ensure(l.version[0] == 1, Fault::WrongAccount)?;
    Ok(l)
}
