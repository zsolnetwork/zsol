//! Test-only stand-in with the engine's interface. State: count of blocks. Block: one command byte.
pub struct Ctx<'a> {
    pub mints: &'a [Mint],
}
pub struct Mint {
    pub addr: Vec<u8>,
    pub lamports: u64,
}
pub struct Applied {
    pub state: Vec<u8>,
    pub mints_used: usize,
    pub unshields: Vec<([u8; 32], u64)>,
    pub height: u64,
    pub head: [u8; 32],
    pub fees: u64,
    pub payments: u32,
}
pub struct Info {
    pub supply: u64,
}
/// The mock's supply is always zero, so tests that move value stop at the program's own books.
pub fn info(_: &[u8]) -> Result<Info, &'static str> {
    Ok(Info { supply: 0 })
}
pub fn genesis() -> Vec<u8> {
    vec![0; 8]
}
pub fn valid_address(a: &[u8]) -> bool {
    assert!(a != b"panic");
    a.starts_with(b"ok")
}
/// Block: `b'!'` panics, else dest[32] ++ lamports:u64, taking every offered mint.
pub fn apply_block(state: &[u8], block: &[u8], ctx: &Ctx) -> Result<Applied, &'static str> {
    if block == b"!" {
        panic!("hostile bytes")
    }
    if block.len() != 40 {
        return Err("proof");
    }
    let h = u64::from_le_bytes(state.try_into().unwrap());
    let v = u64::from_le_bytes(block[32..].try_into().unwrap());
    assert!(ctx.mints.iter().all(|m| m.addr.starts_with(b"ok") && m.lamports > 0));
    Ok(Applied {
        state: h.checked_add(1).unwrap().to_le_bytes().to_vec(),
        mints_used: ctx.mints.len(),
        unshields: if v > 0 { vec![(block[..32].try_into().unwrap(), v)] } else { vec![] },
        height: h,
        head: [h as u8; 32],
        fees: if v > 0 { 100_000 } else { 0 },
        payments: (v > 0) as u32,
    })
}
