//! Account layouts, queues and money accounting. Plain `std`, no chain types, no panics.
//!
//! Money: every lamport the pool owes belongs to exactly one of three totals.
//!
//!     supply    inside shielded notes, spendable by proofs only
//!     queued    paid in by Shield, not yet minted by a block
//!     unclaimed taken out of the shielded side by a block, not yet paid by Claim
//!
//! `check_solvent` runs at the end of every instruction that touches the pool.

pub type Res<T> = Result<T, Fault>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    BadLayout,
    AlreadyInit,
    NotInit,
    Paused,
    CapPerTx,
    CapTotal,
    TooSmall,
    BadAddress,
    MintQueueFull,
    UnshieldQueueFull,
    MintsUsed,
    NoSuchClaim,
    Insolvent,
    Overflow,
    StateTooSmall,
    HeightOrder,
    TooSoon,
    UnshieldTooSmall,
    UnpayableAddress,
    FeeTooSmall,
    TooManyUnshields,
}

pub const POOL_LEN: usize = 256;
pub const POOL_MAGIC: &[u8; 8] = b"SHPOOL01";
pub const STATE_MAGIC: &[u8; 8] = b"SHSTAT01";
pub const BUFFER_MAGIC: &[u8; 8] = b"SHBUFF01";

/// Longest shielded address a Shield may carry.
pub const MAX_ADDR_LEN: usize = 2048;
pub const MINT_SLOT: usize = 16 + MAX_ADDR_LEN;
pub const MINT_SLOTS: usize = 256;
pub const MINTS_LEN: usize = MINT_SLOT * MINT_SLOTS;
/// At most this many queued mints are offered to one block.
pub const MAX_MINTS_PER_BLOCK: usize = 16;

pub const UNSHIELD_SLOT: usize = 56;
pub const UNSHIELD_SLOTS: usize = 4096;
pub const UNSHIELDS_LEN: usize = UNSHIELD_SLOT * UNSHIELD_SLOTS;

/// Smallest deposit. Keeps the 256 mint slots from being filled for nothing.
pub const MIN_SHIELD: u64 = 1_000_000;

/// Largest deposit the engine can mint (51-bit note values). A larger one could never leave the queue.
pub const MAX_SHIELD: u64 = (1 << 51) - 1;

/// Smallest unshield: the rent minimum of an empty account under `Rent::default()`, so that Claim
/// can always open the destination. Together with `UnpayableAddress` this means that every queued
/// unshield can be claimed by anyone at any time, and so the queue can always be emptied.
pub const MIN_UNSHIELD: u64 = 890_880;

/// Least fee per payment, paid to the sender of the block. It covers the upload of a one-payment
/// block (18 or so transactions) with something left for the claim.
pub const MIN_FEE_PER_PAYMENT: u64 = 100_000;

/// Slots that must pass after a block before the next. Checked before the proof, so it also bounds
/// how many proofs a validator can be made to check.
pub const GAP_PAYMENTS: u64 = 4;
/// Same, for a block that only mints. Cheap to make, so rarer.
pub const GAP_MINTS: u64 = 25;
/// Same, for a block with neither. Such blocks only move the chain's height on when nothing else does.
pub const GAP_EMPTY: u64 = 1_500;

pub const STATE_HEADER: usize = 16;
pub const BUFFER_HEADER: usize = 40;

fn u64_at(d: &[u8], at: usize) -> Res<u64> {
    let end = at.checked_add(8).ok_or(Fault::BadLayout)?;
    let b = d.get(at..end).ok_or(Fault::BadLayout)?;
    b.try_into().map(u64::from_le_bytes).map_err(|_| Fault::BadLayout)
}
fn put(d: &mut [u8], at: usize, b: &[u8]) -> Res<()> {
    let end = at.checked_add(b.len()).ok_or(Fault::BadLayout)?;
    d.get_mut(at..end).ok_or(Fault::BadLayout)?.copy_from_slice(b);
    Ok(())
}
fn key_at(d: &[u8], at: usize) -> Res<[u8; 32]> {
    let end = at.checked_add(32).ok_or(Fault::BadLayout)?;
    d.get(at..end).and_then(|b| b.try_into().ok()).ok_or(Fault::BadLayout)
}
fn add(a: u64, b: u64) -> Res<u64> {
    a.checked_add(b).ok_or(Fault::Overflow)
}
fn sub(a: u64, b: u64) -> Res<u64> {
    a.checked_sub(b).ok_or(Fault::Insolvent)
}

/// The pool account. Offsets are fixed; `shared/program.json` lists them for other readers.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Pool {
    /// Before Init: the key that genesis allows to run Init. After: the admin.
    pub admin: [u8; 32],
    pub init: bool,
    pub paused: bool,
    pub cap_total: u64,
    pub cap_tx: u64,
    /// Lamports the account held at Init. Never counted as backing.
    pub reserve: u64,
    pub supply: u64,
    pub queued: u64,
    pub unclaimed: u64,
    /// Fees taken by blocks so far. Each block's fees go to the account that submitted it.
    pub fees: u64,
    pub height: u64,
    pub head: [u8; 32],
    pub blocks: u64,
    pub total_in: u64,
    pub total_out: u64,
    pub payments: u64,
    pub mint_next: u64,
    pub mint_done: u64,
    pub unshield_next: u64,
    pub claimed: u64,
    /// Slot of the last accepted block.
    pub last_slot: u64,
}

impl Pool {
    pub fn read(d: &[u8]) -> Res<Pool> {
        if d.len() != POOL_LEN || d.get(..8) != Some(&POOL_MAGIC[..]) {
            return Err(Fault::BadLayout);
        }
        let flag = |at: usize| match d.get(at) {
            Some(0) => Ok(false),
            Some(1) => Ok(true),
            _ => Err(Fault::BadLayout),
        };
        Ok(Pool {
            init: flag(8)?,
            paused: flag(9)?,
            admin: key_at(d, 16)?,
            cap_total: u64_at(d, 48)?,
            cap_tx: u64_at(d, 56)?,
            reserve: u64_at(d, 64)?,
            supply: u64_at(d, 72)?,
            queued: u64_at(d, 80)?,
            unclaimed: u64_at(d, 88)?,
            fees: u64_at(d, 96)?,
            height: u64_at(d, 104)?,
            head: key_at(d, 112)?,
            blocks: u64_at(d, 144)?,
            total_in: u64_at(d, 152)?,
            total_out: u64_at(d, 160)?,
            payments: u64_at(d, 168)?,
            mint_next: u64_at(d, 176)?,
            mint_done: u64_at(d, 184)?,
            unshield_next: u64_at(d, 192)?,
            claimed: u64_at(d, 200)?,
            last_slot: u64_at(d, 208)?,
        })
    }

    pub fn write(&self, d: &mut [u8]) -> Res<()> {
        if d.len() != POOL_LEN {
            return Err(Fault::BadLayout);
        }
        put(d, 0, POOL_MAGIC)?;
        put(d, 8, &[self.init as u8, self.paused as u8])?;
        put(d, 16, &self.admin)?;
        put(d, 112, &self.head)?;
        for (at, v) in [
            (48, self.cap_total),
            (56, self.cap_tx),
            (64, self.reserve),
            (72, self.supply),
            (80, self.queued),
            (88, self.unclaimed),
            (96, self.fees),
            (104, self.height),
            (144, self.blocks),
            (152, self.total_in),
            (160, self.total_out),
            (168, self.payments),
            (176, self.mint_next),
            (184, self.mint_done),
            (192, self.unshield_next),
            (200, self.claimed),
            (208, self.last_slot),
        ] {
            put(d, at, &v.to_le_bytes())?;
        }
        Ok(())
    }

    pub fn live(self) -> Res<Pool> {
        if self.init { Ok(self) } else { Err(Fault::NotInit) }
    }

    pub fn owed(&self) -> Res<u64> {
        add(add(self.supply, self.queued)?, self.unclaimed)
    }

    /// pool lamports - reserve >= supply + queued + unclaimed
    pub fn check_solvent(&self, lamports: u64) -> Res<()> {
        if sub(lamports, self.reserve)? < self.owed()? {
            return Err(Fault::Insolvent);
        }
        Ok(())
    }

    /// Books a deposit and stores it in the mint queue.
    pub fn shield(&mut self, mints: &mut [u8], lamports: u64, addr: &[u8]) -> Res<u64> {
        if self.paused {
            return Err(Fault::Paused);
        }
        if lamports < MIN_SHIELD {
            return Err(Fault::TooSmall);
        }
        if lamports > self.cap_tx.min(MAX_SHIELD) {
            return Err(Fault::CapPerTx);
        }
        if add(self.owed()?, lamports)? > self.cap_total {
            return Err(Fault::CapTotal);
        }
        if addr.is_empty() || addr.len() > MAX_ADDR_LEN {
            return Err(Fault::BadAddress);
        }
        if sub(self.mint_next, self.mint_done)? >= MINT_SLOTS as u64 {
            return Err(Fault::MintQueueFull);
        }
        let index = self.mint_next;
        let slot = mint_slot(index);
        if mints.len() != MINTS_LEN {
            return Err(Fault::BadLayout);
        }
        put(mints, slot, &lamports.to_le_bytes())?;
        put(mints, slot.saturating_add(8), &(addr.len() as u64).to_le_bytes())?;
        put(mints, slot.saturating_add(16), addr)?;
        self.mint_next = add(index, 1)?;
        self.queued = add(self.queued, lamports)?;
        self.total_in = add(self.total_in, lamports)?;
        Ok(index)
    }

    /// Refuses a block that comes less than `gap` slots after the last one.
    pub fn check_gap(&self, slot: u64, gap: u64) -> Res<()> {
        if self.blocks > 0 && slot < self.last_slot.saturating_add(gap) {
            return Err(Fault::TooSoon);
        }
        Ok(())
    }

    /// Rules on a verified block's public outcome that keep spam dear and every unshield payable.
    pub fn check_policy(
        &self,
        slot: u64,
        mints_used: usize,
        outs: &[([u8; 32], u64)],
        fees: u64,
        payments: u32,
        payable: impl Fn(&[u8; 32]) -> bool,
    ) -> Res<()> {
        let gap = match (payments, mints_used) {
            (0, 0) => GAP_EMPTY,
            (0, _) => GAP_MINTS,
            _ => GAP_PAYMENTS,
        };
        self.check_gap(slot, gap)?;
        if fees < MIN_FEE_PER_PAYMENT.saturating_mul(payments as u64) {
            return Err(Fault::FeeTooSmall);
        }
        if outs.len() > payments as usize {
            return Err(Fault::TooManyUnshields);
        }
        if outs.iter().any(|o| o.1 < MIN_UNSHIELD) {
            return Err(Fault::UnshieldTooSmall);
        }
        if !outs.iter().all(|o| payable(&o.0)) {
            return Err(Fault::UnpayableAddress);
        }
        Ok(())
    }

    /// The oldest queued mints, in order, at most `MAX_MINTS_PER_BLOCK`.
    pub fn waiting(&self, mints: &[u8]) -> Res<Vec<(Vec<u8>, u64)>> {
        if mints.len() != MINTS_LEN {
            return Err(Fault::BadLayout);
        }
        let end = self.mint_next.min(self.mint_done.saturating_add(MAX_MINTS_PER_BLOCK as u64));
        (self.mint_done..end)
            .map(|i| {
                let at = mint_slot(i);
                let (v, n) = (u64_at(mints, at)?, u64_at(mints, at.saturating_add(8))? as usize);
                let from = at.saturating_add(16);
                if n > MAX_ADDR_LEN {
                    return Err(Fault::BadLayout);
                }
                let addr = mints.get(from..from.saturating_add(n)).ok_or(Fault::BadLayout)?;
                Ok((addr.to_vec(), v))
            })
            .collect()
    }

    /// Books an accepted block. `offered` is what `waiting` returned for it.
    #[allow(clippy::too_many_arguments)]
    pub fn block(
        &mut self,
        unshields: &mut [u8],
        offered: &[(Vec<u8>, u64)],
        mints_used: usize,
        outs: &[([u8; 32], u64)],
        fees: u64,
        height: u64,
        head: [u8; 32],
        payments: u32,
    ) -> Res<()> {
        if self.blocks > 0 && height != add(self.height, 1)? {
            return Err(Fault::HeightOrder);
        }
        let used = offered.get(..mints_used).ok_or(Fault::MintsUsed)?;
        for (_, v) in used {
            self.queued = sub(self.queued, *v)?;
            self.supply = add(self.supply, *v)?;
        }
        self.mint_done = add(self.mint_done, mints_used as u64)?;
        self.supply = sub(self.supply, fees)?;
        self.fees = add(self.fees, fees)?;
        if unshields.len() != UNSHIELDS_LEN {
            return Err(Fault::BadLayout);
        }
        // A slot is free while its lamports are zero. Slots are reused, indexes never are.
        let mut slot = 0usize;
        for (dest, v) in outs {
            if *v == 0 {
                return Err(Fault::BadLayout);
            }
            while slot < UNSHIELD_SLOTS && u64_at(unshields, unshield_at(slot).saturating_add(8))? != 0 {
                slot = slot.saturating_add(1);
            }
            if slot >= UNSHIELD_SLOTS {
                return Err(Fault::UnshieldQueueFull);
            }
            let at = unshield_at(slot);
            put(unshields, at, &self.unshield_next.to_le_bytes())?;
            put(unshields, at.saturating_add(8), &v.to_le_bytes())?;
            put(unshields, at.saturating_add(16), dest)?;
            put(unshields, at.saturating_add(48), &height.to_le_bytes())?;
            self.unshield_next = add(self.unshield_next, 1)?;
            self.supply = sub(self.supply, *v)?;
            self.unclaimed = add(self.unclaimed, *v)?;
        }
        self.height = height;
        self.head = head;
        self.blocks = add(self.blocks, 1)?;
        self.payments = add(self.payments, payments as u64)?;
        Ok(())
    }

    /// Frees the slot of unshield `index` and returns who is owed what.
    pub fn claim(&mut self, unshields: &mut [u8], index: u64) -> Res<([u8; 32], u64)> {
        if unshields.len() != UNSHIELDS_LEN {
            return Err(Fault::BadLayout);
        }
        for slot in 0..UNSHIELD_SLOTS {
            let at = unshield_at(slot);
            let v = u64_at(unshields, at.saturating_add(8))?;
            if v != 0 && u64_at(unshields, at)? == index {
                let dest = key_at(unshields, at.saturating_add(16))?;
                put(unshields, at, &[0; UNSHIELD_SLOT])?;
                self.unclaimed = sub(self.unclaimed, v)?;
                self.total_out = add(self.total_out, v)?;
                self.claimed = add(self.claimed, 1)?;
                return Ok((dest, v));
            }
        }
        Err(Fault::NoSuchClaim)
    }
}

fn mint_slot(index: u64) -> usize {
    ((index % MINT_SLOTS as u64) as usize).saturating_mul(MINT_SLOT)
}
fn unshield_at(slot: usize) -> usize {
    slot.saturating_mul(UNSHIELD_SLOT)
}

/// Joins the state segments: magic, length, then the engine's bytes across the segments in order.
pub fn read_state(segments: &[&[u8]]) -> Res<Vec<u8>> {
    let first = segments.first().ok_or(Fault::BadLayout)?;
    if first.get(..8) != Some(&STATE_MAGIC[..]) {
        return Err(Fault::BadLayout);
    }
    let len = usize::try_from(u64_at(first, 8)?).map_err(|_| Fault::BadLayout)?;
    let total = segments.iter().fold(0usize, |a, s| a.saturating_add(s.len()));
    if len > total.saturating_sub(STATE_HEADER) {
        return Err(Fault::StateTooSmall);
    }
    let mut out = Vec::with_capacity(len);
    let mut skip = STATE_HEADER;
    for s in segments {
        let left = len.saturating_sub(out.len());
        let body = s.get(skip..).unwrap_or(&[]);
        out.extend_from_slice(body.get(..left.min(body.len())).unwrap_or(&[]));
        skip = 0;
    }
    if out.len() == len { Ok(out) } else { Err(Fault::StateTooSmall) }
}

/// Splits `state` into the bytes for each segment. Returned chunks start at the segment's byte 0.
pub fn split_state(state: &[u8], sizes: &[usize]) -> Res<Vec<Vec<u8>>> {
    let total = sizes.iter().fold(0usize, |a, s| a.saturating_add(*s));
    if sizes.first().copied().unwrap_or(0) < STATE_HEADER
        || state.len() > total.saturating_sub(STATE_HEADER)
    {
        return Err(Fault::StateTooSmall);
    }
    let mut all = Vec::with_capacity(state.len().saturating_add(STATE_HEADER));
    all.extend_from_slice(STATE_MAGIC);
    all.extend_from_slice(&(state.len() as u64).to_le_bytes());
    all.extend_from_slice(state);
    let mut rest = &all[..];
    let mut out = Vec::new();
    for s in sizes {
        let (a, b) = rest.split_at(rest.len().min(*s));
        out.push(a.to_vec());
        rest = b;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pool() -> Pool {
        Pool { init: true, cap_total: 100_000_000, cap_tx: 50_000_000, reserve: 7, ..Pool::default() }
    }

    #[test]
    fn layout_round_trip() {
        let mut p = pool();
        (p.admin, p.head, p.paused, p.claimed, p.height) = ([3; 32], [4; 32], true, 9, 12);
        let mut d = vec![0; POOL_LEN];
        p.write(&mut d).unwrap();
        assert_eq!(Pool::read(&d).unwrap(), p);
        d[8] = 2;
        assert_eq!(Pool::read(&d), Err(Fault::BadLayout));
        assert_eq!(Pool::read(&d[..9]), Err(Fault::BadLayout));
    }

    #[test]
    fn caps_pause_and_bounds() {
        let (mut p, mut m) = (pool(), vec![0; MINTS_LEN]);
        assert_eq!(p.shield(&mut m, MIN_SHIELD - 1, b"a"), Err(Fault::TooSmall));
        assert_eq!(p.shield(&mut m, 50_000_001, b"a"), Err(Fault::CapPerTx));
        assert_eq!(p.shield(&mut m, MIN_SHIELD, b""), Err(Fault::BadAddress));
        assert_eq!(p.shield(&mut m, MIN_SHIELD, &[0; MAX_ADDR_LEN + 1]), Err(Fault::BadAddress));
        p.shield(&mut m, 50_000_000, b"a").unwrap();
        p.shield(&mut m, 50_000_000, &[1; MAX_ADDR_LEN]).unwrap();
        assert_eq!(p.shield(&mut m, MIN_SHIELD, b"a"), Err(Fault::CapTotal));
        p.cap_total = u64::MAX;
        p.paused = true;
        assert_eq!(p.shield(&mut m, MIN_SHIELD, b"a"), Err(Fault::Paused));
    }

    #[test]
    fn queue_wraps_and_fills() {
        let (mut p, mut m, mut u) = (pool(), vec![0; MINTS_LEN], vec![0; UNSHIELDS_LEN]);
        p.cap_total = u64::MAX;
        for i in 0..MINT_SLOTS as u64 {
            p.shield(&mut m, MIN_SHIELD + i, &i.to_le_bytes()).unwrap();
        }
        assert_eq!(p.shield(&mut m, MIN_SHIELD, b"a"), Err(Fault::MintQueueFull));
        let w = p.waiting(&m).unwrap();
        assert_eq!(w.len(), MAX_MINTS_PER_BLOCK);
        assert_eq!(w[5], (5u64.to_le_bytes().to_vec(), MIN_SHIELD + 5));
        assert_eq!(p.clone().block(&mut u, &w, 17, &[], 0, 0, [0; 32], 0), Err(Fault::MintsUsed));
        p.block(&mut u, &w, 3, &[], 0, 0, [0; 32], 0).unwrap();
        p.shield(&mut m, MIN_SHIELD, b"wrapped").unwrap();
        assert_eq!(p.waiting(&m).unwrap()[0].1, MIN_SHIELD + 3);
        assert_eq!(p.owed().unwrap(), p.total_in);
    }

    #[test]
    fn money_moves_once() {
        let (mut p, mut m, mut u) = (pool(), vec![0; MINTS_LEN], vec![0; UNSHIELDS_LEN]);
        let mut lamports = 7;
        p.shield(&mut m, 10_000_000, b"x").unwrap();
        lamports += 10_000_000;
        p.check_solvent(lamports).unwrap();
        assert_eq!(p.check_solvent(lamports - 1), Err(Fault::Insolvent));
        let w = p.waiting(&m).unwrap();
        // More out than was ever put in is refused, whatever the engine says.
        assert_eq!(
            p.clone().block(&mut u.clone(), &w, 1, &[([9; 32], 10_000_001)], 0, 0, [0; 32], 1),
            Err(Fault::Insolvent)
        );
        p.block(&mut u, &w, 1, &[([9; 32], 4_000_000), ([8; 32], 1)], 5, 0, [1; 32], 1).unwrap();
        assert_eq!((p.supply, p.queued, p.unclaimed, p.fees), (5_999_994, 0, 4_000_001, 5));
        assert_eq!(p.clone().block(&mut u, &[], 0, &[], 0, 5, [0; 32], 0), Err(Fault::HeightOrder));
        assert_eq!(p.claim(&mut u, 1).unwrap(), ([8; 32], 1));
        assert_eq!(p.claim(&mut u, 1), Err(Fault::NoSuchClaim));
        assert_eq!(p.claim(&mut u, 0).unwrap(), ([9; 32], 4_000_000));
        assert_eq!(p.claim(&mut u, 0), Err(Fault::NoSuchClaim));
        lamports -= 4_000_001;
        p.check_solvent(lamports).unwrap();
        // Freed slots take new indexes.
        p.block(&mut u, &[], 0, &[([7; 32], 2)], 0, 1, [2; 32], 0).unwrap();
        assert_eq!(p.claim(&mut u, 2).unwrap(), ([7; 32], 2));
    }

    #[test]
    fn policy() {
        let mut p = pool();
        let ok = |_: &[u8; 32]| true;
        let out = |v| vec![([1; 32], v)];
        // The first block may come at any time.
        p.check_policy(0, 0, &[], 0, 0, ok).unwrap();
        (p.blocks, p.last_slot) = (1, 1000);
        for (payments, mints, fee, gap) in
            [(1, 0, MIN_FEE_PER_PAYMENT, GAP_PAYMENTS), (0, 1, 0, GAP_MINTS), (0, 0, 0, GAP_EMPTY)]
        {
            let at = |s| p.check_policy(s, mints, &[], fee, payments, ok);
            assert_eq!(at(1000 + gap - 1), Err(Fault::TooSoon));
            assert_eq!(at(1000 + gap), Ok(()));
        }
        let of = |outs: &[_], fee, n| p.check_policy(5000, 0, outs, fee, n, |k| *k != [2; 32]);
        assert_eq!(of(&out(MIN_UNSHIELD), 200_000, 2), Ok(()));
        assert_eq!(of(&out(MIN_UNSHIELD), 199_999, 2), Err(Fault::FeeTooSmall));
        assert_eq!(of(&out(MIN_UNSHIELD - 1), 100_000, 1), Err(Fault::UnshieldTooSmall));
        assert_eq!(of(&[([2; 32], 1 << 30)], 100_000, 1), Err(Fault::UnpayableAddress));
        let two = [out(1 << 30), out(1 << 30)].concat();
        assert_eq!(of(&two, 100_000, 1), Err(Fault::TooManyUnshields));
    }

    #[test]
    fn unshield_queue_full() {
        let (mut p, mut u) = (pool(), vec![0; UNSHIELDS_LEN]);
        p.supply = 1 << 40;
        let outs = vec![([1; 32], 1); UNSHIELD_SLOTS];
        p.block(&mut u, &[], 0, &outs, 0, 0, [0; 32], 0).unwrap();
        assert_eq!(p.clone().block(&mut u, &[], 0, &outs[..1], 0, 1, [0; 32], 0), Err(Fault::UnshieldQueueFull));
        p.claim(&mut u, 77).unwrap();
        p.block(&mut u, &[], 0, &outs[..1], 0, 1, [0; 32], 0).unwrap();
    }

    #[test]
    fn state_segments() {
        let s: Vec<u8> = (0..100u8).collect();
        for sizes in [vec![116], vec![200], vec![16, 100], vec![50, 0, 66], vec![40, 40, 40]] {
            let parts = split_state(&s, &sizes).unwrap();
            let full: Vec<Vec<u8>> = parts
                .iter()
                .zip(&sizes)
                .map(|(p, n)| [p.clone(), vec![0xee; n - p.len()]].concat())
                .collect();
            let refs: Vec<&[u8]> = full.iter().map(|x| &x[..]).collect();
            assert_eq!(read_state(&refs).unwrap(), s);
        }
        assert_eq!(split_state(&s, &[115]), Err(Fault::StateTooSmall));
        assert_eq!(split_state(&s, &[8, 500]), Err(Fault::StateTooSmall));
        let mut bad = split_state(&s, &[116]).unwrap().remove(0);
        bad[8..16].copy_from_slice(&u64::MAX.to_le_bytes());
        assert_eq!(read_state(&[&bad]), Err(Fault::StateTooSmall));
    }
}
