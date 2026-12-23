//! Notes and their delivery (Section A.9.2), and the openings of descriptors (Section A.2).
use crate::{keys::*, *};
use delivery::{hash::*, Dk, Mu};
use facts::values::{self as v, Mask};

pub type Mem = [u8; 528];
pub fn label_out(pad: &Dg) -> Dg { b2("HN label out", &by(pad)) }
pub fn label_fee(a: &Dg) -> Dg { b2("HN label fee", &by(a)) }

/// The opening of a note commitment. rcm and s are the expanded key and the mask.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Note { pub kind: u64, pub v: u64, pub psi: Dg, pub rcm: Dg, pub s: Mask, pub pk: Dg }
impl Note {
    pub fn cm(&self) -> Dg { v::cm(self.kind, self.v, &self.psi, &self.rcm, &self.pk, &self.s) }
    fn of(kind: u64, val: u64, psi: &Dg, rcm: &Dg, pk: &Dg) -> Note { let (rcm, s) = v::ex("rcm", rcm); Note { kind, v: val, psi: *psi, rcm, s, pk: *pk } }
    /// an output made from the note key kn; a test edits the tag, as it does in keys.rs
    pub fn output(kn: &Dg, pk: &Dg, val: u64, psi: &Dg) -> Note { Note::of(v::OUTPUT, val, psi, &f(kn, if on("keys.text.note") { "rcm" } else { "rcm2" }, &[&by(pk), &val.to_le_bytes(), &by(psi)]), pk) }
    /// rule K7
    pub fn mint(t: u64, i: u64, val: u64, pk: &Dg) -> Note { let w = bytes(&[t, i, val]); Note::of(v::MINT, val, &b2("HN mint psi", &[&w[..], &by(pk)].concat()), &hh("mint", &[&w[..16], &by(pk), &w[16..]]), pk) }
    /// a dummy, from the plan's randomness (rule E6)
    pub fn dummy(r: &Dg, pos: usize, psi: &Dg) -> Note { Note::of(v::OUTPUT, 0, psi, &f(r, "dum.rcm", &[&[pos as u8]]), &f(r, "dum.pk", &[&[pos as u8]])) }
}
fn header_pad(kn: &Dg, x: &Dg) -> u64 { u64::from_le_bytes(fa(kn, "pad", &[&by(x)])) }
pub fn header(kn: &Dg, x: &Dg, val: u64) -> u64 { val ^ header_pad(kn, x) }
/// Open: unmask the header, test the zero bits and recompute cm.
pub fn open(kn: &Dg, pk: &Dg, hdr: u64, cm: &Dg, psi: &Dg) -> Option<Note> { let p = hdr ^ header_pad(kn, cm); let n = Note::output(kn, pk, p & MAX, psi);
    (holds("open.zero", p <= MAX) & holds("open.cm", n.cm() == *cm)).then_some(n) }
fn mac(k: &Dg, ad: &Dg, cm: &Dg, t: &[u8]) -> [u8; 16] { fa(k, "mem.mac", &[&by(ad), &by(cm), t]) }
/// The text, of at most 510 bytes, is preceded by its length and padded with zeros, then encrypted by SIV.
pub fn seal(kn: &Dg, ad: &Dg, cm: &Dg, text: &[u8]) -> Mem { let mut t = [0; 512]; t[..2].copy_from_slice(&(text.len() as u16).to_le_bytes()); t[2..2 + text.len()].copy_from_slice(text);
    let k = f(kn, "mem", &[]); let m = mac(&k, ad, cm, &t); [&m[..], &xor::<512>(&t, &fa::<512>(&k, "mem.pad", &[&m]))].concat().try_into().unwrap() }
pub fn unseal(kn: &Dg, ad: &Dg, cm: &Dg, mem: &Mem) -> Option<Vec<u8>> { let k = f(kn, "mem", &[]); let t: [u8; 512] = xor(&mem[16..], &fa::<512>(&k, "mem.pad", &[&mem[..16]]));
    let n = u16::from_le_bytes([t[0], t[1]]) as usize; (holds("mem.mac", eq(&mac(&k, ad, cm, &t), &mem[..16])) && n <= 510).then(|| t[2..2 + n].to_vec()) }

// secrets of a position
pub fn mask_a(theta: &Dg, inner: &Dg) -> Mask { v::h2("theta a", &[by(theta), by(inner)].concat(), 12).try_into().unwrap() }
pub fn pad_secrets(theta: &Dg, au: &Dg) -> ([u64; 3], Mask) { let w = v::h2("theta pad", &[by(theta), by(au)].concat(), 15); (w[..3].try_into().unwrap(), w[3..].try_into().unwrap()) }
pub fn pad_of(theta: &Dg, au: &Dg) -> Dg { let (r, s) = pad_secrets(theta, au); v::pad(au, &r, &s) }
/// A descriptor and its mask.
pub fn descriptor(theta: &Dg, y: u64, val: u64, au: &Dg, id: &Dg) -> (Dg, Mask) { let i = v::descriptor_inner(y, val, au, id); let s = mask_a(theta, &i); (v::com("cm", &i, &s), s) }
pub fn pay_theta(ovk: &Dg, a_l: &Dg, pos: usize, fs: &Dg) -> Dg { f(ovk, "th", &[&by(a_l), &[pos as u8], &by(fs)]) }
pub fn pay_seed<K: Dk>(ovk: &Dg, ad: &Dg, adr: &Adr, fs: &Dg) -> Mu { K::seed(fa(ovk, "seed", &[K::hid(), &by(ad), adr, &by(fs)])) }
pub fn note_key(mu: &Mu, ad: &Dg, dv: &[u8; 16], pk: &Dg) -> Dg { g("note", &[mu, &by(ad), dv, &by(pk)]) }
pub fn out_mask(ovk: &Dg, ad: &Dg, cm: &Dg, fs: &Dg) -> Adr { fa(ovk, "out", &[&by(ad), &by(cm), &by(fs)]) }

/// The half of a delivery slot that serves position 4j + 2.
#[derive(Clone, Debug, PartialEq)] pub struct PayHalf { pub hp: u64, pub ct: Vec<u8>, pub out: Adr, pub mem: Mem }
impl PayHalf { pub fn filler<K: Dk>(r: &Dg, j: usize) -> PayHalf { let j = &[j as u8][..];
        PayHalf { hp: u64::from_le_bytes(fa(r, "fill.hp", &[j])), ct: K::fill(&f(r, "fill.ct", &[j])), out: fa(r, "fill.out", &[j]), mem: fa(r, "fill.mem", &[j]) } }
    pub fn ct_digest(&self) -> Dg { b2("HN slot ct", &self.ct) }
    pub fn digest_with(&self, ct: &Dg) -> Dg { b2("HN slot pay", &[&self.hp.to_le_bytes()[..], &by(ct), &self.out, &self.mem].concat()) }
    pub fn digest(&self) -> Dg { self.digest_with(&self.ct_digest()) } }
/// A payment to an address from the seed mu; out is left zero.
pub fn send<K: Dk>(a: &Address, mu: &Mu, val: u64, psi: &Dg, text: &[u8]) -> Res<(Note, PayHalf)> { let ad = label_out(psi);
    must!("pay.seed", K::canon(mu)); let ct = K::enc(&a.dv, &a.sg, &a.ek, mu, &ad); if ct.len() != K::CT || text.len() > 510 { return Err("pay.enc"); }
    let kn = note_key(mu, &ad, &a.dv, &a.pk); let n = Note::output(&kn, &a.pk, val, psi); let cm = n.cm();
    Ok((n, PayHalf { hp: header(&kn, &cm, val), ct, out: [0; 48], mem: seal(&kn, &ad, &cm, text) })) }
/// A payment whose secrets come from the outgoing key; fs = Z keeps a record.
pub fn pay<K: Dk>(ovk: &Dg, a: &Address, val: u64, psi: &Dg, text: &[u8], fs: &Dg) -> Res<(Note, PayHalf)> { let (ad, adr) = (label_out(psi), a.adr());
    let (n, mut h) = send::<K>(a, &pay_seed::<K>(ovk, &ad, &adr, fs), val, psi, text)?; h.out = xor(&adr, &out_mask(ovk, &ad, &n.cm(), fs)); Ok((n, h)) }
pub fn own_key(c: &Chg, ad: &Dg) -> Dg { f(&c.chg, "note", &[&by(ad)]) }
/// An own output: the note, its key and its header.
pub fn own(c: &Chg, val: u64, psi: &Dg) -> (Note, Dg, u64) { let kn = own_key(c, &label_out(psi)); let n = Note::output(&kn, &c.pk0(), val, psi); let h = header(&kn, &n.cm(), val); (n, kn, h) }
/// The secrets of a fee slot of value w, whose label comes from the descriptor a_{4c-4}.
#[derive(Clone, Debug, Default, PartialEq)] pub struct FeeSlot { pub w: u64, pub rcm: Dg, pub kf: Dg, pub pk: Dg, pub ho: u64 }
impl FeeSlot {
    pub fn new(c: &Chg, a_label: &Dg, w: u64) -> FeeSlot { let (ad, pk) = (label_fee(a_label), c.pk0()); let kn = own_key(c, &ad);
        let (rcm, s) = v::ex("rcmF", &f(&kn, "rcmF", &[&by(&pk), &w.to_le_bytes()])); FeeSlot { w, rcm, kf: s[..4].try_into().unwrap(), pk, ho: header(&kn, &ad, w) } }
    /// the value that a header shows to this account
    pub fn read(c: &Chg, a_label: &Dg, ho: u64) -> u64 { let ad = label_fee(a_label); header(&own_key(c, &ad), &ad, ho) }
    pub fn fo(&self, cap: u64, dl: u64) -> Dg { v::fo(&self.rcm, &self.pk, &self.kf, cap, dl) }
    pub fn change(&self, a_f: &Dg, fee: u64, x: u64) -> Note { let s = v::xof(&self.kf, &[&a_f[..], &[fee, x]].concat(), 4, 0, 12);
        Note { kind: v::CHANGE, v: self.w.wrapping_sub(fee), psi: *a_f, rcm: self.rcm, s: s.try_into().unwrap(), pk: self.pk } }
}
