//! Mode C (Section A.8): a service that answers lists of values with paths.
use super::*; use facts::{epoch::Closed, values::{chain_step, h2, kh as hash, nf}};

/// A decoy: (lambda, k, height of birth, height of death). Lives are geometric, in steps of an epoch, with a mean of 64 epochs.
/// The arithmetic is on integers, so that all hosts of an account list the same decoys. The prototype has one ver for vs, and omits it.
pub fn virtual_note(p: &Params, vs: &Dg, i: u64) -> (Dg, Dg, u64, u64) { let w = h2("virt: one birth each 16 epochs, geometric life of mean 64 epochs", &bytes(&[&vs[..], &[i]].concat()), 13);
    let birth = 16 * p.e() * i + w[11] % (16 * p.e()); let (mut life, mut t) = (1, u64::MAX - (u64::MAX >> 6)); while w[12] < t && t >= 64 { t -= t >> 6; life += 1; }
    (hash("cm", &[&w[..7], &[3]]), w[7..11].try_into().unwrap(), birth, birth + life * p.e()) }
/// One list for each note and each listed decoy, sorted by first value.
pub fn request(p: &Params, vs: &Dg, tip: u64, notes: &[(Dg, Dg)], a: u64, b: u64) -> Vec<Vec<Dg>> { let at = tip.saturating_sub(128);
    let decoys = (0..=at / (16 * p.e())).map(|i| virtual_note(p, vs, i)).filter(|v| v.2 <= at && at < v.3).map(|v| (v.0, v.1));
    let mut l: Vec<Vec<Dg>> = notes.iter().copied().chain(decoys).map(|(l, k)| (a..b).map(|j| nf(&l, &k, j)).collect()).collect();
    l.sort_by_key(|x| x.first().map(|d| [d[3], d[2], d[1], d[0]])); l }
/// The service's paths, for lists that start at epoch a.
pub fn answer(epochs: &[Closed], a: u64, lists: &[Vec<Dg>]) -> Vec<Vec<Option<Exclusion>>> { lists.iter().map(|l| l.iter().zip(&epochs[a as usize..]).map(|(x, e)| e.s.exclusion(x)).collect()).collect() }
/// One verdict on all paths; links holds T_{a-1}, T_a, ..
pub fn verdict(p: &Params, lists: &[Vec<Dg>], paths: &[Vec<Option<Exclusion>>], links: &[Dg]) -> bool {
    lists.len() == paths.len() && lists.iter().zip(paths).all(|(l, q)| l.len() == q.len() && l.len() + 1 == links.len() && l.iter().zip(q).zip(links.windows(2)).all(|((x, e), t)| e.as_ref().and_then(|e| e.excludes(x, p.dg)).is_some_and(|s| chain_step(&t[0], &s) == t[1]))) }
