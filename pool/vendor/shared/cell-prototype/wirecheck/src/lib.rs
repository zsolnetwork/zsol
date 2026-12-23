//! Static checker and evaluator. Uses nothing from the crate under test: input is expanded rows and an (untrusted) column order.
use std::collections::*;
pub type E = [u64; 3]; pub type Lc = Vec<(u32, E)>;
#[cfg(target_arch = "wasm32")] pub fn km(a: u64, b: u64) -> u64 { let (mut a, mut o) = (a, 0); for i in 0..64 { o ^= a & (b >> i & 1).wrapping_neg(); a = a << 1 ^ (a >> 63).wrapping_neg() & 27; } o }
#[cfg(not(target_arch = "wasm32"))] pub fn km(a: u64, b: u64) -> u64 { use std::arch::x86_64::*; let cl = |a: u64, b: u64| -> u128 { unsafe { std::mem::transmute(_mm_clmulepi64_si128(_mm_cvtsi64_si128(a as i64), _mm_cvtsi64_si128(b as i64), 0)) } };
    let p = cl(a, b); let q = cl((p >> 64) as u64, 0x1b); p as u64 ^ q as u64 ^ cl((q >> 64) as u64, 0x1b) as u64 }
pub fn ki(a: u64) -> u64 { if a == 1 { return 1; } let (mut r, mut s) = (1, a); for _ in 1..64 { s = km(s, s); r = km(r, s); } r }
pub fn ad(a: E, b: E) -> E { [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2]] }
pub fn fm(a: E, b: E) -> E { let mut p = [0; 5]; for i in 0..3 { for j in 0..3 { p[i + j] ^= km(a[i], b[j]); } } for k in [4, 3] { p[k - 2] ^= p[k]; p[k - 3] ^= p[k]; } [p[0], p[1], p[2]] }
pub fn fi(a: E) -> E { let (mut r, mut s) = ([1, 0, 0], a); for _ in 1..192 { s = fm(s, s); r = fm(r, s); } r }
pub fn b3(t: u64, lf: u64, w: &[u64]) -> [u64; 8] { let u = |i: usize| (w[i / 2] >> (32 * (i % 2))) as u32; let mut m: Vec<u32> = (8..24).map(u).collect();
    let mut s: Vec<u32> = (0..8).map(u).chain([0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, t as u32, (t >> 32) as u32, lf as u32 & 255, (lf >> 32) as u32 & 255]).collect();
    for _ in 0..7 { for i in 0..8 { let (a, d) = (i % 4, i / 4); let (b, c, e) = (4 + (a + d) % 4, 8 + (a + 2 * d) % 4, 12 + (a + 3 * d) % 4);
            for (x, r1, r2) in [(m[2 * i], 16, 12), (m[2 * i + 1], 8, 7)] { s[a] = s[a].wrapping_add(s[b]).wrapping_add(x); s[e] = (s[e] ^ s[a]).rotate_right(r1); s[c] = s[c].wrapping_add(s[e]); s[b] = (s[b] ^ s[c]).rotate_right(r2); } }
        m = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8].iter().map(|&i| m[i]).collect(); }
    let o = |i: usize| (if i < 8 { s[i] ^ s[i + 8] } else { s[i] ^ u(i - 8) }) as u64; std::array::from_fn(|i| o(2 * i) | o(2 * i + 1) << 32) }
// block layout
pub static WIDE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
const T: u32 = 166; const LF: u32 = 167; const M: u32 = 168; const K: u32 = 176; const CUR: u32 = 180; const OUT: u32 = 184; const X: u32 = 188; const C: u32 = 190; const CO: u32 = 191; const AND: u32 = 192;

fn inw(b: u32, i: u32) -> u32 { b + if i < 4 { K + i } else { M + i - 4 } }
/// sum of p.0 * p.1 = c
#[derive(Clone)] pub struct Row { pub p: Vec<(Lc, Lc)>, pub c: Lc }
#[derive(Clone, Debug, PartialEq)] pub enum Def { No, One, Free, Comp(u32, u8), Div(u32, u8), Bit(u32, u8), Hash, Alu(u32) }
#[derive(Clone, Debug)] pub enum Chk { Comp(u32, u8), Bits(u32, u8, usize), NonZero(u32), Bool(u32), BoolW(u32), Sel(u32) }
pub struct Prog { pub rows: Vec<Row>, pub ord: Vec<u32>, pub def: Vec<Def>, pub chk: Vec<Chk>, pub err: Vec<String>, pub tabs: BTreeMap<String, usize>, pub boo: Vec<bool>, pub one: u32 }
fn ev(l: &Lc, w: &[u64]) -> E { let mut s = [0; 3]; for (c, e) in l { let v = w[*c as usize]; for q in 0..3 { s[q] ^= match e[q] { 0 => 0, 1 => v, k => km(k, v) }; } } s }
pub fn res(r: &Row, w: &[u64]) -> E { r.p.iter().fold(ev(&r.c, w), |s, p| if p.0.is_empty() { s } else { ad(s, fm(ev(&p.0, w), ev(&p.1, w))) }) }
fn norm(l: &Lc) -> Lc { let mut m: BTreeMap<u32, E> = BTreeMap::new(); for (c, e) in l { let x = m.entry(*c).or_default(); *x = ad(*x, *e); } m.into_iter().filter(|e| e.1 != [0; 3]).collect() }
pub fn comp(l: &Lc, q: usize) -> Vec<(u32, u64)> { l.iter().filter(|e| e.1[q] != 0).map(|e| (e.0, e.1[q])).collect() }
pub fn analyse(rows: Vec<Row>, ord: &[u32], one: u32, zb: u32, cap: u32, words: u32) -> Prog { let n = 256 * cap as usize; let mut err = vec![]; let mut ix = vec![u32::MAX; n]; ix[one as usize] = 0;
    for (i, &c) in ord.iter().enumerate() { if c >> 8 < zb || c >> 8 >= cap || c & 255 < T || c & 255 >= words { panic!("column range {c}"); } if ix[c as usize] != u32::MAX { err.push(format!("alias {c}")); } ix[c as usize] = i as u32 + 1; }
    let mx = |l: &Lc| l.iter().map(|e| { let i = ix[e.0 as usize]; assert!(i != u32::MAX, "row names an unlisted column"); i }).max().unwrap_or(0);
    let mut def = vec![Def::No; n]; def[one as usize] = Def::One; let mut boo = vec![false; n]; let mut used = vec![0u8; rows.len()]; let mut chk = vec![]; let col = |i: u32| ord[i as usize - 1];
    let isc = |l: &Lc| l.len() == 1 && l[0].0 == one; let mut nz: HashSet<Lc> = HashSet::new(); let mut booform: HashSet<Lc> = HashSet::new();
    for r in &rows { for l in r.p.iter().flat_map(|p| [&p.0, &p.1]).chain([&r.c]) { assert!(l.windows(2).all(|w| w[0].0 != w[1].0) && norm(l).len() == l.len()); } }
    // booleanity, adders
    for (i, r) in rows.iter().enumerate() { if r.p.len() == 1 && !r.c.is_empty() && r.p[0].0 == r.c && r.p[0].1 == r.c { used[i] = 7; booform.insert(norm(&r.c)); if r.c.len() == 1 && r.c[0].1 == [1, 0, 0] { boo[r.c[0].0 as usize] = true; } } }
    for (i, r) in rows.iter().enumerate() { if used[i] == 0 && r.p.len() == 1 && r.p[0].0.len() == 1 && r.p[0].0[0].1 == [1, 0, 0] { let x = vec![(r.p[0].0[0].0, 1)]; if comp(&r.p[0].1, 0) == x && comp(&r.c, 0) == x { used[i] = 1; boo[x[0].0 as usize] = true; booform.insert(r.p[0].0.clone()); } }
        // (a + b y + c y^2)^2 = a + c y + (b + c) y^2
        if used[i] == 0 && r.p.len() == 1 && r.p[0].0 == r.p[0].1 && r.p[0].0.len() == 3 { let u = [0, 1, 2].map(|q| comp(&r.p[0].0, q)); if u.iter().all(|x| x.len() == 1 && x[0].1 == 1) && norm(&r.c) == norm(&vec![(u[0][0].0, [1, 0, 0]), (u[1][0].0, [0, 0, 1]), (u[2][0].0, [0, 1, 1])]) { used[i] = 15; for x in u { boo[x[0].0 as usize] = true; } } } }
    for (i, r) in rows.iter().enumerate() { if used[i] == 7 { let t = col(mx(&r.c)); if t & 255 == CO { let b = t - CO; let h = ki(2); let cin = norm(&r.c.iter().filter(|e| e.0 != t).map(|e| (e.0, e.1.map(|x| km(x, h)))).collect());
            let ok = r.c.contains(&(t, [1, 0, 0])) && (cin.is_empty() || cin == vec![(one, [1, 0, 0])] || booform.contains(&cin) || booform.contains(&norm(&[cin.clone(), vec![(one, [1, 0, 0])]].concat()))) && mx(&cin).max(ix[(b + X) as usize]).max(ix[(b + X + 1) as usize]) < ix[(b + C) as usize].min(ix[t as usize]).min(ix[(b + AND) as usize]);
            if ok { for j in [C, CO, AND] { def[(b + j) as usize] = Def::Alu(i as u32); } } else { err.push(format!("adder {b}")); } } else if !boo[t as usize] { chk.push(Chk::Bool(i as u32)); } } }
    // blocks whose control word is wired to a constant with bit 63 set: the selected words hold the second half of the output
    let xo: HashSet<u32> = rows.iter().filter(|r| r.p.is_empty()).flat_map(|r| (0..3).filter_map(move |q| { let e: Vec<_> = r.c.iter().filter(|e| e.1[q] != 0).collect(); (e.len() == 2 && e[0].0 == one && e[0].1[q] >> 56 == 129 && e[1].0 & 255 == LF && e[1].1[q] == 1).then(|| e[1].0 & !255) })).collect();
    for &c in ord { let (b, j) = (c & !255, c & 255); let xof = WIDE.load(std::sync::atomic::Ordering::Relaxed) && (230..234).contains(&j) || (CUR..OUT).contains(&j) && xo.contains(&b);
        if (OUT..OUT + 4).contains(&j) || xof { if (T..CUR).all(|k| ix[(b + k) as usize] < ix[c as usize]) { def[c as usize] = Def::Hash; } else { err.push(format!("hash inputs {b}")); } } }
    // divisions, in order
    let mut dv: Vec<usize> = (0..rows.len()).filter(|&i| { let r = &rows[i]; used[i] == 0 && r.p.len() == 1 && r.p[0].0.len() == 3 && { let lo = mx(&r.p[0].1).max(mx(&r.c)); let mut u: Vec<E> = r.p[0].0.iter().map(|e| e.1).collect(); u.sort();
        u == [[0, 0, 1], [0, 1, 0], [1, 0, 0]] && r.p[0].0.iter().all(|e| ix[e.0 as usize] > lo && def[e.0 as usize] == Def::No) } }).collect(); dv.sort_by_key(|&i| mx(&rows[i].p[0].0));
    // components that define their newest word; products first
    let mut cs: Vec<(bool, u32, u8, u32)> = vec![];
    for (i, r) in rows.iter().enumerate() { if used[i] < 7 { let mp = r.p.iter().map(|p| mx(&p.0).max(mx(&p.1))).max().unwrap_or(0);
        for q in 0..3 { let t = r.c.iter().filter(|e| e.1[q] != 0).map(|e| ix[e.0 as usize]).max().unwrap_or(0); if t > mp && used[i] >> q & 1 == 0 { cs.push((r.p.is_empty(), i as u32, q as u8, t)); } } } } cs.sort();
    for &(lin, i, q, t) in &cs { let c = col(t) as usize; if !lin && def[c] == Def::No { def[c] = Def::Comp(i, q); used[i as usize] |= 1 << q; } }
    for i in dv { let r = &rows[i]; if r.p[0].0.iter().any(|e| def[e.0 as usize] != Def::No) { continue; } let (b, c) = (norm(&r.p[0].1), norm(&r.c));
        let implied = nz.contains(&b); if implied || isc(&c) || nz.contains(&c) || isc(&norm(&[b.clone(), c.clone()].concat())) { if !implied { chk.push(Chk::NonZero(i as u32)); } nz.insert(b); used[i] = 7;
            for e in &r.p[0].0 { def[e.0 as usize] = Def::Div(i as u32, e.1.iter().position(|&x| x == 1).unwrap() as u8); } } }
    for &(lin, i, q, t) in &cs { let c = col(t) as usize; if !lin || def[c] != Def::No { continue; } let r = &rows[i as usize].c;
        if boo[c] { let lo = r.iter().filter(|e| e.1[q as usize] != 0 && (!boo[e.0 as usize] || def[e.0 as usize] != Def::No)).map(|e| ix[e.0 as usize]).max().unwrap_or(0);
            let g: Vec<_> = r.iter().filter(|e| e.1[q as usize] != 0 && ix[e.0 as usize] > lo).collect(); let m = g.iter().fold(0, |s, e| s | e.1[q as usize]);
            if g.iter().all(|e| e.1[q as usize].is_power_of_two()) && m.count_ones() as usize == g.len() { for e in &g { def[e.0 as usize] = Def::Bit(i, q); } used[i as usize] |= 1 << q; if g.len() < 64 { chk.push(Chk::Bits(i, q, g.len())); } } }
        else { def[c] = Def::Comp(i, q); used[i as usize] |= 1 << q; } }
    for &c in ord { if def[c as usize] == Def::No { def[c as usize] = Def::Free; if [C, CO, AND].contains(&(c & 255)) { err.push(format!("adder output free {c}")); } } if boo[c as usize] && !matches!(def[c as usize], Def::Free | Def::Bit(..) | Def::Alu(_)) { chk.push(Chk::BoolW(c)); } }
    // remaining components: trivially zero (all factors in K, q > 0, or empty) or checks
    for (i, r) in rows.iter().enumerate() { let ink = r.p.iter().all(|p| p.0.is_empty() || p.1.is_empty() || p.0.iter().chain(&p.1).all(|e| e.1[1] | e.1[2] == 0)); let nop = r.p.iter().all(|p| p.0.is_empty() || p.1.is_empty());
        for q in 0..3 { if used[i] >> q & 1 == 0 && !(r.c.iter().all(|e| e.1[q] == 0) && (nop || ink && q > 0)) { chk.push(Chk::Comp(i as u32, q as u8)); } } }
    let mut p = Prog { rows, ord: ord.to_vec(), def, chk, err, tabs: BTreeMap::new(), boo, one };
    // control words: all values over the boolean words they depend on
    let mut w = vec![0u64; n]; w[one as usize] = 1;
    for &c in ord { if c & 255 == T && !matches!(p.def[c as usize], Def::Comp(..)) { p.err.push(format!("tweak free {c}")); }
        if c & 255 != LF { continue; } let b = c - LF; if xo.contains(&b) { *p.tabs.entry("xof".into()).or_default() += 1; continue; } let (mut lv, mut cone, mut st, mut bad) = (BTreeSet::new(), BTreeSet::new(), vec![c], false);
        while let Some(x) = st.pop() { if x == one { continue; } if p.boo[x as usize] { lv.insert(ix[x as usize]); continue; } if !cone.insert(ix[x as usize]) { continue; }
            match p.def[x as usize] { Def::Comp(i, q) if cone.len() < 9 => { let r = &p.rows[i as usize]; st.extend(r.c.iter().filter(|e| e.1[q as usize] != 0).chain(r.p.iter().flat_map(|u| u.0.iter().chain(&u.1))).map(|e| e.0)); } _ => { bad = true; break; } } }
        if bad || lv.len() > 3 { p.err.push(format!("ctl not resolved {b}")); continue; } let mut tab = vec![]; let mut lf0 = 0;
        for a in 0..1u64 << lv.len() { for (k, &l) in lv.iter().enumerate() { w[col(l) as usize] = a >> k & 1; } for &x in &cone { p.step(col(x), &mut w); } let v = w[c as usize];
            if a == 0 { lf0 = v & 0xff_0000_00ff; } if v & !(63 << 57) != lf0 | 1 << 56 { p.err.push(format!("ctl value {b} {v:x}")); } tab.push(v >> 57); }
        let con = lv.is_empty() || (lv.last().unwrap() - lv.first().unwrap()) as usize == lv.len() - 1; let fr: String = (0..12).map(|i| if p.def[inw(b, i) as usize] == Def::Free { 'f' } else { 'w' }).collect();
        if tab != [0] { *p.tabs.entry(format!("len {} flags {} {tab:?} consecutive bits {con} inputs {fr}", lf0 & 255, lf0 >> 32)).or_default() += 1; p.chk.push(Chk::Sel(b));
            if !(0..4).all(|k| ix[(b + CUR + k) as usize] < ix[c as usize] && matches!(p.def[(b + CUR + k) as usize], Def::Comp(i, _) if p.rows[i as usize].p.is_empty())) { p.err.push(format!("cur unwired {b}")); } } else { *p.tabs.entry(format!("len {} flags {}", lf0 & 255, lf0 >> 32)).or_default() += 1; } }
    p }
impl Prog {
    pub fn step(&self, c: u32, w: &mut [u64]) { let b = (c & !255) as usize; match self.def[c as usize] { Def::Comp(i, q) => { let r = &self.rows[i as usize]; w[c as usize] = 0; let k = r.c.iter().find(|e| e.0 == c).unwrap().1[q as usize]; w[c as usize] = km(res(r, w)[q as usize], ki(k)); }
        Def::Div(i, q) => { let r = &self.rows[i as usize]; if q == 0 { let v = fm(ev(&r.c, w), fi(ev(&r.p[0].1, w))); for e in &r.p[0].0 { w[e.0 as usize] = v[e.1.iter().position(|&x| x == 1).unwrap()]; } } }
        Def::Bit(i, q) => { let (mut s, mut k) = (0, 0); for e in &self.rows[i as usize].c { if e.0 == c { k = e.1[q as usize]; } if self.def[e.0 as usize] != Def::Bit(i, q) { s ^= km(e.1[q as usize], w[e.0 as usize]); } } w[c as usize] = (s & k != 0) as u64; }
        Def::Hash => { let o = b3(w[b + T as usize], w[b + LF as usize], &(0..12).map(|i| w[inw(b as u32, i) as usize]).collect::<Vec<_>>()); w[c as usize] = o[((c & 255) + 8 - OUT) as usize % 8]; }
        Def::Alu(i) => { let s = w[b + CO as usize]; let cin = (ev(&self.rows[i as usize].c, w)[0] ^ s) >> 1; let (x, y) = (w[b + X as usize], w[b + X as usize + 1]); let t = x as u128 + y as u128 + cin as u128;
            w[c as usize] = match c & 255 { C => t as u64 ^ x ^ y, CO => (t >> 64) as u64 | cin << 1, _ => x & y }; }
        _ => {} } }
    /// all words from the free ones; residual of every check
    pub fn run(&self, free: impl Fn(u32) -> u64) -> (Vec<u64>, Vec<u64>) { let mut w = vec![0; self.def.len()]; w[self.one as usize] = 1;
        for &c in &self.ord { if self.def[c as usize] == Def::Free { w[c as usize] = free(c); } else { self.step(c, &mut w); } }
        let r = self.chk.iter().map(|k| match *k { Chk::Comp(i, q) | Chk::Bits(i, q, _) => res(&self.rows[i as usize], &w)[q as usize], Chk::NonZero(i) | Chk::Bool(i) => res(&self.rows[i as usize], &w).iter().fold(0, |s, x| s | x), Chk::BoolW(c) => w[c as usize] >> 1, Chk::Sel(b) => !self.sel(b, &w) as u64 }).collect(); (w, r) }
    pub fn sel(&self, b: u32, w: &[u64]) -> bool { (0..12).all(|i| w[(b + LF) as usize] >> (57 + i / 2) & 1 == 0 || w[inw(b, i) as usize] == w[(b + CUR + i % 4) as usize]) }
}
