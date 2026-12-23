//! Writes a circuit's glue constraints for the Lean checkers.
//!
//! A file is a list of little-endian 64-bit words: the column of the constant, the first and last-plus-one usable
//! block, then counted lists: parameters, product rows, linear rows, dot rows, all columns in order of allocation,
//! the fresh ones among them, and the marks. A linear combination is a count and then, for each term, its
//! column and the three words of its coefficient. Column 256 b + j is word j of block b.
use crate::circuit::*;
use crate::field::F;
use std::io::Write;

/// What a setup run allocated.
#[derive(Default)]
pub struct Trace { pub order: Vec<u32>, pub fresh: Vec<u32>, pub marks: Vec<[u32; 3]> }

thread_local!(static MARKS: std::cell::RefCell<Vec<[u32; 3]>> = const { std::cell::RefCell::new(vec![]) });
/// Notes a place in the circuit: the number of fresh columns so far, and the next blocks for a hash call and for an adder.
pub fn mark(next: [u32; 2]) {
    FRESH.with_borrow(|f| if let Some(f) = f { MARKS.with_borrow_mut(|m| m.push([f.len() as u32, next[0], next[1]])) });
}

/// Runs a setup and records its columns.
pub fn record<T>(setup: impl FnOnce() -> T) -> (T, Trace) {
    ORDER.set(Some(vec![]));
    FRESH.set(Some(vec![]));
    let r = setup();
    (r, Trace { order: ORDER.take().unwrap(), fresh: FRESH.take().unwrap(), marks: MARKS.take() })
}

/// Which rows of a circuit with parallel copies are written, and how blocks are numbered.
#[derive(Clone, Copy, PartialEq)]
pub enum View {
    /// Every row, with the circuit's own numbering.
    Whole,
    /// Every row, with the blocks of each copy made consecutive.
    ByCopy,
    /// The rows of copy 0 alone, with its blocks made consecutive.
    FirstCopy,
}

/// Blocks in one copy.
pub fn copy_len(c: &Circuit) -> usize { (c.sh.cap() - c.tb) >> c.kb }

fn renumber(c: &Circuit, view: View, col: u32) -> u64 {
    let (b, j) = (col as usize >> 8, col as usize & 255);
    if view == View::Whole || c.kb == 0 || b < c.tb { return col as u64; }
    let (copy, slot) = (b & ((1 << c.kb) - 1), (b - c.tb) >> c.kb);
    (256 * (c.tb + copy * copy_len(c) + slot) + j) as u64
}

struct Out<W: Write>(W);
impl<W: Write> Out<W> {
    fn word(&mut self, w: u64) { self.0.write_all(&w.to_le_bytes()).unwrap(); }
    fn list(&mut self, v: &[u64]) { self.word(v.len() as u64); for w in v { self.word(*w); } }
    fn lc(&mut self, c: &Circuit, view: View, row: &[(u32, F)], copy: u32) {
        self.word(row.len() as u64);
        for (col, a) in row {
            let col = if *col as usize >> 8 >= c.tb { col + 256 * copy } else { *col };
            self.word(renumber(c, view, col));
            for w in a.0 { self.word(w); }
        }
    }
    /// Rows whose forms lie in the given slots, one form from each.
    fn rows(&mut self, c: &Circuit, view: View, groups: &[Vec<usize>]) {
        let copies = if view == View::FirstCopy { 1 } else { 1u32 << c.kb };
        let top = |s: usize| if view == View::FirstCopy { 0 } else { c.top[s].ptr.len() };
        self.word(groups.iter().map(|g| c.rep[g[0]].ptr.len() as u64 * copies as u64 + top(g[0]) as u64).sum());
        for g in groups {
            for copy in 0..copies { for n in 0..c.rep[g[0]].ptr.len() { for &s in g { self.lc(c, view, c.rep[s].row(n), copy); } } }
            for n in 0..top(g[0]) { for &s in g { self.lc(c, view, c.top[s].row(n), 0); } }
        }
    }
}

pub fn write(path: &str, c: &Circuit, t: &Trace, view: View, params: &[u64]) {
    let mut o = Out(std::io::BufWriter::new(std::fs::File::create(path).unwrap()));
    for w in [c.sh.one() as u64, c.sh.zb() as u64, c.sh.cap() as u64] { o.word(w); }
    o.list(params);
    let lanes = 0..c.sh.lanes;
    o.rows(c, view, &lanes.clone().map(|l| vec![4 * l, 4 * l + 1, 4 * l + 2]).collect::<Vec<_>>());
    o.rows(c, view, &lanes.map(|l| vec![4 * l + 3]).collect::<Vec<_>>());
    o.rows(c, view, &[(0..8).flat_map(|i| [S_DA + i, S_DB + i]).chain([S_DC]).collect()]);
    let first = 256 * c.tb as u64..256 * (c.tb + copy_len(c)) as u64;
    for v in [&t.order, &t.fresh] {
        let v = v.iter().map(|&x| renumber(c, view, x)).filter(|x| view != View::FirstCopy || first.contains(x));
        o.list(&v.collect::<Vec<_>>());
    }
    let block = |b: u32| renumber(c, view, 256 * b) >> 8;
    o.list(&t.marks.iter().flat_map(|m| [m[0] as u64, block(m[1]), block(m[2])]).collect::<Vec<_>>());
}

/// The three matrices of one narrow block: for each, its 2^14 rows as counted lists of columns.
pub fn write_block(path: &str) {
    let mut o = Out(std::io::BufWriter::new(std::fs::File::create(path).unwrap()));
    let m = crate::block::mats();
    for k in 0..3 { for r in 0..1 << 14 {
        let row = &m.col[k][m.ptr[k][r] as usize..m.ptr[k][r + 1] as usize];
        o.list(&row.iter().map(|&c| c as u64).collect::<Vec<_>>());
    } }
}
