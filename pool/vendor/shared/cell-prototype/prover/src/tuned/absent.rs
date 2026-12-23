//! Stand-ins for the kernels that need GFNI, in builds without it. No value of these types exists.
use crate::{field::F, hash::Dg, prove::T3};
pub enum Kept {}
impl Kept {
    pub fn ternary(&self, _: usize, _: &mut Vec<u64>) -> bool { match *self {} }
    pub fn node(&self, _: usize, _: usize) -> Dg { match *self {} }
    pub fn columns(&self, _: &[u64]) -> Vec<Vec<u64>> { match *self {} }
}
pub enum Zero {}
impl Zero {
    pub fn trace(_: &crate::block::Kind, _: &mut [u64], _: usize, _: usize, _: usize, _: &std::ops::Range<usize>, _: &[(u64, u64)]) -> Option<Zero> { None }
    pub fn skip(&mut self, _: &[F], _: &[u64; 8], _: impl Fn(usize) -> u8) -> (Vec<F>, Vec<F>) { match *self {} }
    pub fn start(&mut self, _: &[F], _: &[F], _: &[(F, F)]) { match *self {} }
    pub fn message(&self, _: usize) -> [[F; 2]; 2] { match *self {} }
    pub fn fold(&mut self, _: usize, _: F) { match *self {} }
    pub fn finish(self, _: usize) -> (Vec<T3>, Vec<T3>) { match self {} }
}
pub enum Union {}
impl Union {
    pub fn one(_: &crate::circuit::Circuit) -> Option<std::sync::Arc<Union>> { None }
    pub fn all(_: &[Option<crate::circuit::Circuit>], _: usize) -> Option<std::sync::Arc<Union>> { None }
}
pub enum Glue {}
pub enum Vector {}
pub enum Rows {}
impl Glue {
    pub fn new(u: std::sync::Arc<Union>, _: &[F], _: &[F], _: &[F], _: &[F], _: &[F], _: &mut [F]) -> Glue { match *u {} }
    pub fn value(u: &Union, _: &[F], _: &[F], _: &[F], _: &[F], _: &[F]) -> F { match *u {} }
    pub fn hi(&self, _: &[F], _: &mut [F]) { match *self {} }
    pub fn left(&self, _: &Rows, _: &[F], _: &mut [F]) -> Vector { match *self {} }
    pub fn left_hi(&self, _: &Rows, _: &Vector, _: &[F], _: &mut [F]) { match *self {} }
}
impl Rows {
    pub fn new<'a>(u: &std::sync::Arc<Union>, _: impl Iterator<Item = &'a Glue>, _: &[F]) -> Rows { match **u {} }
    pub fn words(&self, _: usize, _: &[F]) -> Vec<Vec<F>> { match *self {} }
}
