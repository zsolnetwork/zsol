//! Signature slot: "ap" (t = 24), "ap23", "line", "pre" (test only: preimage, not a signature).
#![allow(unexpected_cfgs)]
pub mod one_call; pub mod xof; pub mod line; pub mod line_gadget; use base::*; use prover::circuit::*;
pub struct Rows(u8, usize); pub struct Key { pub ak: Dg, sk: Dg, l: Option<line::Key>, row: u8 } #[derive(Clone, Default)] pub struct Sg(pub Vec<u64>);
/// Build digest of rule SR5: the digest of the running program's file, without the libraries that it loads.
pub fn build() -> Dg { static B: std::sync::OnceLock<Dg> = std::sync::OnceLock::new(); *B.get_or_init(|| h2("build", &prover::os::program())) }
impl Rows { pub fn new(n: &str) -> Rows { Rows(match n { "ap" | "ap23" => 0, "line" => 1, "pre" => 2, _ => panic!("rows") }, 24 - (n == "ap23") as usize) }
  pub fn gen(&self, seed: &Dg) -> Key { match self.0 { 0 => Key { ak: one_call::akey(&h2("ap.ask", &bytes(seed))), sk: *seed, l: None, row: 0 }, 1 => { let k = line::gen(line::Set::Four, &bytes(seed)); Key { ak: line::Set::Four.akof(&k.kap), sk: *seed, l: Some(k), row: 1 } } _ => Key { ak: hk("pre", seed), sk: *seed, l: None, row: 2 } } }
  pub fn name(&self) -> &str { if self.1 == 23 { "ap23" } else { ["ap24", "line", "pre"][self.0 as usize] } }
  pub fn sign(&self, k: &Key, m: &Dg, coin: &Dg) -> Sg { if k.row != self.0 { return Sg(vec![]); } Sg(match self.0 { 0 => self.twice(k, m, coin, Default::default()), 1 => line::sign_r(line::Set::Four, k.l.as_ref().unwrap(), m, coin, &|_, _, _| ()), _ => k.sk.to_vec() }) }
  /// two passes from sk, each with its own ak; nothing leaves unless they agree (f = test faults)
  fn twice(&self, k: &Key, m: &Dg, rnd: &Dg, f: [one_call::Ch; 2]) -> Vec<u64> { let [x, y] = f.map(|f| { let sk = std::hint::black_box(k.sk); let (a, c) = (h2("ap.ask", &bytes(&sk)), h2("ap.cn", &bytes(&sk))); one_call::prove(self.1, &a, &one_call::akey(&a), m, &c, one_call::Ch { strict: true, rnd: *rnd, beta: build(), ..f }).0 }); if x == y { x } else { vec![] } }
  pub fn verify_in(&self, c: &mut Cx, s: &Sg, ak: &[Kv], m: &Dv) { let s = &s.0; match self.0 { 0 => one_call::verify_in(c, self.1, ak, m, s), 1 => line_gadget::verify_in(c, line::Set::Four, line_gadget::Fr::Fold, ak, m, s),
     _ => { let mut s = s.clone(); s.resize(4, 0); let d = hk_in(c, "pre", &[A::N(&s)]).1; chk(c, "row.pre", |c| for j in 0..4 { c.eqk(&d[j], &ak[j]); }); } } } }
