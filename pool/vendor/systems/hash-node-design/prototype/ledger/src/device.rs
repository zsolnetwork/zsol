//! The device (Section A.9.6): it keeps a seed, recomputes every descriptor that it signs for, and shows where the money goes.
use crate::{body::*, chain::Rules, keys::*, notes::*, *};
use circuits::{ml::Class, wallet::sig::{rnd, Scheme, Sig}};
use delivery::{hash::*, Dk, Mu};
use facts::values::{self as v, Mask};

#[derive(Clone, Debug)] pub enum Ref { Single { ver: u8, idx: u64 }, Shared(Za) }
#[derive(Clone, Debug)] pub enum Half<T> { Whole(T), Digest(Dg) }
/// What the host supplies to open a position.
#[derive(Clone, Debug)] pub enum Opening {
    Spend { lambda: Dg, theta0: [u64; 3], s_a: Mask, v: u64 }, Dummy { id: Dg, theta: Dg },
    Pay { address: Vec<u8>, v: u64, text: Vec<u8>, fs: Dg, label: usize }, Own { v: u64, theta: Dg }, Fee { w: u64, cap: u64, theta: Dg } }
/// A payment in common, as its maker opens it.
#[derive(Clone, Debug)] pub struct Common { pub pos: usize, pub address: Vec<u8>, pub mu: Mu, pub theta: Dg, pub au: Dg, pub v: u64, pub text: Vec<u8> }
#[derive(Clone, Debug)] pub struct Request { pub refs: Vec<Ref>, pub branch: u32, pub x: X, /** script, amount and the host's index of the key, for each transparent input */ pub spent: Vec<(Dg, u64, u32)>,
    pub vbal: i64, pub l: Vec<Dg>, pub slots: Vec<(Half<u64>, Half<PayHalf>)>, /** the mask: position, reference, opening */ pub mask: Vec<(usize, usize, Opening)>,
    pub com: Vec<Common>, pub flo: u64, pub dl: u64 }
#[derive(Clone, Debug, PartialEq)] pub struct Line { /** fingerprint or script */ pub to: [u8; 32], pub v: u64, pub text: Vec<u8>, pub record: bool }
#[derive(Clone, Debug, Default, PartialEq)] pub struct Account { pub ver: u8, /** the index, for a single account */ pub single: Option<u64>, pub id: Dg, pub t: u8, pub n: u8, pub seat: usize, pub inn: i128, /** the transparent part of inn */ pub transparent: i128, pub kept: i128, pub notes: usize }
#[derive(Clone, Debug, Default, PartialEq)] pub struct Screen { pub accounts: Vec<Account>, pub named: Vec<Line>, pub phi: i128, pub cap: u64, pub rest: i128, pub dust: i128,
    pub dl: Option<u64>, pub common: Vec<Line>, /** vbal and the transparent outputs, marked not only for you */ pub shown: Option<(i64, Vec<(Dg, u64)>)>, /** the fixed fee of a joint payment */ pub joint_phi: Option<i128>, pub flo: u64, pub branch: u32, pub m: Dg, pub msg: Dg }
pub struct Approval { pub screen: Screen, /** by reference: seat and signature */ pub sigs: Vec<(usize, Sig)>, /** ML-DSA keys and signatures */ pub ml: Vec<(Vec<u8>, Vec<u8>)>, pub transparent: Vec<Dg> }

/// Digest of the running program.
pub fn firmware() -> Dg { sigrows::build() }
fn own_bits() -> Dg { let mut b = [0; 32]; assert!(prover::os::random(&mut b)); dg(&b) }

pub struct Device { seed: Dg, pub scheme: Scheme }
impl Device {
    pub fn new(seed: Dg, scheme: Scheme) -> Device { Device { seed, scheme } }
    /// What names a spend key under the seed: the path and the text of the version.
    fn name(ver: u8, path: &[u8]) -> Vec<u8> { [path, &by(&text(ver))].concat() }
    /// The member's keys (kd, uw) on a path.
    pub fn member(&self, ver: u8, path: &[u8]) -> (Dg, Dg) { let s = Device::name(ver, path); (if ver == 2 { Class::F.keys(&self.seed, &words(&s)).kd } else { self.scheme.kd(&self.seed, &s) }, upgrade_word(&self.seed, path)) }
    pub fn view(&self, path: &[u8], roster: &[u8]) -> Dg { view_bytes(&self.seed, path, roster) }
    pub fn single(&self, ver: u8, idx: u64) -> Za { let idx = [idx, 0, 0, 0]; let p = path(ver, false, &idx, 1, 1); let (kd, uw) = self.member(ver, &p);
        Za { ver, shared: false, idx, t: 1, members: vec![Member { kd, uw, vb: self.view(&p, &[]) }] } }
    pub fn hedge(&self, za: &Za) -> Dg { hedge_key(&self.seed, &za.id()) }
    pub fn transparent_key(&self, idx: u64, n: u32) -> Dg { f(&self.seed, "transparent", &[&idx.to_le_bytes(), &n.to_le_bytes()]) }
    /// Transparent keys sign outside APPROVE only for transactions without cells.
    pub fn sign_transparent(&self, branch: u32, x: &X, spent: &[(Dg, u64, u32)], idx: u64) -> Vec<Dg> { let m = sighash_of(&effecting(branch, x, 0, &[], &[]), &spent.iter().map(|s| (s.0, s.1)).collect::<Vec<_>>());
        spent.iter().map(|s| ideal::sign(&self.transparent_key(idx, s.2), &m)).collect() }
    /// A host with no device signs for its throwaway account, single account 0 of a seed that it drew.
    pub fn sign_throwaway(&self, msg: &Dg) -> Option<Sig> { let z = self.single(1, 0); self.scheme.sign(&self.seed, &Device::name(1, &z.path()), msg, &firmware(), &rnd(&z.keys().fvk.ak, &own_bits(), 0)) }
    fn resolve(&self, r: &Ref) -> Res<(Za, usize)> { match r { Ref::Single { ver, idx } => { must!("A1.single", *idx < 64 && (1..=2).contains(ver)); Ok((self.single(*ver, *idx), 0)) }
        Ref::Shared(z) => { must!("A1.shared", z.shared); z.check()?; let (kd, uw) = self.member(z.ver, &z.path());
            let vb = self.view(&z.path(), &roster(z.t, &z.members.iter().map(|m| (m.kd, m.uw)).collect::<Vec<_>>()));
            let seat = z.members.iter().position(|m| *m == Member { kd, uw, vb }); must!("A1.member", seat.is_some()); Ok((z.clone(), seat.unwrap_or(0))) } } }

    /// Rules A1 to A6: the screen, or the rule that refuses.
    pub fn show<K: Dk>(&self, rules: &Rules, q: &Request) -> Res<Screen> {
        let refs = q.refs.iter().map(|r| self.resolve(r)).collect::<Res<Vec<_>>>()?; let c = q.l.len() / 4;
        must!("A1.refs", !refs.is_empty() && refs.len() <= 4 && (refs.len() == 1 || refs.iter().all(|r| !r.0.shared)) && (0..refs.len()).all(|i| refs[..i].iter().all(|o| o.0 != refs[i].0)));
        must!("A1.table", q.branch == rules.branch && refs.iter().all(|r| rules.vers.contains(&r.0.ver)));
        if !(1..=60).contains(&c) || q.l.len() != 4 * c || q.slots.len() != c || q.spent.len() != q.x.ins.len() || !q.x.fits() || q.mask.is_empty() { return Err("A1.frame"); }
        let (u, inside) = (4 * c - 1, |p: usize| q.mask.iter().any(|x| x.0 == p));
        if q.mask.iter().any(|x| x.0 > u || x.1 >= refs.len()) || q.com.iter().any(|x| x.pos > u) { return Err("A1.frame"); }
        must!("A1.repeat", (0..q.mask.len()).all(|i| q.mask[..i].iter().all(|o| o.0 != q.mask[i].0)) && (0..q.com.len()).all(|i| q.com[..i].iter().all(|o| o.pos != q.com[i].pos)));
        must!("A1.range", q.dl < 1 << 32 && q.flo <= MAX && (q.flo != 0 || q.com.is_empty()));
        let sum = |i: &mut dyn Iterator<Item = u64>| i.fold(0i128, |s, x| s + x as i128);
        let (tin, tout) = (sum(&mut q.spent.iter().map(|s| s.1)), sum(&mut q.x.outs.iter().map(|o| o.1))); must!("A1.range", tin <= MAX as i128 && tout <= MAX as i128);
        let digests: Vec<Dg> = q.slots.iter().map(|s| slot_digest(&match &s.0 { Half::Whole(h) => own_half(*h), Half::Digest(d) => *d }, &match &s.1 { Half::Whole(h) => h.digest(), Half::Digest(d) => *d })).collect();
        let m = sighash_of(&effecting(q.branch, &q.x, q.vbal, &q.l, &digests), &q.spent.iter().map(|s| (s.0, s.1)).collect::<Vec<_>>());
        let pay_half = |p: usize| match &q.slots[p / 4].1 { Half::Whole(h) => Ok(h), _ => Err("A1.half") }; let ho = |p: usize| match &q.slots[p / 4].0 { Half::Whole(h) => Ok(*h), _ => Err("A1.half") };
        let keys: Vec<Fvk> = refs.iter().map(|r| r.0.keys().fvk).collect();
        let mut s = Screen { accounts: refs.iter().map(|r| Account { ver: r.0.ver, single: (!r.0.shared).then_some(r.0.idx[0]), id: r.0.id(), t: r.0.t, n: r.0.members.len() as u8, seat: r.1, ..Default::default() }).collect(), flo: q.flo, branch: q.branch, m, ..Default::default() };
        must!("A2.occurs", (0..refs.len()).all(|i| q.mask.iter().any(|x| x.1 == i)));
        let mut val = 0i128;
        for (p, r, o) in &q.mask { let (p, k, a) = (*p, &keys[*r], &mut s.accounts[*r]); must!("A2.fee.place", (p == u) == matches!(o, Opening::Fee { .. }));
            let mut keep = |x: u64, dust: &mut i128| if x > rules.b_min || !on("A2.dust") { a.kept += x as i128; a.notes += 1; } else { *dust += x as i128; };
            let d = match o {
                Opening::Spend { lambda, theta0, s_a, v } => { must!("A1.value", *v <= MAX); a.inn += *v as i128; val += *v as i128; s.dl = Some(q.dl); v::descriptor(v::SPEND, *v, &k.ak, &v::spend_id(lambda, q.dl, theta0), s_a) }
                Opening::Dummy { id, theta } => descriptor(theta, v::OUT, 0, &k.ak, id).0,
                Opening::Pay { address, v, text, fs, label } => { must!("A1.value", *v <= MAX); must!("A2.pay.place", p % 4 == 2); must!("A2.pay.label", label % 4 < 2 && inside(*label));
                    let to = Address::parse::<K>(address, &rules.vers)?; let theta = pay_theta(&k.ovk(), q.l.get(*label).ok_or("A1.frame")?, p, fs);
                    let (n, h) = pay::<K>(&k.ovk(), &to, *v, &pad_of(&theta, &k.ak), text, fs)?; let got = pay_half(p)?;
                    must!("A2.pay.ct", h.ct == got.ct); must!("A2.pay.hp", h.hp == got.hp); must!("A2.pay.out", h.out == got.out); must!("A2.pay.mem", h.mem == got.mem);
                    s.named.push(Line { to: to.fingerprint(), v: *v, text: text.clone(), record: *fs == Z }); val -= *v as i128; descriptor(&theta, v::OUT, *v, &k.ak, &n.cm()).0 }
                Opening::Own { v, theta } => { must!("A1.value", *v <= MAX); must!("A2.own.place", p % 4 >= 2); let (n, _, h) = own(&k.chg(), *v, &pad_of(theta, &k.ak));
                    must!("A2.own.header", h == if p % 4 == 2 { pay_half(p)?.hp } else { ho(p)? }); if *v > 0 { keep(*v, &mut s.dust); } val -= *v as i128; descriptor(theta, v::OUT, *v, &k.ak, &n.cm()).0 }
                Opening::Fee { w, cap, theta } => { must!("A1.value", *w <= MAX); must!("A2.fee.label", inside(u - 3)); must!("A2.fee.cap", cap <= w);
                    let fs = FeeSlot::new(&k.chg(), &q.l[u - 3], *w); must!("A2.fee.header", fs.ho == ho(p)?); keep(w.wrapping_sub(*cap), &mut s.dust); (s.cap, s.dl) = (*cap, Some(q.dl)); val -= *w as i128;
                    descriptor(theta, v::FEE, *w, &k.ak, &fs.fo(*cap, q.dl)).0 } };
            must!("A2.descriptor", d == q.l[p]); }
        let line = |o: &(Dg, u64)| Line { to: by(&o.0), v: o.1, text: vec![], record: true };
        if let Some((_, r, _)) = q.mask.iter().find(|x| x.0 == u) { must!("A3.lock", q.x.lock == 0 && q.x.expiry == 0); s.named.extend(q.x.outs.iter().map(line));
            must!("A3.single", q.spent.is_empty() || !refs[*r].0.shared);
            must!("A3.own", q.spent.iter().all(|i| i.0 == ideal::script(&self.transparent_key(refs[*r].0.idx[0], i.2))));
            s.accounts[*r].inn += tin; s.accounts[*r].transparent = tin; s.phi = q.vbal as i128 + tin - tout; must!("A3.phi", s.phi >= 0); }
        must!("A4", refs.len() == 1 || s.accounts.iter().all(|a| a.kept <= a.inn));
        if q.flo != 0 { must!("A5.inputs", q.spent.is_empty()); s.joint_phi = Some(q.vbal as i128 - tout); must!("A5.disjoint", q.com.iter().all(|x| !inside(x.pos)));
            must!("A5.floor", val + inside(u) as i128 * (q.flo as i128 - 1) >= 0);
            for x in &q.com { must!("A5.place", x.pos % 4 == 2); must!("A1.value", x.v <= MAX); let to = Address::parse::<K>(&x.address, &rules.vers)?;
                let (n, h) = send::<K>(&to, &x.mu, x.v, &pad_of(&x.theta, &x.au), &x.text)?; let got = pay_half(x.pos)?;
                must!("A5.half", h.ct == got.ct && h.hp == got.hp && h.mem == got.mem); must!("A5.descriptor", descriptor(&x.theta, v::OUT, x.v, &x.au, &n.cm()).0 == q.l[x.pos]);
                s.common.push(Line { to: to.fingerprint(), v: x.v, text: x.text.clone(), record: false }); } }
        s.rest = s.accounts.iter().map(|a| a.inn - a.kept).sum::<i128>() - s.named.iter().map(|l| l.v as i128).sum::<i128>() - s.phi - s.cap as i128;
        if !inside(u) && s.rest > 0 || q.flo != 0 { s.shown = Some((q.vbal, q.x.outs.clone())); }
        s.msg = v::msg(&m, &v::mask(c, q.mask.iter().map(|x| x.0)), &v::mask(c, q.com.iter().map(|x| x.pos)), q.flo); Ok(s) }

    /// APPROVE. user is shown the screen. The randomness hashes the firmware's digest, the message, ak and bits that the device draws (Section A.6).
    pub fn approve<K: Dk>(&self, rules: &Rules, q: &Request, user: impl FnOnce(&Screen) -> bool) -> Res<Approval> {
        let screen = self.show::<K>(rules, q)?; if !user(&screen) { return Err("user"); } let bits = own_bits(); let (mut sigs, mut ml) = (vec![], vec![]);
        for r in &q.refs { let (z, seat) = self.resolve(r)?; let (name, ak) = (Device::name(z.ver, &z.path()), z.keys().fvk.ak);
            if z.ver == 2 { let [a, b] = [0, 1].map(|_| { let k = Class::F.keys(&std::hint::black_box(self.seed), &words(&name)); (k.sign(&firmware(), &ak, &screen.msg, &Z, &bits), k.pk) }); if a != b { return Err("A7.runs"); }
                ml.push((a.1, a.0.ok_or("A7.runs")?)); sigs.push((seat, Sig::default())); continue; }
            sigs.push((seat, self.scheme.sign(&self.seed, &name, &screen.msg, &firmware(), &rnd(&ak, &bits, 0)).ok_or("A7.runs")?)); }
        let u = q.l.len() - 1; let transparent = match q.mask.iter().find(|x| x.0 == u).map(|x| &q.refs[x.1]) {
            Some(Ref::Single { idx, .. }) => q.spent.iter().map(|s| ideal::sign(&self.transparent_key(*idx, s.2), &screen.m)).collect(), _ => vec![] };
        Ok(Approval { screen, sigs, ml, transparent }) }
}
/// ENROL for members whose devices are at hand: the index from their nonces, their keys, then their view bytes.
pub fn enrol(ver: u8, t: u8, text: &[u8], d: &[&Device], fresh: &Dg) -> Za { let n = d.len() as u8;
    let idx = enrol_index(ver, t, text, &d.iter().map(|x| f(&x.seed, "en", &[&by(&own_bits()), &by(fresh), &[NET, ver, t, n], text])).collect::<Vec<_>>()); let p = path(ver, true, &idx, t, n);
    let mut k: Vec<((Dg, Dg), &Device)> = d.iter().map(|x| (x.member(ver, &p), *x)).collect(); k.sort_by_key(|x| { let mut w = x.0 .0; w.reverse(); w });
    let ro = roster(t, &k.iter().map(|x| x.0).collect::<Vec<_>>()); Za { ver, shared: true, idx, t, members: k.iter().map(|x| Member { kd: x.0 .0, uw: x.0 .1, vb: x.1.view(&p, &ro) }).collect() } }
/// The test user. With no floor, a positive rest is accepted only as dust (duty U1); a screen with a floor is accepted as it is.
pub fn careful(rules: &Rules, s: &Screen) -> bool { s.flo != 0 || s.rest <= s.dust.min(rules.b_min as i128) }
