//! Bounds on work that strangers can ask for.
use std::{sync::{Condvar, Mutex}, time::Instant};
/// At most `run` jobs at once and `wait` in the queue; more are turned away.
pub struct Gate { run: usize, wait: usize, s: Mutex<(usize, usize)>, c: Condvar }
pub struct Pass<'a>(&'a Gate);
impl Gate {
    pub fn new(run: usize, wait: usize) -> Gate { Gate { run, wait, s: Default::default(), c: Condvar::new() } }
    pub fn enter(&self) -> Option<Pass<'_>> { let mut s = self.s.lock().unwrap(); if s.0 >= self.run { if s.1 >= self.wait { return None; } s.1 += 1; while s.0 >= self.run { s = self.c.wait(s).unwrap(); } s.1 -= 1; } s.0 += 1; Some(Pass(self)) }
}
impl Drop for Pass<'_> { fn drop(&mut self) { self.0.s.lock().unwrap().0 -= 1; self.0.c.notify_one(); } }
/// A bucket of n tokens that refills in a minute.
pub struct Bucket { n: f64, s: Mutex<(f64, Instant)> }
impl Bucket { pub fn new(n: u32) -> Bucket { Bucket { n: n as f64, s: Mutex::new((n as f64, Instant::now())) } }
    pub fn take(&self) -> bool { let mut s = self.s.lock().unwrap(); let t = s.0 + s.1.elapsed().as_secs_f64() * self.n / 60.0; *s = (t.min(self.n), Instant::now()); if s.0 < 1.0 { return false; } s.0 -= 1.0; true } }
#[cfg(test)] mod tests { use super::*; use std::{sync::{atomic::{AtomicUsize, Ordering::SeqCst}, Arc}, time::Duration};
    #[test] fn work_is_bounded() { let g = Arc::new(Gate::new(2, 3)); let (now, most, no) = (Arc::new(AtomicUsize::new(0)), Arc::new(AtomicUsize::new(0)), Arc::new(AtomicUsize::new(0)));
        let t: Vec<_> = (0..12).map(|_| { let (g, now, most, no) = (g.clone(), now.clone(), most.clone(), no.clone()); std::thread::spawn(move || match g.enter() { None => { no.fetch_add(1, SeqCst); } Some(_p) => { let n = now.fetch_add(1, SeqCst) + 1; most.fetch_max(n, SeqCst); std::thread::sleep(Duration::from_millis(300)); now.fetch_sub(1, SeqCst); } }) }).collect(); for x in t { x.join().unwrap(); }
        assert_eq!(most.load(SeqCst), 2); assert_eq!(no.load(SeqCst), 7); let b = Bucket::new(5); assert_eq!((0..50).filter(|_| b.take()).count(), 5); } }
