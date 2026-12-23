//! Changes to a decoded block: a field and its new value, parts removed, copied or swapped, proof bytes, or raw bytes.
use crate::hex;
use delivery::hash::{by, dg};
use ledger::{body::{sighash_of, txid_of, Tx}, chain::Block, Dg};
use serde_json::{json, Value};

/// What a change did, in the terms used to tell two tests apart: same operation, same field and same kind of value is the same test.
pub struct Seen { pub op: &'static str, pub path: String, pub class: String }
#[derive(Default)] pub struct Done { pub seen: Vec<Seen>, pub raw: Vec<(usize, Vec<u8>)>, pub replay: bool }

enum Field<'a> { U64(&'a mut u64), I64(&'a mut i64), U32(&'a mut u32), H64(&'a mut i64), Dg(&'a mut Dg), Bytes(&'a mut [u8]) }
type Res<T> = Result<T, String>;

/// "txs[0].outs[1].lamports" -> [("txs", 0), ("outs", 1), ("lamports", none)]
fn parts(path: &str) -> Res<Vec<(&str, Option<usize>)>> {
    if path.len() > 80 { return Err("That field name is too long.".into()); }
    path.split('.').map(|p| match p.split_once('[') { None => Ok((p, None)), Some((n, i)) => i.strip_suffix(']').and_then(|i| i.parse().ok()).map(|i| (n, Some(size(i)))).ok_or(format!("The field name {p} is not valid.")) }).collect()
}
fn no(path: &str) -> String { format!("This block has no field {}.", path.chars().filter(|c| c.is_ascii_alphanumeric() || "[]._".contains(*c)).collect::<String>()) }

fn field<'a>(b: &'a mut Block, path: &str) -> Res<Field<'a>> {
    let p = parts(path)?; let e = || no(path);
    Ok(match p[..] {
        [("header", None), (f, None)] => { let h = &mut b.header; match f { "height" => Field::U64(&mut h.height), "prev" => Field::Dg(&mut h.prev), "wtx" => Field::Dg(&mut h.wtx), "stamps" => Field::Dg(&mut h.stamps), "anchor" => Field::Dg(&mut h.anchor), "stream" => Field::Dg(&mut h.stream), _ => return Err(e()) } }
        [("mints", Some(i)), (f, None)] => { let m = b.mints.get_mut(i).ok_or_else(e)?; match f { "pk" => Field::Dg(&mut m.pk), "dv" => Field::Bytes(&mut m.dv), "lamports" => Field::U64(&mut m.v), _ => return Err(e()) } }
        [("stamps", Some(i)), ("h", None)] => Field::H64(&mut b.stamps.get_mut(i).ok_or_else(e)?.h),
        [("stamps", Some(i)), ("proof", None)] => Field::Bytes(&mut b.stamps.get_mut(i).ok_or_else(e)?.object),
        [("txs", Some(i)), (f, None)] => { let t = b.txs.get_mut(i).ok_or_else(e)?; match f { "branch" => Field::U32(&mut t.branch), "vbal" => Field::I64(&mut t.vbal), "fee" => Field::U64(&mut t.mt.fee), "x" => Field::U32(&mut t.mt.x), "cm_f" => Field::Dg(&mut t.mt.cm_f), "lock" => Field::U32(&mut t.x.lock), "expiry" => Field::U32(&mut t.x.expiry), _ => return Err(e()) } }
        [("txs", Some(i)), ("l", Some(j))] => Field::Dg(b.txs.get_mut(i).and_then(|t| t.l.get_mut(j)).ok_or_else(e)?),
        [("txs", Some(i)), ("pairs", Some(j)), (side, None)] => { let q = b.txs.get_mut(i).and_then(|t| t.mt.pairs.get_mut(j)).ok_or_else(e)?; Field::Dg(&mut q[match side { "a" => 0, "z" => 1, _ => return Err(e()) }]) }
        [("txs", Some(i)), ("outs", Some(j)), (f, None)] => { let o = b.txs.get_mut(i).and_then(|t| t.x.outs.get_mut(j)).ok_or_else(e)?; match f { "dest" => Field::Dg(&mut o.0), "lamports" => Field::U64(&mut o.1), _ => return Err(e()) } }
        [("txs", Some(i)), ("slots", Some(j)), (f, None)] => { let s = b.txs.get_mut(i).and_then(|t| t.slots.get_mut(j)).ok_or_else(e)?; match f { "ho" => Field::U64(&mut s.ho), "hp" => Field::U64(&mut s.pay.hp), "ct" => Field::Bytes(&mut s.pay.ct), "out" => Field::Bytes(&mut s.pay.out), "mem" => Field::Bytes(&mut s.pay.mem), _ => return Err(e()) } }
        _ => return Err(e()) })
}
fn read(b: &mut Block, path: &str) -> Res<Vec<u8>> { Ok(match field(b, path)? { Field::U64(x) => x.to_le_bytes().to_vec(), Field::I64(x) | Field::H64(x) => x.to_le_bytes().to_vec(), Field::U32(x) => x.to_le_bytes().to_vec(), Field::Dg(d) => by(d).to_vec(), Field::Bytes(v) => v.to_vec() }) }

/// A place or a length from a request. The same on every machine: what does not fit a 32 bit word lies outside every block.
fn size(n: u64) -> usize { n.min(u32::MAX as u64) as usize }
fn unhex(s: &str) -> Option<Vec<u8>> { if s.len() % 2 != 0 || !s.is_ascii() { return None; } (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).ok()).collect() }
fn int(v: &Value) -> Option<i128> { v.as_i64().map(i128::from).or(v.as_u64().map(i128::from)).or_else(|| v.as_str().filter(|s| s.len() < 30).and_then(|s| s.parse().ok())) }
/// The kind of a number change: by direction and by order of magnitude, so that +7 after +5 is not a new test.
fn kind(old: i128, new: i128) -> String { if new == 0 { return "zero".into(); } if new < 0 && old >= 0 { return "negative".into(); } let d = new - old; format!("{}{}", if d < 0 { "less" } else { "more" }, match d.unsigned_abs() { 0..=1000 => " by little", 1001..=1_000_000_000 => "", _ => " by much" }) }

fn set(b: &mut Block, path: &str, v: &Value) -> Res<String> {
    let copied = match v.get("copy").and_then(Value::as_str) { Some(p) => Some((read(b, p)?, p.to_string())), None => None };
    let number = |old: i128, lo: i128, hi: i128| -> Res<i128> { let new = if let Some((x, _)) = &copied { let mut w = [0u8; 16]; if x.len() > 8 { return Err("That field does not hold a number.".into()); } w[..x.len()].copy_from_slice(x); i128::from_le_bytes(w) } else if let Some(d) = v.get("add") { old + int(d).ok_or("add takes a whole number.")? } else { int(v).ok_or("This field takes a whole number, {\"add\": n} or {\"copy\": field}.")? };
        if new < lo || new > hi { Err("That number does not fit the field.".into()) } else { Ok(new) } };
    let words = |old: &[u8]| -> Res<(Vec<u8>, String)> { if let Some((x, p)) = &copied { if x.len() != old.len() { return Err("The two fields have different sizes.".into()); } return Ok((x.clone(), format!("copy of {p}"))); }
        if let Some(i) = v.get("flip_bit") { let i = i.as_u64().ok_or("flip_bit takes a whole number.").map(size)?; if i >= 8 * old.len() { return Err("That bit lies outside the field.".into()); } let mut x = old.to_vec(); x[i / 8] ^= 1 << (i % 8); return Ok((x, format!("bit in part {}", i / 256))); }
        let x = v.as_str().and_then(unhex).ok_or("This field takes hex, {\"flip_bit\": n} or {\"copy\": field}.")?; if x.len() != old.len() { return Err(format!("This field holds {} bytes.", old.len())); }
        let c = if x.iter().all(|b| *b == 0) { "zero".into() } else if x.iter().all(|b| *b == 255) { "all ones".into() } else { format!("other in part {}", x.iter().zip(old).position(|(a, b)| a != b).unwrap_or(0) / 32) }; Ok((x, c)) };
    Ok(match field(b, path)? {
        Field::U64(x) => { let n = number(*x as i128, 0, u64::MAX as i128)?; let k = kind(*x as i128, n); *x = n as u64; k }
        Field::I64(x) | Field::H64(x) => { let n = number(*x as i128, i64::MIN as i128, i64::MAX as i128)?; let k = kind(*x as i128, n); *x = n as i64; k }
        Field::U32(x) => { let n = number(*x as i128, 0, u32::MAX as i128)?; let k = kind(*x as i128, n); *x = n as u32; k }
        Field::Dg(d) => { let (x, k) = words(&by(d))?; *d = dg(&x); k }
        Field::Bytes(o) => { let (x, k) = words(o)?; o.copy_from_slice(&x); k } })
}
fn take<T>(v: &mut Vec<T>, i: usize, path: &str) -> Res<T> { if i < v.len() { Ok(v.remove(i)) } else { Err(no(path)) } }
fn swap<T>(v: &mut [T], i: usize, j: usize, path: &str) -> Res<()> { if i < v.len() && j < v.len() && i != j { v.swap(i, j); Ok(()) } else { Err(no(path)) } }

pub fn apply_changes(b: &mut Block, changes: &[Value], other: &dyn Fn(u64) -> Option<Block>) -> Res<Done> {
    let mut done = Done::default();
    for c in changes {
        let text = |k: &str| c[k].as_str().ok_or(format!("This change needs {k}.")); let num = |k: &str| c[k].as_u64().ok_or(format!("This change needs a whole number {k}."));
        let from = |k: &str| num(k).and_then(|h| other(h).ok_or("That block is not ready for tests.".to_string())); let (op, path, class);
        match text("op")? {
            "set" => { let p = text("path")?; class = set(b, p, &c["value"])?; (op, path) = ("set", p.to_string()); }
            "remove" => { let p = text("path")?; match parts(p)?[..] { [("txs", Some(i))] => { take(&mut b.txs, i, p)?; } [("mints", Some(i))] => { take(&mut b.mints, i, p)?; } [("stamps", Some(i))] => { take(&mut b.stamps, i, p)?; }
                    [("txs", Some(i)), ("outs", Some(j))] => { take(&mut b.txs.get_mut(i).ok_or_else(|| no(p))?.x.outs, j, p)?; } _ => return Err("Only txs, mints, stamps and outs can be removed.".into()) } (op, path, class) = ("remove", p.to_string(), String::new()); }
            "swap" => { let (p, q) = (text("path")?, text("with")?); match (&parts(p)?[..], &parts(q)?[..]) { ([("txs", Some(i))], [("txs", Some(j))]) => swap(&mut b.txs, *i, *j, p)?, ([("mints", Some(i))], [("mints", Some(j))]) => swap(&mut b.mints, *i, *j, p)?,
                    _ => { let (x, y) = (read(b, p)?, read(b, q)?); if x.len() != y.len() { return Err("The two fields have different sizes.".into()); } put(b, p, &y)?; put(b, q, &x)?; } } let (lo, hi) = if p < q { (p, q) } else { (q, p) }; (op, path, class) = ("swap", format!("{lo} with {hi}"), String::new()); }
            "add_out" => { let i = size(num("tx")?); let d = unhex(text("dest")?).filter(|d| d.len() == 32).ok_or("dest takes 32 bytes as hex.")?; let n = int(&c["lamports"]).and_then(|n| u64::try_from(n).ok()).ok_or("lamports takes a whole number.")?; let t = b.txs.get_mut(i).ok_or_else(|| no(&format!("txs[{i}]")))?; if t.x.outs.len() >= 255 { return Err("That payment is full.".into()); } t.x.outs.push((dg(&d), n)); (op, path, class) = ("add_out", format!("txs[{i}]"), if n == 0 { "zero" } else { "" }.into()); }
            "copy_tx" => { let (h, i) = (num("from_height")?, size(num("tx")?)); let t = if h == b.header.height { b.txs.get(i).cloned() } else { from("from_height")?.txs.get(i).cloned() }.ok_or("That block has no such payment.")?; b.txs.push(t); (op, path, class) = ("copy_tx", format!("txs[{i}] of block {h}"), String::new()); }
            "swap_proof" => { let h = num("from_height")?; let s = from("from_height")?.stamps.first().cloned().ok_or("That block has no proof.")?; b.stamps.get_mut(0).ok_or("There is no proof left to swap.")?.object = s.object; (op, path, class) = ("swap_proof", format!("block {h}"), String::new()); }
            "copy_stamp" => { let s = b.stamps.first().cloned().ok_or("There is no proof left to copy.")?; b.stamps.push(s); (op, path, class) = ("copy_stamp", "stamps".into(), String::new()); }
            "assign" => { let v: Vec<u8> = c["value"].as_array().filter(|v| v.len() <= 64).and_then(|v| v.iter().map(|x| x.as_u64().and_then(|x| u8::try_from(x).ok())).collect()).ok_or("assign takes a list of small whole numbers.")?; class = format!("{v:?}"); b.assign = v; (op, path) = ("assign", "assign".into()); }
            "proof_bytes" => { let at = size(num("offset")?); let x = unhex(text("hex")?).filter(|x| !x.is_empty() && x.len() <= 256).ok_or("hex takes 1 to 256 bytes.")?; let o = &mut b.stamps.get_mut(0).ok_or("There is no proof left to change.")?.object; let end = at.checked_add(x.len()).filter(|e| *e <= o.len()).ok_or("The byte range lies outside the proof.")?; let first = (at..end).find(|i| o[*i] != x[i - at]); o[at..end].copy_from_slice(&x); (op, path, class) = ("set", "stamps[0].proof".into(), format!("other in part {}", first.unwrap_or(at) / 32)); }
            "cut_proof" => { let n = size(num("bytes")?); let o = &mut b.stamps.get_mut(0).ok_or("There is no proof left to change.")?.object; if n == 0 || n > o.len() { return Err("bytes lies outside the proof.".into()); } o.truncate(o.len() - n); (op, path, class) = ("cut_proof", "stamps[0]".into(), if o.is_empty() { "all" } else { "" }.into()); }
            "replay" => { done.replay = true; (op, path, class) = ("replay", "block".into(), String::new()); }
            "raw" => { let at = size(num("offset")?); let x = unhex(text("hex")?).filter(|x| !x.is_empty() && x.len() <= 256).ok_or("hex takes 1 to 256 bytes.")?; done.raw.push((at, x)); (op, path, class) = ("raw", format!("part {}", at / 32), String::new()); }
            _ => return Err("Unknown op. Use set, remove, swap, add_out, copy_tx, swap_proof, copy_stamp, assign, proof_bytes, cut_proof, replay or raw.".into()),
        }
        done.seen.push(Seen { op, path, class });
    }
    Ok(done)
}
fn put(b: &mut Block, path: &str, x: &[u8]) -> Res<()> { match field(b, path)? { Field::U64(v) => *v = u64::from_le_bytes(x.try_into().map_err(|_| "size")?), Field::I64(v) | Field::H64(v) => *v = i64::from_le_bytes(x.try_into().map_err(|_| "size")?), Field::U32(v) => *v = u32::from_le_bytes(x.try_into().map_err(|_| "size")?), Field::Dg(v) => *v = dg(x), Field::Bytes(v) => v.copy_from_slice(x) } Ok(()) }

/// Make the header agree with the changed body again, as a dishonest block maker would. Without this most changes stop at a header digest.
pub fn reseal(b: &mut Block) {
    let (mut ids, mut ct) = (vec![], vec![]); for t in &b.txs { let c = t.ct_digests(); let e = t.effecting_with(&c); let _ = sighash_of(&e, &[]); ids.push(txid_of(&e)); ct.extend(c); }
    b.header.wtx = b.wtx(&ids); b.header.stamps = b.stamp_digest(); b.header.stream = b.stream(&ct);
}
fn tx(t: &Tx) -> Value { json!({ "id": hex(&by(&t.txid())), "branch": t.branch, "vbal": t.vbal.to_string(), "fee": t.mt.fee.to_string(), "x": t.mt.x, "lock": t.x.lock, "expiry": t.x.expiry, "cm_f": hex(&by(&t.mt.cm_f)), "outs": t.x.outs.iter().map(|o| json!({ "dest": hex(&by(&o.0)), "lamports": o.1.to_string() })).collect::<Vec<_>>(), "l": t.l.len(), "pairs": t.mt.pairs.len(), "slots": t.slots.len(), "ct_bytes": t.slots.first().map_or(0, |s| s.pay.ct.len()) }) }
pub fn describe(b: &Block) -> Value { let h = &b.header; let d = |x: &Dg| hex(&by(x));
    json!({ "header": { "height": h.height, "prev": d(&h.prev), "wtx": d(&h.wtx), "stamps": d(&h.stamps), "anchor": d(&h.anchor), "stream": d(&h.stream) }, "mints": b.mints.iter().map(|m| json!({ "pk": d(&m.pk), "lamports": m.v.to_string() })).collect::<Vec<_>>(),
        "txs": b.txs.iter().map(tx).collect::<Vec<_>>(), "stamps": b.stamps.iter().map(|s| json!({ "h": s.h, "proofBytes": s.object.len() })).collect::<Vec<_>>(), "assign": b.assign }) }
