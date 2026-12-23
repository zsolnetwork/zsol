// Addresses and transactions, small enough to read in one sitting.
import * as ed from '@noble/ed25519';

const ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
export function b58encode(bytes) {
  let n = 0n;
  for (const b of bytes) n = (n << 8n) | BigInt(b);
  let s = '';
  while (n > 0n) { s = ALPHABET[Number(n % 58n)] + s; n /= 58n; }
  for (const b of bytes) { if (b) break; s = `1${s}`; }
  return s;
}
export function b58decode(text) {
  let n = 0n;
  for (const c of text) {
    const v = ALPHABET.indexOf(c);
    if (v < 0) throw new Error('Not a valid address');
    n = n * 58n + BigInt(v);
  }
  const out = [];
  while (n > 0n) { out.unshift(Number(n & 255n)); n >>= 8n; }
  for (const c of text) { if (c !== '1') break; out.unshift(0); }
  return Uint8Array.from(out);
}
export const key32 = (text) => {
  const b = b58decode(String(text).trim());
  if (b.length !== 32) throw new Error('Not a valid address');
  return b;
};
export const isAddress = (t) => { try { key32(t); return true; } catch { return false; } };
export const concat = (...parts) => {
  const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0));
  let o = 0;
  for (const p of parts) { out.set(p, o); o += p.length; }
  return out;
};
const le = (n, size) => Uint8Array.from({ length: size }, (_, i) => Number((BigInt(n) >> BigInt(8 * i)) & 255n));
export const u16 = (n) => le(n, 2);
export const u32 = (n) => le(n, 4);
export const u64 = (n) => le(n, 8);
export const utf8 = (s) => new TextEncoder().encode(s);
export const toBase64 = (b) => { let s = ''; for (const x of b) s += String.fromCharCode(x); return btoa(s); };
const sha256 = async (b) => new Uint8Array(await crypto.subtle.digest('SHA-256', b));

export const SYSTEM = '11111111111111111111111111111111';
export const MEMO = 'MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr';

// Program address: the first hash, counting the last byte down from 255, that is not a curve point.
export async function pda(seeds, program) {
  const tail = concat(key32(program), utf8('ProgramDerivedAddress'));
  for (let bump = 255; bump >= 0; bump--) {
    const h = await sha256(concat(...seeds, Uint8Array.of(bump), tail));
    try { ed.Point.fromBytes(h, true); } catch { return b58encode(h); }
  }
  throw new Error('No address found');
}

// Orders the accounts the way every Solana message format wants them.
function compile(payer, ixs) {
  const seen = new Map([[payer, { s: true, w: true }]]);
  for (const ix of ixs) {
    for (const [k, w, s] of ix.accounts) {
      const m = seen.get(k) || { s: false, w: false };
      seen.set(k, { s: m.s || !!s, w: m.w || !!w });
    }
    if (!seen.has(ix.program)) seen.set(ix.program, { s: false, w: false });
  }
  const rank = (m) => (m.s ? 0 : 2) + (m.w ? 0 : 1);
  const keys = [...seen].sort((a, b) => rank(a[1]) - rank(b[1]));
  const list = keys.map(([k]) => k);
  const n = (r) => keys.filter(([, m]) => rank(m) === r).length;
  return {
    header: Uint8Array.of(n(0) + n(1), n(1), n(3)),
    keys: list,
    ixs: ixs.map((ix) => ({ program: list.indexOf(ix.program), accounts: Uint8Array.from(ix.accounts, ([k]) => list.indexOf(k)), data: ix.data })),
  };
}

const compact = (n) => { const out = []; do { out.push((n & 127) | (n > 127 ? 128 : 0)); n >>= 7; } while (n); return Uint8Array.from(out); };
export function message({ payer, ixs, blockhash }) {
  const c = compile(payer, ixs);
  return concat(c.header, compact(c.keys.length), ...c.keys.map(key32), key32(blockhash), compact(c.ixs.length),
    ...c.ixs.map((i) => concat(Uint8Array.of(i.program), compact(i.accounts.length), i.accounts, compact(i.data.length), i.data)));
}

export async function signTransaction(msg, secret) {
  const signature = await ed.signAsync(msg, secret);
  return { raw: concat(Uint8Array.of(1), signature, msg), signature: b58encode(signature) };
}
export const verify = (signature, msg, key) => ed.verifyAsync(signature, msg, key);
export const publicKey = async (secret) => b58encode(await ed.getPublicKeyAsync(secret));

export const transfer = (from, to, lamports) => ({ program: SYSTEM, accounts: [[from, 1, 1], [to, 1, 0]], data: concat(u32(2), u64(lamports)) });
export const memo = (text) => ({ program: MEMO, accounts: [], data: utf8(text) });
export const shield = ({ program, pool, mints }, payer, lamports, addr) => ({
  program, accounts: [[payer, 1, 1], [pool, 1, 0], [mints, 1, 0], [SYSTEM, 0, 0]],
  data: concat(Uint8Array.of(1), u64(lamports), u16(addr.length), addr),
});
export const computeLimit = (units) => ({ program: 'ComputeBudget111111111111111111111111111111', accounts: [], data: concat(Uint8Array.of(2), u32(units)) });
