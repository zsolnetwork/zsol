// Solana reads, and an outbox that sends each payment or memo at most once.
import * as T from '../../web/client/tx.js';

export const STREAMFLOW = 'strmRqUCoQUgGUan5YhzUZa6KqdzwX5L6FpUxfmKg5m';
const TOKEN_PROGRAMS = ['TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA', 'TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb'];
const ATA = 'ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL';

export class Rpc {
  constructor(url) { this.url = url; this.id = 0; }
  async call(method, params = []) {
    const r = await fetch(this.url, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: ++this.id, method, params }), signal: AbortSignal.timeout(12_000) });
    const o = await r.json(); if (o.error) throw new Error(`${method}: ${o.error.message}`); return o.result;
  }
  async account(address) { const v = (await this.call('getAccountInfo', [address, { encoding: 'base64', commitment: 'finalized' }])).value; return v && { owner: v.owner, data: Buffer.from(v.data[0], 'base64') }; }
}

// A Streamflow contract. Offsets follow the layout in Streamflow's own SDK (13.5.0, solana/layout.ts).
export function decodeLock(b) {
  if (b.length < 704) throw new Error('not a Streamflow contract');
  const u = (o) => b.readBigUInt64LE(o); const key = (o) => T.b58encode(b.subarray(o, o + 32));
  return { withdrawn: u(17), canceledAt: u(25), end: u(33), sender: key(49), recipient: key(113), mint: key(177), start: u(409), deposited: u(417), period: u(425), perPeriod: u(433), cliff: u(441), cliffAmount: u(449), cancelable: b[457] !== 0 || b[458] !== 0, closed: b[671] !== 0, pausedAt: u(672), pausedFor: u(680), rateChangedAt: u(688), unlockedAtRateChange: u(696) };
}
// What the lock has released at a time, in the token's smallest unit. The same sum as the SDK's calculateUnlockedAmount, but never more:
// it stops at a cancel or a pause and takes past pauses off.
export function released(l, seconds) {
  let t = BigInt(Math.floor(seconds));
  for (const stop of [l.canceledAt, l.pausedAt]) if (stop > 0n && stop < t) t = stop;
  if (l.pausedFor > 0n) t -= l.pausedFor;
  if (t < l.cliff || l.period === 0n) return 0n;
  const [from, base] = l.rateChangedAt === 0n ? [l.cliff, l.cliffAmount] : [l.rateChangedAt, l.unlockedAtRateChange];
  const sum = (t > from ? (t - from) / l.period : 0n) * l.perPeriod + base;
  return sum < l.deposited ? sum : l.deposited;
}

export async function mintInfo(rpc, mint) {
  const a = await rpc.account(mint);
  if (!a || !TOKEN_PROGRAMS.includes(a.owner) || a.data.length < 82) throw new Error('TOKEN_CA is not a token on Solana');
  return { program: a.owner, decimals: a.data[44] };
}
export const tokenAccount = (owner, mint, program) => T.pda([T.key32(owner), T.key32(program), T.key32(mint)], ATA);
export async function payout({ from, to, mint, program, decimals, amount }) {
  const [src, dst] = await Promise.all([tokenAccount(from, mint, program), tokenAccount(to, mint, program)]);
  return [
    { program: ATA, accounts: [[from, 1, 1], [dst, 1, 0], [to, 0, 0], [mint, 0, 0], [T.SYSTEM, 0, 0], [program, 0, 0]], data: Uint8Array.of(1) }, // makes the account if it is missing
    { program, accounts: [[src, 1, 0], [mint, 0, 0], [dst, 1, 0], [from, 0, 1]], data: T.concat(Uint8Array.of(12), T.u64(amount), Uint8Array.of(decimals)) }, // TransferChecked
  ];
}

// At most once: the signed transaction is stored before it is sent, and a second one is signed only when the chain can no longer take the first.
export class Outbox {
  constructor({ store, rpc, secret, now = Date.now }) { Object.assign(this, { store, rpc, secret, now }); }
  // True when the item is final on chain.
  async step(ref, build) {
    if (await this.store.get('done', ref)) return true;
    const sent = await this.store.find('attempts', { of: ref }, { sort: 'k', limit: 1 }); const last = sent[0];
    if (last) {
      const s = (await this.rpc.call('getSignatureStatuses', [[last.signature], { searchTransactionHistory: true }])).value[0];
      if (s?.confirmationStatus === 'finalized' && !s.err) { await this.store.insert('done', { id: ref, signature: last.signature, at: this.now() }); return true; }
      if (s && !(s.err && s.confirmationStatus === 'finalized')) return false;
      if (!s) {
        const height = await this.rpc.call('getBlockHeight', [{ commitment: 'finalized' }]);
        if (height <= last.lastValid + 32) { await this.#send(last.raw); return false; }
        // asked twice, in two ways, before a second transaction may exist
        if (await this.rpc.call('getTransaction', [last.signature, { commitment: 'finalized', maxSupportedTransactionVersion: 0 }])) return false;
      }
      if (last.k >= 8) throw new Error(`${ref} failed ${last.k} times`);
    }
    const ixs = await build(); if (!ixs) return false;
    const { value } = await this.rpc.call('getLatestBlockhash', [{ commitment: 'finalized' }]);
    const payer = await T.publicKey(this.secret);
    const { raw, signature } = await T.signTransaction(T.message({ payer, ixs, blockhash: value.blockhash }), this.secret);
    const k = (last?.k || 0) + 1; const item = { id: `${ref}:${k}`, of: ref, k, signature, raw: T.toBase64(raw), lastValid: value.lastValidBlockHeight, at: this.now() };
    if (await this.store.insert('attempts', item)) return false; // another instance was first, and its transaction is the one
    await this.#send(item.raw);
    return false;
  }
  async #send(raw) { try { await this.rpc.call('sendTransaction', [raw, { encoding: 'base64', preflightCommitment: 'confirmed' }]); } catch (e) { console.error(`mining: a transaction was not taken yet (${e.message.slice(0, 160)})`); } }
}
