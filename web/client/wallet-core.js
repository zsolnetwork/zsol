// The wallet key and the calls that use it. The key is made here, in the browser, and kept for this
// tab only. Payments are made here too, by prover.js. Only a person who said yes to it (useOurs) has
// their key sent to our prover, for as long as the tab is open.
import * as P from './prover.js';
import * as T from './tx.js';

const SLOT = 'wallet-key';
const OURS = 'wallet-ours';
const HEX = /^[0-9a-f]{64}$/;
const hex = (b) => Array.from(b, (x) => x.toString(16).padStart(2, '0')).join('');
const unhex = (s) => Uint8Array.from(s.match(/../g), (x) => Number.parseInt(x, 16));

let key = null;
try { const k = sessionStorage.getItem(SLOT); if (HEX.test(k || '')) key = k; } catch { /* storage is off, the key stays in memory */ }
let ours = false;
try { ours = key !== null && sessionStorage.getItem(OURS) === 'yes'; } catch { /* then it is asked again */ }

export const hasWallet = () => key !== null;
export const newKey = () => hex(crypto.getRandomValues(new Uint8Array(32)));
export const validKey = (k) => HEX.test(String(k).trim().toLowerCase());
// A key that is already open is never replaced; it has to be closed first.
export function openWallet(k) {
  if (key) throw new Error('A wallet is already open in this tab.');
  key = String(k).trim().toLowerCase();
  try { sessionStorage.setItem(SLOT, key); } catch { /* memory only */ }
}
export function closeWallet() { key = null; ours = false; P.close(); try { sessionStorage.removeItem(SLOT); sessionStorage.removeItem(OURS); } catch { /* nothing kept */ } }
// Only from the button on the screen that says what it means.
export function useOurs() { ours = true; P.close(); try { sessionStorage.setItem(OURS, 'yes'); } catch { /* memory only */ } }
export const usesOurs = () => ours;
export const tryHere = () => P.retry();
export const revealKey = () => key;

// The same Solana wallet always signs the same text the same way, so the signature gives back the same key.
// This text can never change: another text is another wallet.
export const linkText = (site, address) => `Open my private wallet on ${site}\n\nWallet: ${address}\n\nOnly sign this on ${site}.`;
export async function keyFrom(text, address, { signedMessage, signature }) {
  const same = (a, b) => a.length === b.length && a.every((x, i) => x === b[i]);
  const message = T.utf8(text);
  if ((signedMessage && !same(signedMessage, message)) || signature?.length !== 64 || !(await T.verify(signature, message, T.key32(address)))) throw new Error('This wallet cannot be used here. Create a wallet with a key instead.');
  return hex(new Uint8Array(await crypto.subtle.digest('SHA-256', T.concat(T.utf8('private wallet from signature v1'), signature))));
}

export async function call(path, body) {
  let r;
  try {
    r = await fetch(`/api${path}`, body === undefined ? {} : { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify(body) });
  } catch {
    throw new Error('You seem to be offline. Check your connection and try again.');
  }
  const out = await r.json().catch(() => null);
  if (!r.ok || !out || out.error) throw new Error(typeof out?.error === 'string' ? out.error : 'The network cannot be reached right now.');
  return out;
}
const here = () => {
  if (!key) throw new Error('Open a wallet first.');
  if (!P.isOpen()) P.open(key);
  return P;
};
const withKey = (path, body = {}) => {
  if (!ours || !key) throw new Error('Open a wallet first.');
  return call(`/v1/${path}`, { seed: key, ...body });
};
// The slow start of the first payment. Ask for it early.
export const prepare = async () => (ours || !key ? null : here().prepare());
export const isReady = () => ours || P.isReady();
export const address = async () => (ours ? withKey('address') : here().address());
// Deposits use a short form of the address, which fits an ordinary transaction. Each one is new, so deposits cannot be matched up.
export const depositBytes = async () => unhex((await address()).depositHex);
export const balance = async () => (ours ? withKey('balance') : here().balance());
export const send = async (to, lamports, memo) => (ours ? withKey('send', { to, lamports: String(lamports), ...(memo ? { memo } : {}) }) : here().send(to, lamports, memo));
export const unshield = async (dest, lamports) => (ours ? withKey('unshield', { dest, lamports: String(lamports) }) : here().unshield(dest, lamports));

export async function rpc(method, params = [], net = 'rpc') {
  let r;
  try {
    r = await fetch(`/api/${net}`, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }) });
  } catch {
    throw new Error('You seem to be offline. Check your connection and try again.');
  }
  const out = await r.json().catch(() => null);
  if (out?.error) throw new Error(explain(out.error));
  if (!r.ok || !out) throw new Error('The network cannot be reached right now.');
  return out.result;
}
// Reasons the shielded pool program gives (node/programs/shielded-pool/src/ledger.rs, counted from
// 6000) and the ones the bridge program gives (bridge/program/src/lib.rs).
const FAULTS = {
  6003: 'Deposits are paused.',
  6004: 'That is too much for one deposit.',
  6005: 'Private deposits are full for now.',
  6006: 'That amount is too small to deposit.',
  6008: 'Busy right now. Try again in a minute.',
  9: 'The bridge is paused.',
  10: 'That amount is too small for the bridge.',
  11: 'The bridge is full for now.',
};
function explain(e) {
  const m = typeof e === 'string' ? e : e.message || '';
  const code = m.match(/custom program error: 0x([0-9a-f]+)/i)?.[1];
  if (code && FAULTS[Number.parseInt(code, 16)]) return FAULTS[Number.parseInt(code, 16)];
  if (code === '1' || /insufficient|debit an account/i.test(m)) return 'There is not enough SOL in the account for this.';
  return 'That did not go through. Check the amount and try again.';
}

// Each wallet has a second, public account for SOL that has arrived but is not private yet.
// Its key comes from the same wallet key, so there is one thing to back up.
export async function publicAccount() {
  const secret = new Uint8Array(await crypto.subtle.digest('SHA-256', T.concat(T.utf8('public account v1'), unhex(key))));
  return { secret, address: await T.publicKey(secret) };
}
export async function publicBalance(addr) { return BigInt((await rpc('getBalance', [addr, { commitment: 'confirmed' }])).value); }

export async function confirm(signature, net = 'rpc', want = 'confirmed') {
  const until = Date.now() + 90_000;
  while (Date.now() < until) {
    const s = (await rpc('getSignatureStatuses', [[signature]], net)).value[0];
    if (s?.err) throw new Error('That did not go through.');
    if (s && (s.confirmationStatus === want || s.confirmationStatus === 'finalized')) return;
    await new Promise((r) => setTimeout(r, 1200));
  }
  throw new Error('Still working on it. Check your balance before you try again.');
}
async function submit(raw) { return rpc('sendTransaction', [T.toBase64(raw), { encoding: 'base64', preflightCommitment: 'confirmed' }]); }
const blockhash = async (net) => (await rpc('getLatestBlockhash', [{ commitment: 'confirmed' }], net)).value.blockhash;

export const SIGNATURE_FEE = 5000n;
export async function shield(program, addressBytes, lamports) {
  const me = await publicAccount();
  const msg = T.message({ payer: me.address, ixs: [T.computeLimit(60_000), T.shield(program, me.address, lamports, addressBytes)], blockhash: await blockhash() });
  const { raw, signature } = await T.signTransaction(msg, me.secret);
  await submit(raw);
  await confirm(signature);
  return signature;
}
const returnMessage = async ({ reserve, codename }, from, dest, lamports) => T.message({ payer: from, ixs: [T.transfer(from, reserve, lamports), T.memo(`${codename}:unwrap:${dest}`)], blockhash: await blockhash() });
export const unwrap = async (bridge, dest, lamports) => returnFrom(bridge, await publicAccount(), dest, lamports);
/** The same for SOL that sits here under the address of a connected Solana wallet. That wallet signs it. */
export async function unwrapWith(bridge, { wallet, account }, dest, lamports) {
  const transaction = T.concat(Uint8Array.of(1), new Uint8Array(64), await returnMessage(bridge, account.address, dest, lamports));
  const [{ signedTransaction: raw }] = await wallet.features['solana:signTransaction'].signTransaction({ account, transaction });
  const signature = T.b58encode(raw.slice(1, 65));
  await submit(raw);
  await confirm(signature);
  return signature;
}
async function returnFrom(bridge, me, dest, lamports) {
  const msg = await returnMessage(bridge, me.address, dest, lamports);
  const { raw, signature } = await T.signTransaction(msg, me.secret);
  await submit(raw);
  await confirm(signature);
  return signature;
}
// Taking SOL out: it leaves the private balance into an account used once, and goes on to Solana from there. The account
// comes from the wallet key and a number, so whatever is left in it after a closed tab can be found and sent on.
async function outAccount(i) {
  const secret = new Uint8Array(await crypto.subtle.digest('SHA-256', T.concat(T.utf8('withdraw v1'), unhex(key), T.u32(i))));
  return { secret, address: await T.publicKey(secret) };
}
async function eachOut(visit) {
  for (let i = 0; ; i++) {
    const a = await outAccount(i);
    const used = (await rpc('getSignaturesForAddress', [a.address, { limit: 1, commitment: 'confirmed' }])).length > 0 || (await publicBalance(a.address)) > 0n;
    if (!used) return a;
    await visit?.(a);
  }
}
/** Withdrawals that stopped half way. */
export async function unfinished() {
  const left = [];
  await eachOut(async (a) => { const l = await publicBalance(a.address); if (l > SIGNATURE_FEE) left.push({ account: a, lamports: l - SIGNATURE_FEE }); });
  return left;
}
export const sendHome = (bridge, account, dest, lamports) => returnFrom(bridge, account, dest, lamports);
export async function withdraw(bridge, dest, lamports, step) {
  const account = await eachOut();
  step('Taking it out of your private balance');
  const out = await unshield(account.address, lamports + SIGNATURE_FEE);
  const until = Date.now() + 180_000;
  while ((await publicBalance(account.address)) < lamports + SIGNATURE_FEE) {
    if (Date.now() > until) throw new Error('This is taking longer than usual. Your SOL is safe. Open your wallet again in a minute to finish.');
    await new Promise((r) => setTimeout(r, 1500));
  }
  step('Sending it to Solana');
  return { ...out, signature: await returnFrom(bridge, account, dest, lamports) };
}
/** Waits for the release on Solana. Resolves with its transaction, or null when it is still on its way. */
export async function released(signature) {
  const until = Date.now() + 120_000;
  while (Date.now() < until) {
    const r = await call(`/bridge/transfer/${signature}`).catch(() => null);
    const t = r?.returns?.[0];
    if (t?.status === 'released') return t.sent || '';
    await new Promise((x) => setTimeout(x, 2500));
  }
  return null;
}
export async function wrapMessage(program, depositor, lamports, dest) {
  const [cfg, vault] = await Promise.all([T.pda([T.utf8('config')], program), T.pda([T.utf8('vault')], program)]);
  const ix = { program, accounts: [[depositor, 1, 1], [cfg, 1, 0], [vault, 1, 0], [T.SYSTEM, 0, 0]], data: T.concat(Uint8Array.of(1), T.u64(lamports), T.key32(dest)) };
  return T.message({ payer: depositor, ixs: [ix], blockhash: await blockhash('solana') });
}

export const LAMPORTS = 1_000_000_000n;
export function parseSol(text) {
  const t = String(text).trim().replace(/,/g, '');
  if (!/^(\d+\.?\d{0,9}|\.\d{1,9})$/.test(t)) return null;
  const [w, f = ''] = t.split('.');
  const n = BigInt(w || 0) * LAMPORTS + BigInt(f.padEnd(9, '0'));
  return n > 0n ? n : null;
}
export function fmt(l) {
  const n = BigInt(l);
  const f = (n % LAMPORTS).toString().padStart(9, '0').replace(/0+$/, '');
  return `${(n / LAMPORTS).toString().replace(/\B(?=(\d{3})+$)/g, ',')}${f ? `.${f}` : ''}`;
}
