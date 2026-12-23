// The page's side of the wallet: the same calls and answers as the wallet API had, made on this device.
//   open(key), address(), balance(), send(to, lamports, memo), unshield(dest, lamports), prepare(), close()
let w = null;
let n = 0;
const waiting = new Map();

function call(name, o) {
  if (!w) return Promise.reject(new Error('No wallet is open.'));
  return new Promise((ok, no) => { waiting.set(++n, { ok, no }); w.postMessage({ id: n, call: name, with: o }); });
}
const CANNOT = 'This browser cannot make private payments by itself.';
// The tab may be ended by the system while the prover is built, for want of memory. A mark that nothing else would leave tells us.
const MARK = 'zsol.building';
const mark = (on) => { try { if (on) sessionStorage.setItem(MARK, '1'); else sessionStorage.removeItem(MARK); } catch { /* no mark */ } };
let died = false;
try { died = sessionStorage.getItem(MARK) === '1'; } catch { /* no mark */ }
mark(false);
globalThis.addEventListener?.('pagehide', () => mark(false));

const trouble = (text, cannot) => Object.assign(new Error(text), { cannot });
export function open(key) {
  close();
  if (died) return;
  // PROVER_MARK is put in by web/src/assets.js and changes with the prover's files
  w = new Worker(`/assets/prover-worker.js?m=${PROVER_MARK}`, { type: 'module' });
  w.onmessage = ({ data: { id, out, error, cannot } }) => {
    const p = waiting.get(id);
    waiting.delete(id);
    if (p) { if (error) p.no(trouble(error, cannot)); else p.ok(out); }
    if (cannot) end(CANNOT, true);
  };
  w.onerror = () => end(CANNOT, true);
  opened = call('open', { key });
  opened.catch(() => { opened = null; });
  again = key;
}
let opened = null;
let again = null;
let ready = null;
let done = false;
function end(text, cannot) {
  w?.terminate(); // frees the memory that held the key
  w = null; ready = null; done = false; opened = null;
  for (const p of waiting.values()) p.no(trouble(text, cannot));
  waiting.clear();
}
export function close() { again = null; end('The wallet was closed.'); }
/** After a tab that was ended half way: have another go. */
export function retry() { died = false; }
export const isOpen = () => w !== null;
async function ask(name, o) {
  if (died) throw trouble(CANNOT, true);
  if (w && !opened) opened = call('open', { key: again }); // the first try had no network
  await opened;
  return call(name, o);
}
export const address = () => ask('address'); // { address, addressHex, depositHex }, with another depositHex each time
export const validAddress = (to) => ask('valid', { to });
export const balance = () => ask('balance'); // { spendable, pending, history, height }
// Builds the prover: call it as soon as a payment seems likely. Payments do it themselves otherwise.
export function prepare() {
  if (!ready) {
    mark(true);
    ready = ask('prepare').then((x) => { done = true; return x; }, (e) => { ready = null; throw e; }).finally(() => mark(false));
    ready.catch(() => {});
  }
  return ready;
}
export const isReady = () => done;
export const send = (to, lamports, memo) => ask('send', { to, lamports: String(lamports), ...(memo ? { memo } : {}) });
export const unshield = (dest, lamports) => ask('unshield', { dest, lamports: String(lamports) });
export const selfTest = () => ask('selfTest');
