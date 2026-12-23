// The wallet's own worker. The key arrives here from the page and goes into the module; no request below carries anything about it.
import { imports, start, system } from './wasi.js';

const HERE = new URL('.', import.meta.url);
const DOWN = 'The network cannot be reached right now.';
let m = null; // { x: exports, memory }
let threads = 1;

async function code(name) {
  let r;
  try { r = await fetch(new URL(name + location.search, HERE)); } catch { throw new Error('You seem to be offline. Check your connection and try again.'); }
  if (!r.ok) throw new Error(DOWN);
  return WebAssembly.compileStreaming(r);
}
async function many(n) {
  const module = await code('prover.wasm');
  const memory = new WebAssembly.Memory({ initial: 1024, maximum: 32768, shared: true });
  const slots = new SharedArrayBuffer(4 * (3 * (n + 1) + 1));
  const made = [];
  try {
    await Promise.all(Array.from({ length: n + 1 }, (_, i) => new Promise((ok, no) => {
      const w = new Worker(new URL(`prover-thread.js${location.search}`, HERE), { type: 'module' });
      made.push(w);
      w.onmessage = ok; w.onerror = () => no(new Error('no threads'));
      w.postMessage({ module, memory, slots, i });
    })));
    const words = new Int32Array(slots);
    const w = new WebAssembly.Instance(module, imports(module, () => memory, { system: system(() => memory), 'thread-spawn': (arg) => start(words, arg) }));
    w.exports._initialize();
    if (w.exports.threads(n) !== 1) throw new Error('no threads');
    threads = n;
    return { x: w.exports, memory };
  } catch (e) { for (const w of made) w.terminate(); throw e; }
}
async function single() {
  const module = await code('prover-one.wasm');
  let memory = null;
  const w = new WebAssembly.Instance(module, imports(module, () => memory, { system: system(() => memory) }));
  memory = w.exports.memory;
  w.exports._initialize();
  return { x: w.exports, memory };
}
// With threads where the page may use them, on one thread everywhere else. Both keep the key here.
async function load() {
  const n = Math.max(1, Math.min(8, navigator.hardwareConcurrency || 2));
  if (n > 1 && globalThis.crossOriginIsolated === true && typeof SharedArrayBuffer === 'function') {
    try { m = await many(n); return; } catch (e) { console.warn('wallet: one thread,', e?.message); }
  }
  m = await single();
}
const bytes = (p, n) => new Uint8Array(m.memory.buffer, p, n);
function read(p) {
  const n = new DataView(m.memory.buffer).getUint32(p, true);
  const out = bytes(p + 4, n).slice();
  m.x.done(p, n + 4);
  return out;
}
function ask(op, body = new Uint8Array()) {
  const b = typeof body === 'string' ? new TextEncoder().encode(body) : body;
  const p = m.x.room(b.length);
  bytes(p, b.length).set(b);
  const a = m.x.ask(op.charCodeAt(0), p, b.length);
  m.x.done(p, b.length);
  const out = JSON.parse(new TextDecoder().decode(read(a)));
  if (out.error) throw new Error(out.error);
  return out;
}

let next = 0; // the block to read next
async function get(path, kind) {
  let r;
  try { r = await fetch(`/api/v1/${path}`); } catch { throw new Error('You seem to be offline. Check your connection and try again.'); }
  if (!r.ok) throw new Error(DOWN);
  return kind === 'bytes' ? new Uint8Array(await r.arrayBuffer()) : r.json();
}
// Every wallet reads every block, so the requests say nothing about which payments are its own.
async function follow(again = true) {
  const head = await get('head');
  let hash = null;
  while (next < head.next) {
    const some = await Promise.all(Array.from({ length: Math.min(8, head.next - next) }, (_, i) => get(`raw/${next + i}`, 'bytes')));
    try {
      for (const b of some) { const a = ask('b', b); next = a.next; hash = a.head; }
    } catch (e) {
      if (!again) throw e;
      ask('r'); next = 0; // the chain was started anew
      return follow(false);
    }
  }
  if (again && (head.next < next || (hash && hash !== head.hash))) { ask('r'); next = 0; return follow(false); }
}
async function submit() {
  let r;
  const body = read(m.x.taken());
  for (let i = 0; i < 3; i++) {
    if (i) await new Promise((ok) => setTimeout(ok, 1500 * i));
    try { r = await fetch('/api/v1/submit', { method: 'POST', headers: { 'content-type': 'application/octet-stream' }, body }); } catch { continue; }
    if (r.status < 500 && r.status !== 429) break;
  }
  if (!r) throw Object.assign(new Error('The payment is proved, but the network did not answer. Check your balance before trying again.'), { unsure: true });
  const out = await r.json().catch(() => null);
  if (!r.ok) throw Object.assign(new Error(typeof out?.error === 'string' ? out.error : DOWN), { unsure: r.status >= 500 });
}
async function pay(op, order) {
  await follow();
  const made = ask(op, JSON.stringify(order));
  try { await submit(); } catch (e) { if (!e.unsure) ask('x', made.id); throw e; }
  return made;
}
const calls = {
  open: ({ key }) => { const k = Uint8Array.from(key.match(/../g), (x) => Number.parseInt(x, 16)); ask('k', k); k.fill(0); },
  address: () => ask('a'),
  valid: ({ to }) => ask('c', to).valid,
  balance: async () => { await follow(); return ask('m'); },
  prepare: () => ({ ...ask('p'), threads, memoryMb: Math.round(m.memory.buffer.byteLength / 2 ** 20) }),
  send: (o) => pay('s', o),
  unshield: (o) => pay('u', o),
  selfTest: () => ask('t'),
};
// One call after the other. A module that could not be fetched is fetched again with the next call.
let line = Promise.resolve();
onmessage = ({ data: { id, call, with: o } }) => {
  line = line.then(async () => {
    try {
      if (!m) await load();
      postMessage({ id, out: await calls[call](o || {}) });
    } catch (e) {
      // no module, no memory, or a stop inside the module, after which its memory cannot be trusted
      const cannot = !m ? !/offline|network/.test(e?.message) : e instanceof WebAssembly.RuntimeError || e instanceof RangeError || /module stopped/.test(e?.message);
      if (cannot) console.warn('wallet:', e?.message);
      postMessage({ id, error: cannot ? 'This browser cannot make private payments by itself.' : e.message, cannot });
    }
  });
};
