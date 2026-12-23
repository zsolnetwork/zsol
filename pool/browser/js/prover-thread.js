// One thread of the prover. It sleeps until the module asks for a thread.
import { imports, start, system } from './wasi.js';

onmessage = async ({ data: { module, memory, slots, i } }) => {
  const s = new Int32Array(slots);
  postMessage('up');
  // the loop never returns to the page's event queue; closing the wallet ends the worker
  for (;;) {
    for (let v; (v = Atomics.load(s, 3 * i)) !== 1;) Atomics.wait(s, 3 * i, v);
    const w = new WebAssembly.Instance(module, imports(module, () => memory, { system: system(() => memory), 'thread-spawn': (arg) => start(s, arg) }));
    w.exports.wasi_thread_start(s[3 * i + 1], s[3 * i + 2]);
    Atomics.store(s, 3 * i, 0);
  }
};
