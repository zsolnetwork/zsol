// The few system calls that the wallet module makes: randomness, the clock, and nothing else. There are no files and no network here.
export function system(memory) {
  const view = () => new DataView(memory().buffer);
  const part = new Uint8Array(65536);
  const calls = {
    random_get(p, n) {
      for (let i = 0; i < n; i += part.length) {
        const b = part.subarray(0, Math.min(part.length, n - i));
        crypto.getRandomValues(b); // shared memory is not accepted here, so the bytes take one more step
        new Uint8Array(memory().buffer, p + i, b.length).set(b);
      }
      part.fill(0);
      return 0;
    },
    clock_time_get(id, _precision, p) {
      const ms = id === 0 ? Date.now() : performance.timeOrigin + performance.now();
      view().setBigUint64(p, BigInt(Math.round(ms * 1000)) * 1000n, true);
      return 0;
    },
    fd_write(_fd, list, n, out) {
      let sum = 0;
      for (let i = 0; i < n; i++) sum += view().getUint32(list + 8 * i + 4, true);
      view().setUint32(out, sum, true);
      return 0;
    },
    environ_sizes_get(a, b) { view().setUint32(a, 0, true); view().setUint32(b, 0, true); return 0; },
    environ_get: () => 0,
    sched_yield: () => 0,
    proc_exit(code) { throw new Error(`the module stopped (${code})`); },
  };
  return new Proxy(calls, { get: (o, k) => o[k] ?? (() => 52) }); // 52: not supported
}
export function imports(module, memory, extra) {
  const o = {};
  for (const { module: m, name, kind } of WebAssembly.Module.imports(module)) (o[m] ??= {})[name] = kind === 'memory' ? memory() : extra?.[name] ?? extra?.system[name];
  return o;
}
// Hand a new thread to a sleeping worker. Three words each: state (0 free, 1 to start, 2 taken), thread id, argument. The last word counts ids.
export function start(s, arg) {
  for (let i = 0; 3 * i < s.length - 1; i++) {
    if (Atomics.compareExchange(s, 3 * i, 0, 2) !== 0) continue;
    const id = Atomics.add(s, s.length - 1, 1) + 1;
    s[3 * i + 1] = id;
    s[3 * i + 2] = arg;
    Atomics.store(s, 3 * i, 1);
    Atomics.notify(s, 3 * i);
    return id;
  }
  return -1;
}
