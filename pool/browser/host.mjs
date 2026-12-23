// Runs the bench in Node with the few WASI calls that the program makes. node host.mjs WASM [args]
import { readFileSync, writeFileSync } from 'node:fs'; import { webcrypto } from 'node:crypto';
const [file, ...args] = process.argv.slice(2); let mem; const td = new TextDecoder(), te = new TextEncoder(); const t0 = performance.now();
const v = () => new DataView(mem.buffer), u8 = (p, n) => new Uint8Array(mem.buffer, p, n); const argv = ['bench', ...args].map((a) => te.encode(a + '\0')); const files = new Map(); let nfd = 4;
const known = { random_get(p, n) { webcrypto.getRandomValues(u8(p, n)); return 0; }, clock_time_get(id, _, p) { v().setBigUint64(p, id === 0 ? BigInt(Date.now()) * 1000000n : BigInt(Math.round((performance.now() - t0) * 1e6)), true); return 0; },
  fd_write(fd, iov, n, out) { let s = 0; for (let i = 0; i < n; i++) { const p = v().getUint32(iov + 8 * i, true), l = v().getUint32(iov + 8 * i + 4, true); const b = u8(p, l).slice(); if (fd < 3) process.stdout.write(td.decode(b)); else files.get(fd).push(b); s += l; } v().setUint32(out, s, true); return 0; },
  args_sizes_get(a, b) { v().setUint32(a, argv.length, true); v().setUint32(b, argv.reduce((s, x) => s + x.length, 0), true); return 0; }, args_get(p, b) { argv.forEach((x, i) => { v().setUint32(p + 4 * i, b, true); u8(b, x.length).set(x); b += x.length; }); return 0; },
  environ_sizes_get(a, b) { v().setUint32(a, 0, true); v().setUint32(b, 0, true); return 0; }, environ_get: () => 0, fd_fdstat_get(fd, p) { u8(p, 24).fill(0); v().setUint8(p, fd === 3 ? 3 : 4); v().setBigUint64(p + 8, ~0n & 0xffffffffffffffffn, true); v().setBigUint64(p + 16, 0xffffffffffffffffn, true); return 0; }, proc_exit(c) { throw new Error('exit ' + c); }, sched_yield: () => 0,
  fd_prestat_get(fd, p) { if (fd !== 3) return 8; v().setUint8(p, 0); v().setUint32(p + 4, 4, true); return 0; }, fd_prestat_dir_name(fd, p) { u8(p, 4).set(te.encode('/out')); return 0; },
  path_open(d, f, p, n, o, r1, r2, ff, out) { files.set(nfd, []); v().setUint32(out, nfd++, true); return 0; }, fd_close(fd) { if (files.has(fd)) writeFileSync('/tmp/payment.bin', Buffer.concat(files.get(fd))); return 0; } };
const wasi = new Proxy(known, { get: (o, k) => o[k] ?? (() => { console.log('unmet WASI call', k); return 52; }) });
const m = new WebAssembly.Module(readFileSync(file)); const imp = {}; for (const { module, name } of WebAssembly.Module.imports(m)) (imp[module] ??= {})[name] = wasi[name];
const i = new WebAssembly.Instance(m, imp); mem = i.exports.memory; try { i.exports._start(); } catch (e) { if (e.message !== 'exit 0') console.log(e.stack.split('\n').slice(0, 14).join('\n')); }
console.log('memory', (mem.buffer.byteLength / 2 ** 20).toFixed(0), 'MB');
