// Runs the test process where the processor lacks what the native one needs: the same source, compiled to WebAssembly.
//   node verifier-host.mjs FILE.wasm SHA256
// The program inside gets four things and nothing else: its input, its output, a clock with random numbers, and read access to
// numbered block files. It has no network, cannot write files or start programs, and its memory has a ceiling set when it was built.
import fs from 'node:fs';
import { createHash, randomFillSync } from 'node:crypto';

const [file, want] = process.argv.slice(2);
const wasm = fs.readFileSync(file);
if (createHash('sha256').update(wasm).digest('hex') !== want) { console.error('the test process has another hash'); process.exit(3); }

const OK = 0, BADF = 8, INVAL = 28, NOENT = 44;
const files = new Map(); let next = 4, memory, input = Buffer.alloc(0), over = false;
const view = () => new DataView(memory.buffer), bytes = (at, n) => new Uint8Array(memory.buffer, at, n);
const vectors = (at, n) => { const v = view(); return Array.from({ length: n }, (_, i) => [v.getUint32(at + 8 * i, true), v.getUint32(at + 8 * i + 4, true)]); };
const chunk = Buffer.alloc(65_536), pause = new Int32Array(new SharedArrayBuffer(4));
function more() { // waits for the next bytes of input
  while (!input.length && !over) {
    try { const n = fs.readSync(0, chunk); if (n) input = Buffer.from(chunk.subarray(0, n)); else over = true; }
    catch (e) { if (e.code === 'EAGAIN') Atomics.wait(pause, 0, 0, 5); else if (e.code === 'EOF') over = true; else throw e; }
  }
}
function write(b) { for (let at = 0; at < b.length;) { try { at += fs.writeSync(1, b, at); } catch (e) { if (e.code !== 'EAGAIN') throw e; Atomics.wait(pause, 0, 0, 5); } } }
const u32 = (at, x) => view().setUint32(at, x, true), u64 = (at, x) => view().setBigUint64(at, x, true);
const none = (count, size) => { u32(count, 0); u32(size, 0); return OK; };

const wasi = {
  args_sizes_get: none, args_get: () => OK, environ_sizes_get: none, environ_get: () => OK, sched_yield: () => OK,
  clock_time_get(id, _, out) { u64(out, id === 0 ? BigInt(Date.now()) * 1_000_000n : process.hrtime.bigint()); return OK; },
  random_get(at, n) { randomFillSync(bytes(at, n)); return OK; },
  proc_exit(code) { process.exit(code); },
  fd_prestat_get(fd, out) { if (fd !== 3) return BADF; u32(out, 0); u32(out + 4, 1); return OK; },
  fd_prestat_dir_name(fd, at) { bytes(at, 1)[0] = 47; return OK; },
  fd_fdstat_get(fd, out) { bytes(out, 24).fill(0); view().setUint8(out, fd < 3 ? 2 : fd === 3 ? 3 : 4); u64(out + 8, 0xffffffffn); u64(out + 16, 0xffffffffn); return OK; },
  fd_filestat_get(fd, out) { const f = files.get(fd); if (!f) return BADF; bytes(out, 64).fill(0); view().setUint8(out + 16, 4); u64(out + 32, BigInt(f.data.length)); return OK; },
  fd_seek(fd, by, from, out) { const f = files.get(fd); if (!f) return BADF; const to = Number(by) + (from === 0 ? 0 : from === 1 ? f.at : f.data.length); if (to < 0) return INVAL; f.at = to; u64(out, BigInt(to)); return OK; },
  fd_tell(fd, out) { const f = files.get(fd); if (!f) return BADF; u64(out, BigInt(f.at)); return OK; },
  fd_read(fd, iov, n, out) {
    const f = files.get(fd); if (fd !== 0 && !f) return BADF; let sum = 0;
    for (const [at, len] of vectors(iov, n)) {
      if (!len) continue;
      if (fd === 0) { if (sum && !input.length) break; more(); }
      const from = f ? f.data.subarray(f.at, f.at + len) : input.subarray(0, len);
      bytes(at, from.length).set(from); sum += from.length;
      if (f) f.at += from.length; else input = input.subarray(from.length);
      if (from.length < len) break;
    }
    u32(out, sum); return OK;
  },
  fd_write(fd, iov, n, out) { if (fd !== 1 && fd !== 2) return BADF; const b = Buffer.concat(vectors(iov, n).map(([at, len]) => bytes(at, len))); if (fd === 1) write(b); u32(out, b.length); return OK; },
  fd_close: (fd) => (files.delete(fd) ? OK : BADF),
  path_open(dir, _f, at, len, _o, _r, _i, _d, out) {
    const name = `/${Buffer.from(bytes(at, len)).toString('utf8')}`;
    if (dir !== 3 || !/^\/[^\0]*\/\d{1,12}\.bin$/.test(name) || /(^|\/)\.\.?(\/|$)/.test(name)) return NOENT;
    let data; try { data = fs.readFileSync(name); } catch { return NOENT; }
    files.set(next, { data, at: 0 }); u32(out, next++); return OK;
  },
};
const { instance } = await WebAssembly.instantiate(wasm, { wasi_snapshot_preview1: new Proxy(wasi, { get: (o, k) => o[k] ?? (() => 52), has: () => true }) });
memory = instance.exports.memory;
instance.exports._start();
