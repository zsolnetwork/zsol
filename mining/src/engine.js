// Runs the test process: the validators' engine in a process of its own, with limits on memory, time and priority and with none of our
// settings in its environment. It is started again after a crash or a timeout. One request at a time.
// The engine is a WebAssembly file that verifier-host.mjs runs, or a native program if MINING_VERIFIER names one.
import { spawn } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { createInterface } from 'node:readline';

// why is 'start' when the process did not get as far as the request; then the request is not to blame.
export class EngineDied extends Error { constructor(why, detail = '') { super(detail ? `${why}: ${detail}` : why); this.why = why; } }
export class EngineBusy extends Error {}

const HOST = path.join(import.meta.dirname, 'verifier-host.mjs'); const BATCH = 50;
const has = (name) => (process.env.PATH || '').split(':').some((d) => { try { fs.accessSync(path.join(d, name), fs.constants.X_OK); return true; } catch { return false; } });
// Node reserves far more address space than it uses, so there the limit is on data. The file itself has a ceiling of 1.5 GB as well.
export function command(c, limits = has('prlimit')) {
  const wasm = c.verifier.endsWith('.wasm');
  const program = wasm ? [process.execPath, '--max-old-space-size=256', HOST, c.verifier, fs.readFileSync(c.verifier.replace(/\.wasm$/, '.sha256'), 'utf8').trim()] : [c.verifier];
  return limits ? ['prlimit', `--${wasm ? 'data' : 'as'}=${c.memoryMb * 1048576}`, '--core=0', '--nofile=64', '--fsize=0', ...program] : program;
}

export class Engine {
  constructor(config) { this.c = config; this.files = []; this.line = Promise.resolve(); this.waiting = 0; this.child = null; this.wanted = null; }

  #start() {
    const c = this.c;
    let run; try { run = command(c); } catch { return Promise.reject(new EngineDied('start')); }
    const child = spawn(run[0], run.slice(1), { stdio: ['pipe', 'pipe', 'ignore'], env: { PATH: process.env.PATH, RAYON_NUM_THREADS: '1' }, cwd: '/' });
    this.child = child; try { if (child.pid) os.setPriority(child.pid, 15); } catch { /* it runs at normal priority then */ }
    const gone = (why) => { if (this.child === child) this.child = null; const w = child.wanted; child.wanted = null; if (w) { clearTimeout(w.timer); w.no(new EngineDied(why)); } };
    child.on('error', () => gone('start')); child.stdin.on('error', () => {});
    child.on('exit', (code, signal) => gone(child.why || signal || `exit ${code}`));
    createInterface({ input: child.stdout }).on('line', (l) => { const w = child.wanted; if (!w) return; child.wanted = null; clearTimeout(w.timer); try { w.yes(JSON.parse(l)); } catch { w.no(new EngineDied('answer')); } });
    return this.#answer(child, c.startSeconds).then(async (r) => { this.circuits = r.circuits; for (let i = 0; i < this.files.length; i += BATCH) await this.#ask(child, { cmd: 'load', files: this.files.slice(i, i + BATCH) }, c.startSeconds); return child; });
  }
  #answer(child, seconds) { return new Promise((yes, no) => { child.wanted = { yes, no, timer: setTimeout(() => { child.why = 'timeout'; child.kill('SIGKILL'); }, seconds * 1000) }; }); }
  #ask(child, request, seconds) { const a = this.#answer(child, seconds); child.stdin.write(`${JSON.stringify(request)}\n`); return a; }

  // Requests wait in line. The wait does not count towards the time limit.
  run(request, seconds = this.c.testSeconds) {
    if (this.waiting >= this.c.queue) return Promise.reject(new EngineBusy('busy'));
    this.waiting++;
    const job = this.line.then(async () => {
      const child = this.child || await (this.starting ??= this.#start().catch((e) => { this.stop(); throw new EngineDied('start', e.why); }).finally(() => { this.starting = null; }));
      return this.#ask(child, request, seconds);
    }).finally(() => { this.waiting--; });
    this.line = job.catch(() => {});
    return job;
  }
  // Blocks that follow the loaded ones, or with `fresh` another chain in their place.
  async load(files, fresh = false) {
    const r = await this.run({ cmd: 'load', files, fresh }, this.c.startSeconds * Math.max(1, Math.ceil(files.length / BATCH)));
    if (r.error) throw new Error(r.error);
    this.files = fresh ? [...files] : [...this.files, ...files];
    return r;
  }
  stop() { const c = this.child; this.child = null; c?.kill('SIGKILL'); }
}
