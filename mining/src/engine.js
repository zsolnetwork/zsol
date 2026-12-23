// Runs the test process: the validators' engine in a process of its own, with limits on memory, time and priority and with none of our
// settings in its environment. It is started again after a crash or a timeout. One request at a time.
import { spawn } from 'node:child_process';
import { createInterface } from 'node:readline';

export class EngineDied extends Error { constructor(why) { super(why); this.why = why; } }
export class EngineBusy extends Error {}

export class Engine {
  constructor(config) { this.c = config; this.files = []; this.line = Promise.resolve(); this.waiting = 0; this.child = null; this.wanted = null; }

  #start() {
    const c = this.c;
    const limits = [`--as=${c.memoryMb * 1048576}`, '--core=0', '--nofile=64', '--fsize=0'];
    const child = spawn('prlimit', [...limits, 'nice', '-n', '15', c.verifier], { stdio: ['pipe', 'pipe', 'ignore'], env: { PATH: process.env.PATH, RAYON_NUM_THREADS: '1' }, cwd: '/' });
    this.child = child;
    const gone = (why) => { if (this.child === child) this.child = null; const w = child.wanted; child.wanted = null; if (w) { clearTimeout(w.timer); w.no(new EngineDied(why)); } };
    child.on('error', () => gone('start')); child.stdin.on('error', () => {});
    child.on('exit', (code, signal) => gone(child.why || signal || `exit ${code}`));
    createInterface({ input: child.stdout }).on('line', (l) => { const w = child.wanted; if (!w) return; child.wanted = null; clearTimeout(w.timer); try { w.yes(JSON.parse(l)); } catch { w.no(new EngineDied('answer')); } });
    return this.#answer(child, c.startSeconds).then(async (r) => { this.circuits = r.circuits; if (this.files.length) await this.#ask(child, { cmd: 'load', files: this.files }, c.startSeconds); return child; });
  }
  #answer(child, seconds) { return new Promise((yes, no) => { child.wanted = { yes, no, timer: setTimeout(() => { child.why = 'timeout'; child.kill('SIGKILL'); }, seconds * 1000) }; }); }
  #ask(child, request, seconds) { const a = this.#answer(child, seconds); child.stdin.write(`${JSON.stringify(request)}\n`); return a; }

  // Requests wait in line. The wait does not count towards the time limit.
  run(request, seconds = this.c.testSeconds) {
    if (this.waiting >= this.c.queue) return Promise.reject(new EngineBusy('busy'));
    this.waiting++;
    const job = this.line.then(async () => {
      const child = this.child || await (this.starting ??= this.#start().finally(() => { this.starting = null; }));
      return this.#ask(child, request, seconds);
    }).finally(() => { this.waiting--; });
    this.line = job.catch(() => {});
    return job;
  }
  async load(files) {
    const r = await this.run({ cmd: 'load', files }, this.c.startSeconds);
    if (r.error) throw new Error(r.error);
    this.files.push(...files);
    return r;
  }
  stop() { const c = this.child; this.child = null; c?.kill('SIGKILL'); }
}
