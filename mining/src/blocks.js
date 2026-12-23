// Where test blocks come from: our own chain once it has private payments, and until then the reference blocks in mining/reference,
// which the same engine made on a throwaway chain. Accepted blocks are copied to disk once and never read from the live node again.
import fs from 'node:fs';
import path from 'node:path';
import { createHash } from 'node:crypto';
import { Engine } from './engine.js';

const get = async (url, ms = 4000) => { const r = await fetch(url, { signal: AbortSignal.timeout(ms) }); if (!r.ok) throw new Error(`HTTP ${r.status}`); return r; };
const idOf = (bytes) => createHash('sha256').update(bytes).digest('hex').slice(0, 16);

export class Blocks {
  constructor(config) { this.c = config; this.engine = null; this.source = null; this.chain = null; this.heights = []; this.about = new Map(); this.next = 0; }

  async #use(source, chain, files) {
    // One process for both chains: it needs a long start and much memory, so there is never a second one.
    const engine = this.engine || new Engine(this.c);
    try {
      const r = await engine.load(files, true);
      const about = new Map(); for (const h of r.ready) about.set(h, await engine.run({ cmd: 'describe', height: h }));
      Object.assign(this, { engine, source, chain, heights: r.ready, about, next: r.next });
    } catch (e) { if (!this.engine) engine.stop(); throw e; }
  }
  async start() {
    await this.sync().catch(() => {});
    if (this.engine) return;
    const names = fs.existsSync(this.c.reference) ? fs.readdirSync(this.c.reference).filter((n) => /^\d+\.bin$/.test(n)).sort((a, b) => Number.parseInt(a, 10) - Number.parseInt(b, 10)) : [];
    if (!names.length) throw new Error('there are no reference blocks');
    const files = names.map((n) => path.join(this.c.reference, n));
    await this.#use('reference', idOf(fs.readFileSync(files[0])), files);
  }
  // Follow our chain. Every block is verified again by the test process before it is used.
  async sync() {
    const base = `${this.c.daemonUrl}/v1`;
    const head = await (await get(`${base}/head`)).json();
    if (!(head.next > 0)) return;
    const first = Buffer.from(await (await get(`${base}/raw/0`)).arrayBuffer());
    const chain = idOf(first); const dir = path.join(this.c.data, 'blocks', chain);
    fs.mkdirSync(dir, { recursive: true });
    const file = (h) => path.join(dir, `${h}.bin`);
    for (let h = 0; h < head.next; h++) if (!fs.existsSync(file(h))) { const b = h ? Buffer.from(await (await get(`${base}/raw/${h}`)).arrayBuffer()) : first; fs.writeFileSync(`${file(h)}.tmp`, b); fs.renameSync(`${file(h)}.tmp`, file(h)); }
    if (this.source === 'chain' && this.chain === chain) {
      if (head.next <= this.next) return;
      const r = await this.engine.load(Array.from({ length: head.next - this.next }, (_, i) => file(this.next + i)));
      for (const h of r.ready) if (!this.about.has(h)) this.about.set(h, await this.engine.run({ cmd: 'describe', height: h }));
      for (const h of this.about.keys()) if (!r.ready.includes(h)) this.about.delete(h);
      this.heights = r.ready; this.next = r.next; return;
    }
    const stats = await (await get(`${base}/stats`)).json();
    if (stats.payments > 0) await this.#use('chain', chain, Array.from({ length: head.next }, (_, h) => file(h)));
  }
  stop() { this.engine?.stop(); }
}
