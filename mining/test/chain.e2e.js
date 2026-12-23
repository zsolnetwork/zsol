// Follows a live engine: shieldd in local mode makes blocks with real payments, and mining moves from the reference blocks to them.
import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import { randomBytes } from 'node:crypto';
import { conf, tmp } from './help.js';
import { Blocks } from '../src/blocks.js';
const port = 24_300; const u = `http://127.0.0.1:${port}/v1`; const p = spawn('nice', ['-n', '10', process.env.SHIELDD || new URL('../../pool/target/release/shieldd', import.meta.url).pathname, '--mode', 'local', '--port', String(port), '--data', tmp()], { stdio: 'ignore' }); process.on('exit', () => p.kill('SIGKILL'));
const until = async (f, w) => { const t = Date.now(); for (;;) { const v = await f().catch(() => null); if (v) return v; if (Date.now() - t > 120_000) throw new Error(`timed out: ${w}`); await new Promise((r) => { setTimeout(r, 400); }); } };
const post = async (a, b) => { const r = await (await fetch(u + a, { method: 'POST', body: JSON.stringify(b) })).json(); assert.ok(!r.error, r.error); return r; }; const head = async () => (await (await fetch(`${u}/head`)).json()).next;
await until(async () => (await fetch(`${u}/health`)).ok, 'shieldd'); const blocks = new Blocks(conf({ daemonUrl: u.slice(0, -3) })); await blocks.start(); assert.equal(blocks.source, 'reference');
const seed = randomBytes(32).toString('hex'); const a = await post('/address', { seed }); await post('/local/shield', { addressHex: a.depositHex, lamports: '3000000000' }); await until(async () => (await head()) >= 1, 'deposit');
for (let i = 1; i <= 2; i++) { await post('/send', { seed, to: a.address, lamports: '100000000', memo: '' }); await until(async () => (await head()) >= i + 1, 'payment'); await blocks.sync(); assert.equal(blocks.source, 'chain'); assert.deepEqual(blocks.heights, Array.from({ length: i }, (_, k) => k + 1)); }
const r = await blocks.engine.run({ cmd: 'test', height: 2, changes: [{ op: 'copy_tx', from_height: 1, tx: 0 }], reseal: true }); assert.match(r.rule, /^K/); console.log('chain blocks', blocks.heights, 'an old payment put in again:', r.rule); blocks.stop(); console.log('chain e2e ok'); process.exit(0);
