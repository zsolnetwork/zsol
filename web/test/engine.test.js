// Contract test against a real shieldd in local mode: real proofs, real blocks, the site in front.
import test, { after, before } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawn } from 'node:child_process';
import { randomBytes } from 'node:crypto';
import { fileURLToPath } from 'node:url';

const root = fileURLToPath(new URL('../../', import.meta.url));
const bin = process.env.SHIELDD || path.join(root, 'pool/target/release/shieldd');
const skip = fs.existsSync(bin) ? false : 'shieldd is not built';
const port = 18_900 + Math.floor(Math.random() * 500);
const engine = `http://127.0.0.1:${port}`;
const SOL = 1_000_000_000n;
let child; let srv; let base; let dir; let out = '';

const sleep = (ms) => new Promise((r) => { setTimeout(r, ms); });
const until = async (f, ms = 90_000) => { const t = Date.now(); for (;;) { const v = await f().catch(() => null); if (v) return v; if (Date.now() - t > ms) throw new Error(`timed out\n${out.slice(-600)}`); await sleep(400); } };
const post = async (p, b, at = `${base}/api`) => { const r = await fetch(at + p, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify(b) }); return { status: r.status, ...(await r.json()) }; };
const get = async (p) => { const r = await fetch(base + p); return { status: r.status, text: await r.text() }; };

before(async () => {
  if (skip) return;
  dir = fs.mkdtempSync(path.join(os.tmpdir(), 'shieldd-'));
  child = spawn(bin, ['--mode', 'local', '--port', String(port), '--data', dir]);
  for (const s of [child.stdout, child.stderr]) s.on('data', (d) => { out += d; });
  Object.assign(process.env, { DAEMON_URL: engine, NODE_RPC_URL: 'http://127.0.0.1:1', BRIDGE_URL: 'http://127.0.0.1:1', PROVES_PER_MINUTE: '50', READS_PER_MINUTE: '5000' });
  const { createApp } = await import('../server.js');
  srv = (await createApp()).listen(0, '127.0.0.1');
  await new Promise((r) => srv.once('listening', r));
  base = `http://127.0.0.1:${srv.address().port}`;
  await until(async () => (await fetch(`${engine}/v1/health`)).ok, 120_000);
});
after(() => { srv?.close(); srv?.closeAllConnections(); child?.kill('SIGTERM'); if (dir) fs.rmSync(dir, { recursive: true, force: true }); });

test('shield, send, receive, unshield through the site', { skip, timeout: 300_000 }, async () => {
  assert.ok((await get('/explorer')).text.includes('No private blocks yet'));
  const [alice, bob] = [0, 0].map(() => randomBytes(32).toString('hex'));
  const a = await post('/v1/address', { seed: alice });
  const b = await post('/v1/address', { seed: bob });
  assert.equal(a.depositHex.length, 134);
  assert.ok(b.address.length > 1000 && b.address !== a.address);

  assert.equal((await post('/v1/local/shield', { addressHex: a.depositHex, lamports: String(5n * SOL) }, engine)).queued, true);
  const has = (seed, want) => until(async () => { const x = await post('/v1/balance', { seed }); return BigInt(x.spendable) >= want && x; });
  const start = await has(alice, 5n * SOL);
  assert.equal(start.spendable, String(5n * SOL));

  const stats = await (await fetch(`${base}/api/v1/stats`)).json();
  const paid = await post('/v1/send', { seed: alice, to: b.address, lamports: String(2n * SOL), memo: 'for lunch' });
  assert.equal(paid.status, 200, JSON.stringify(paid));
  assert.ok(paid.proofBytes > 10_000 && paid.proofMs > 0);
  assert.equal(paid.fee, stats.fee, 'the fee shown at review is the fee charged');
  const got = await has(bob, 2n * SOL);
  assert.equal(got.spendable, String(2n * SOL));
  assert.ok(got.history.some((x) => x.kind === 'in' && x.memo === 'for lunch'));

  const tx = await until(async () => { await sleep(1100); const t = await get(`/tx/${paid.id}`); return t.status === 200 && t; });
  assert.ok(tx.text.includes(paid.id) && !tx.text.includes('for lunch') && !tx.text.includes('2 SOL'), 'the public page shows neither memo nor amount');
  const h = tx.text.match(/href="\/block\/(\d+)"/)[1];
  const page = await get(`/block/${h}`);
  assert.ok(page.status === 200 && page.text.includes(paid.id) && page.text.includes('KB'));
  const raw = await fetch(`${base}/api/v1/raw/${h}`);
  assert.ok((await raw.arrayBuffer()).byteLength > 50_000);
  assert.ok((await get('/research')).text.includes(`/tx/${paid.id}`), 'research points at a real payment');

  const dest = 'So11111111111111111111111111111111111111112';
  const gone = await post('/v1/unshield', { seed: bob, dest, lamports: String(SOL) });
  assert.equal(gone.status, 200, JSON.stringify(gone));
  assert.equal(gone.fee, stats.unshieldFee);
  const seenOut = await until(async () => { await sleep(1100); const t = await get(`/tx/${gone.id}`); return t.status === 200 && t; });
  assert.ok(seenOut.text.includes(dest) && seenOut.text.includes('1 SOL'), 'a payout is public');

  const poor = await post('/v1/send', { seed: bob, to: a.address, lamports: String(50n * SOL) });
  assert.ok(poor.status >= 400 && poor.status < 500 && /balance/.test(poor.error));
  for (const s of [alice, bob]) assert.ok(!out.includes(s), 'no key in the engine log');
});
