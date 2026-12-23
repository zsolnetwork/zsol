// The whole path with the real engine: site, connector, a client from the MCP SDK, real verdicts, page. Uses the reference blocks.
import test, { after, before } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import { Client } from '@modelcontextprotocol/sdk/client/index.js';
import { StreamableHTTPClientTransport } from '@modelcontextprotocol/sdk/client/streamableHttp.js';
import * as T from '../../web/client/tx.js';
import { conf, person } from './help.js';

const c = conf({ daemonUrl: 'http://127.0.0.1:1', nodeRpcUrl: 'http://127.0.0.1:1', testsPerDay: 60 }); const skip = fs.existsSync(c.verifier) ? false : 'the test process is not built';
let srv; let base; let mining; let ai; let me; const texts = [];
const until = async (f, ms = 240_000) => { const t = Date.now(); while (!(await f())) { if (Date.now() - t > ms) throw new Error('timed out'); await new Promise((r) => { setTimeout(r, 300); }); } };
const post = (p, b, cookie = '') => fetch(base + p, { method: 'POST', headers: { 'content-type': 'application/json', cookie }, body: JSON.stringify(b) });
async function signIn(who) {
  const n = await (await post('/api/mining/nonce', { wallet: who.address })).json(); const { signature } = await T.signTransaction(T.utf8(n.message), who.secret);
  const r = await post('/api/mining/signin', { wallet: who.address, nonce: n.nonce, signature: Buffer.from(T.b58decode(signature)).toString('base64') }); assert.equal(r.status, 200, await r.clone().text()); return r.headers.get('set-cookie').split(';')[0];
}
const call = async (name, args = {}) => { const r = await ai.callTool({ name, arguments: args }); const t = r.content[0].text; texts.push(t); let v; try { v = JSON.parse(t); } catch { v = t; } return { error: r.isError, v, t }; };
const attack = async (changes, reseal = true, who = me) => { const ch = await call('get_challenge', { wallet: who.address }); assert.ok(!ch.error, ch.t); return (await call('submit_test', { wallet: who.address, challenge: ch.v.challenge, changes, reseal })).v; };

before(async () => {
  if (skip) return;
  const { config: site } = await import('../../web/src/config.js'); site.siteUrl = ''; const { createMining } = await import('../src/index.js'); const { createApp } = await import('../../web/server.js');
  mining = await createMining(c); srv = (await createApp({ mining })).listen(0, '127.0.0.1'); await new Promise((r) => { srv.once('listening', r); }); base = `http://127.0.0.1:${srv.address().port}`; mining.run();
  ai = new Client({ name: 'claude-ai', version: '1' }); await ai.connect(new StreamableHTTPClientTransport(new URL(`${base}/mcp`))); me = await person(); await until(() => mining.blocks.heights.length > 0);
  // every challenge below is for one known block with two payments, so that verdicts are the same on every run
  mining.blocks.heights = [mining.blocks.heights.find((h) => mining.blocks.about.get(h).txs.length > 1)];
});
after(async () => { await ai?.close(); srv?.close(); srv?.closeAllConnections(); await mining?.stop(); });

test('the connector lists four tools and is plain about cost and reward', { skip }, async () => {
  assert.deepEqual((await ai.listTools()).tools.map((t) => t.name).sort(), ['get_challenge', 'how_it_works', 'my_mining', 'submit_test']);
  const { t } = await call('how_it_works'); for (const w of ['your own AI plan', 'No token reward is set', 'real accepted block']) assert.ok(t.includes(w), w);
  const x = await call('get_challenge', { wallet: me.address }); assert.ok(x.error && /has not signed in/.test(x.t)); await signIn(me);
});

test('real verdicts for many kinds of change', { skip, timeout: 240_000 }, async () => {
  const others = mining.blocks.about; const h = mining.blocks.heights[0]; const prev = [...others.keys()].find((x) => x !== h); const dest = '11'.repeat(32);
  const cases = [
    ['header height', [{ op: 'set', path: 'header.height', value: { add: 1 } }], true, 'K0.link'],
    ['an old state', [{ op: 'set', path: 'header.anchor', value: { copy: 'header.prev' } }], true, 'K0.anchor'],
    ['fee changed, header left alone', [{ op: 'set', path: 'txs[0].fee', value: { add: 100 } }], false, 'K0.wtx'],
    ['fee changed', [{ op: 'set', path: 'txs[0].fee', value: { add: 100 } }], true, 'K1.check'],
    ['same payment twice', [{ op: 'copy_tx', from_height: h, tx: 0 }], true, /^K(4|0\.distinct)/],
    ['whole block again', [{ op: 'replay' }], true, /^(K4|mints)/],
    ['proof of another block', [{ op: 'swap_proof', from_height: prev }], true, /^K1\.(check|object)/],
    ['one bit of the proof', [{ op: 'set', path: 'stamps[0].proof', value: { flip_bit: 90_000 } }], true, /^K1\.(check|object)/],
    ['proof cut short', [{ op: 'cut_proof', bytes: 32 }], true, /^K1\.(check|object)/],
    ['proof taken away', [{ op: 'remove', path: 'stamps[0]' }], true, 'K1.covered'],
    ['one payment dropped, proof kept', [{ op: 'remove', path: 'txs[0]' }], true, /^K1\.(check|object)/],
    ['pay out of nothing', [{ op: 'add_out', tx: 0, dest, lamports: 5_000_000_000 }], true, /^(K6|out|fee)/],
    ['spend mark swapped', [{ op: 'swap', path: 'txs[0].pairs[0].a', with: 'txs[1].pairs[0].a' }], true, /^K1\.check/],
    ['time limit moved off its step', [{ op: 'set', path: 'txs[0].x', value: { add: 1 } }], true, 'K3.step'],
    ['another chain name', [{ op: 'set', path: 'txs[0].branch', value: { add: 1 } }], true, 'K3.branch'],
    ['proof for a newer state', [{ op: 'set', path: 'stamps[0].h', value: { add: 5 } }], true, /^K2/],
    ['note for the receiver changed', [{ op: 'set', path: 'txs[0].slots[0].ct', value: { flip_bit: 7 } }], true, 'K1.check'],
    ['the block again, without its deposits', [{ op: 'replay' }, { op: 'remove', path: 'mints[0]' }, { op: 'remove', path: 'mints[0]' }], true, /^K4/],
    ['a payout that the balance covers', [{ op: 'set', path: 'txs[0].vbal', value: { add: 3_000_000 } }, { op: 'add_out', tx: 0, dest, lamports: 890_880 }], true, 'K1.check'],
  ];
  const rules = new Set(); let counted = 0;
  for (const [name, changes, reseal, want] of cases) { const r = await attack(changes, reseal); assert.ok(r.rule, `${name}: ${JSON.stringify(r)}`); console.log(`${name}: ${r.rule} (${r.reached})${r.counted ? ` inscription ${r.inscription.n}` : ` not counted: ${r.why.slice(0, 60)}`}`); assert.match(r.rule, want instanceof RegExp ? want : new RegExp(`^${want.replace('.', '\\.')}$`), name); rules.add(r.rule); if (r.counted) { counted++; assert.deepEqual(Object.keys(r.inscription), ['p', 'op', 'n', 'rule', 'hash']); assert.equal(r.inscription.p, c.tick); } }
  assert.ok(rules.size >= 10, [...rules].join()); assert.ok(counted >= 14, String(counted)); const kept = await mining.store.find('tests'); assert.ok(kept.every((t) => t.app === 'Claude' && t.appName === 'claude-ai'), 'the name from the first call reaches every inscription');
});

test('repeats, no change and lawful changes earn nothing', { skip }, async () => {
  const n = await mining.store.count('tests'); const again = await attack([{ op: 'set', path: 'txs[0].fee', value: { add: 101 } }]); assert.equal(again.counted, false); assert.match(again.why, /already done/);
  const two = await person(); await signIn(two); assert.equal((await attack([{ op: 'cut_proof', bytes: 32 }], true, two)).counted, false);
  assert.match(await attack([{ op: 'set', path: 'txs[0].fee', value: { add: 0 } }]), /leave the block as it was/); assert.match(await attack([{ op: 'swap', path: 'txs[0]', with: 'txs[1]' }]), /stayed valid, and rightly so/);
  assert.match(await attack([{ op: 'set', path: 'txs[9].fee', value: 1 }]), /no field/); assert.equal(await mining.store.count('tests'), n); assert.equal(await mining.store.count('findings'), 0);
});

test('hostile input is refused inside the limits', { skip, timeout: 120_000 }, async () => {
  const run = (changes, reseal = true) => mining.blocks.engine.run({ cmd: 'test', height: mining.blocks.heights[0], changes, reseal }); let refused = 0; const size = mining.blocks.about.get(mining.blocks.heights[0]).bytes;
  for (let i = 0; i < 300; i++) { const at = i < 60 ? i : Math.floor(Math.random() * (size - 8)); const hex = Buffer.from(Array.from({ length: 1 + (i % 8) }, () => Math.floor(Math.random() * 256))).toString('hex'); const r = await run([{ op: 'raw', offset: at, hex }], false); if (r.error) continue; assert.ok(!r.accepted || r.lawful, JSON.stringify([at, hex, r])); assert.notEqual(r.rule, 'panic', `${at} ${hex}`); refused++; }
  for (let i = 0; i < 200; i++) { const r = await run([{ op: 'set', path: 'stamps[0].proof', value: { flip_bit: Math.floor(Math.random() * 8 * 60_000) } }]); assert.equal(r.accepted, false, JSON.stringify(r)); assert.notEqual(r.rule, 'panic'); refused++; }
  console.log(`${refused} random changes refused, none accepted`);
  assert.match((await run([{ op: 'raw', offset: 1e15, hex: 'ff' }])).error, /outside/); assert.match((await run([{ op: 'set', path: `txs[${'9'.repeat(60)}].fee`, value: 1 }])).error, /not valid|no field/);
});

test('after the test process is killed the next test works', { skip, timeout: 120_000 }, async () => { mining.blocks.engine.child.kill('SIGKILL'); const r = await attack([{ op: 'set', path: 'txs[1].slots[0].mem', value: { flip_bit: 3 } }]); assert.equal(r.rule, 'K1.check'); assert.ok(r.counted); assert.equal(await mining.store.count('findings'), 0); });

test('the page, the board and the account', { skip }, async () => {
  const got = await fetch(`${base}/mine`); assert.equal(got.status, 200); const p = await got.text(); const n = await mining.store.count('tests'); for (const w of [`${base}/mcp`, 'K1.check', '<a href="/mine"']) assert.ok(p.includes(w), w);
  const seen = p.replace(/<(script|style|pre|code|svg)[\s\S]*?<\/\1>/g, ' ').replace(/<(\w+)[^>]*class="[^"]*mono[^"]*"[^>]*>[\s\S]*?<\/\1>/g, ' ').replace(/<head>[\s\S]*?<title>/, ' ').replace(/<[^>]+>/g, ' ').replace(/&#39;/g, "'");
  assert.ok(!/[-‐‑–—]/.test(seen), seen.match(/.{30}[-‐‑–—].{30}/s)?.[0]); assert.ok(!/\b(server|indexer|daemon|backend|soon|loading|tba|audited|partner|reward)\b/i.test(seen));
  const s = await (await fetch(`${base}/api/mining/status`)).json(); assert.equal(s.inscriptions, n); assert.equal(s.rewards, null);
  const b = await (await fetch(`${base}/api/mining/board?wallet=${me.address}`)).json(); assert.ok(b.inscriptions.every((t) => t.wallet === me.address)); assert.equal((await fetch(`${base}/api/mining/board?wallet=x`)).status, 400);
  const cookie = await signIn(me); const mine = await (await fetch(`${base}/api/mining/me`, { headers: { cookie } })).json(); assert.equal(mine.total, n); assert.equal(mine.open, undefined); assert.equal((await post('/api/mining/claim', {}, cookie)).status, 400); assert.equal((await post('/api/mining/claim', {})).status, 400);
  assert.match((await call('my_mining', { wallet: me.address })).t, /No token reward is set/);
});
