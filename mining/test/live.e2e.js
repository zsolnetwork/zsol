// The whole path on a local chain: shieldd makes blocks with real payments, the site follows them, an AI client connects, mines, and
// its inscription is on the board. The web process must stay quick while the test process works.   SHIELDD=... node mining/test/live.e2e.js
import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import { randomBytes } from 'node:crypto';
import { Client } from '@modelcontextprotocol/sdk/client/index.js';
import { StreamableHTTPClientTransport } from '@modelcontextprotocol/sdk/client/streamableHttp.js';
import * as T from '../../web/client/tx.js';
import { conf, person, tmp } from './help.js';

const port = 24_310, chain = `http://127.0.0.1:${port}/v1`;
const p = spawn(process.env.SHIELDD, ['--mode', 'local', '--port', String(port), '--data', tmp()], { stdio: 'ignore' }); process.on('exit', () => p.kill('SIGKILL'));
const until = async (f, what) => { const t = Date.now(); for (;;) { const v = await f().catch(() => null); if (v) return v; if (Date.now() - t > 240_000) throw new Error(`timed out: ${what}`); await new Promise((r) => { setTimeout(r, 300); }); } };
const post = async (a, b) => { const r = await (await fetch(chain + a, { method: 'POST', body: JSON.stringify(b) })).json(); assert.ok(!r.error, r.error); return r; };
const head = async () => (await (await fetch(`${chain}/head`)).json()).next;
await until(async () => (await fetch(`${chain}/health`)).ok, 'shieldd');
const seed = randomBytes(32).toString('hex'), a = await post('/address', { seed });
await post('/local/shield', { addressHex: a.depositHex, lamports: '3000000000' }); await until(async () => (await head()) >= 1, 'deposit');
await post('/send', { seed, to: a.address, lamports: '100000000', memo: '' }); await until(async () => (await head()) >= 2, 'payment');

const { config: site } = await import('../../web/src/config.js'); site.siteUrl = '';
const { createMining } = await import('../src/index.js'), { createApp } = await import('../../web/server.js');
const t0 = Date.now(), mining = await createMining(conf({ daemonUrl: chain.slice(0, -3), nodeRpcUrl: 'http://127.0.0.1:1' }));
const srv = (await createApp({ mining })).listen(0, '127.0.0.1'); await new Promise((r) => { srv.once('listening', r); });
const base = `http://127.0.0.1:${srv.address().port}`; mining.run();
let slowest = 0, asked = 0; const watch = setInterval(async () => { const t = Date.now(); await fetch(`${base}/api/mining/status`).then((r) => r.text()); slowest = Math.max(slowest, Date.now() - t); asked++; }, 1000);
await until(async () => mining.blocks.heights.length > 0, 'blocks'); assert.equal(mining.blocks.source, 'chain');
console.log(`ready on chain blocks ${mining.blocks.heights} after ${((Date.now() - t0) / 1000).toFixed(1)} s, process ${mining.blocks.engine.child.pid}`);

const me = await person(), send = (path, b) => fetch(base + path, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify(b) });
const n = await (await send('/api/mining/nonce', { wallet: me.address })).json(), { signature } = await T.signTransaction(T.utf8(n.message), me.secret);
assert.equal((await send('/api/mining/signin', { wallet: me.address, nonce: n.nonce, signature: Buffer.from(T.b58decode(signature)).toString('base64') })).status, 200);
const ai = new Client({ name: 'claude-ai', version: '1' }); await ai.connect(new StreamableHTTPClientTransport(new URL(`${base}/mcp`)));
const call = async (name, args) => { const r = await ai.callTool({ name, arguments: args }); assert.ok(!r.isError, r.content[0].text); return JSON.parse(r.content[0].text); };
const mine = async (changes) => { const c = await call('get_challenge', { wallet: me.address }), t = Date.now(), r = await call('submit_test', { wallet: me.address, challenge: c.challenge, changes, reseal: true }); console.log(`${r.rule} counted ${r.counted} in ${Date.now() - t} ms`); return r; };
const first = await mine([{ op: 'set', path: 'txs[0].fee', value: { add: 100 } }]); assert.equal(first.rule, 'K1.check'); assert.ok(first.counted);
assert.equal((await mine([{ op: 'set', path: 'txs[0].fee', value: { add: 101 } }])).counted, false);

const pid = mining.blocks.engine.child.pid; // a new block arrives: same process, new block ready
await post('/send', { seed, to: a.address, lamports: '100000000', memo: '' }); await until(async () => mining.blocks.heights.length === 2, 'the next block'); assert.equal(mining.blocks.engine.child.pid, pid);
const board = (await (await fetch(`${base}/api/mining/board`)).json()).inscriptions; console.log('board', JSON.stringify(board)); assert.equal(board.length, 1);
const page = await (await fetch(`${base}/mine?wallet=${me.address}`)).text(); assert.ok(page.includes('K1.check'), 'the page shows it');
assert.equal(await mining.store.count('findings'), 0);
clearInterval(watch); console.log(`the site answered ${asked} times meanwhile, slowest ${slowest} ms`); assert.ok(slowest < 1500);
await ai.close(); await mining.stop(); console.log('live e2e ok'); process.exit(0);
