import test, { after, before } from 'node:test';
import assert from 'node:assert/strict';
import { ID, fake, seen } from './fake.js';

const CA = '8WTsmKQaJKPBrJ1NCgXT5LFxVuvygw5LQqjEwognG7mb';
const SEED = '7f'.repeat(32);
const PAGES = ['/', '/wallet', '/explorer', '/block/7', `/tx/${ID}`, '/bridge', '/tokenomics', '/research', '/node', '/docs', '/block/99', '/nope'];
let up; let srv; let base; let config; const logs = [];

before(async () => {
  up = await fake();
  Object.assign(process.env, { DAEMON_URL: up.url, NODE_RPC_URL: up.url, BRIDGE_URL: up.url, SOLANA_RPC_URL: up.url, PROJECT_NAME: 'Testname', PROVES_PER_MINUTE: '6' });
  for (const k of ['log', 'error', 'warn', 'info']) { const o = console[k]; console[k] = (...a) => { logs.push(a.join(' ')); o(...a); }; }
  ({ config } = await import('../src/config.js'));
  const { createApp } = await import('../server.js');
  srv = (await createApp()).listen(0, '127.0.0.1');
  await new Promise((r) => srv.once('listening', r));
  base = `http://127.0.0.1:${srv.address().port}`;
});
after(() => { srv?.close(); srv?.closeAllConnections(); up?.close(); });

const text = async (p) => (await fetch(base + p)).text();
const post = (p, b) => fetch(base + p, { method: 'POST', headers: { 'content-type': 'application/json' }, body: typeof b === 'string' ? b : JSON.stringify(b) });
// What a person reads: no scripts, no code samples, no hashes or file paths.
const visible = (h) => h.replace(/<(script|style|pre|code|svg)[\s\S]*?<\/\1>/g, ' ').replace(/<(\w+)[^>]*class="[^"]*mono[^"]*"[^>]*>[\s\S]*?<\/\1>/g, ' ').replace(/<head>[\s\S]*?<title>/, ' ').replace(/(?:placeholder|aria-label)="([^"]*)"/g, '>$1<').replace(/<[^>]+>/g, ' ').replace(/&#39;/g, "'").replace(/&amp;/g, '&').replace(/\s+/g, ' ');

test('real values are in the raw HTML', async () => {
  const x = await text('/explorer');
  for (const v of ['4,321', '12.5 SOL', '/block/7', '60.4 KB', '18 ms']) assert.ok(x.includes(v), v);
  const b = await text('/block/7');
  for (const v of ['cd'.repeat(32), ID, '1.5 SOL', '0.25 SOL', '/api/v1/raw/7']) assert.ok(b.includes(v), v);
  const t = await text(`/tx/${ID}`);
  assert.ok(t.includes('11'.repeat(32)) && t.includes('/block/7'));
  const br = await text('/bridge');
  for (const v of ['42 SOL', '40 SOL', '100 SOL']) assert.ok(br.includes(v), v);
  assert.ok((await text('/')).includes('/block/7'));
  assert.ok((await text('/research')).includes(`/tx/${ID}`));
});

test('status codes, headers and the name', async () => {
  assert.equal((await fetch(`${base}/block/99`)).status, 404);
  assert.equal((await fetch(`${base}/nope`)).status, 404);
  for (const p of PAGES) {
    const r = await fetch(base + p);
    assert.equal(r.headers.get('cache-control'), 'no-store, no-transform', p);
    const h = await r.text();
    assert.ok(h.includes('Testname'), p);
    assert.ok(!/\bZSOL\b/.test(visible(h)), `${p} has the default name`);
  }
  const h = await (await fetch(`${base}/api/health`)).json();
  assert.deepEqual([h.ok, h.payments, h.chain, h.bridge], [true, true, true, true]);
});

test('copy follows the house rules', async () => {
  const { readFileSync, readdirSync } = await import('node:fs');
  const banned = /\b(server|indexer|daemon|backend|coming soon|soon|loading|tba|not deployed|formally verified|fully quantum|audited|endorsed?|partner(ed|ship)?)\b/i;
  const dash = /[-‐‑–—]/;
  for (const p of PAGES) {
    const v = visible(await text(p));
    assert.ok(!banned.test(v), `${p}: ${v.match(banned)?.[0]}`);
    assert.ok(!dash.test(v), `${p}: dash near "${v.slice(Math.max(0, v.search(dash) - 30), v.search(dash) + 30)}"`);
  }
  // Sentences written by the browser code.
  const dir = new URL('../client/', import.meta.url);
  for (const f of readdirSync(dir).filter((n) => !['scene.js', 'shapes.js'].includes(n))) {
    for (const [, s] of readFileSync(new URL(f, dir), 'utf8').replace(/\/\/.*$/gm, '').matchAll(/'([A-Z][^'\n]* [^'\n]*)'/g)) {
      assert.ok(!banned.test(s) && !dash.test(s), `${f}: ${s}`);
    }
  }
});

test('the token shows only when it is set', async () => {
  assert.ok(!/raydium|contract|Buy/i.test(visible(await text('/')) + (await text('/')).match(/raydium/g)));
  config.token = { ca: CA, symbol: 'TEST', buyUrl: `https://raydium.io/launchpad/token/?mint=${CA}` };
  try {
    const h = await text('/');
    assert.ok(h.includes('>Buy $TEST</a>') && h.includes(`data-copy="${CA}"`) && h.includes(`mint=${CA}`));
  } finally { config.token = null; }
});

test('the gateway checks, trims and forwards', async () => {
  seen.length = 0;
  const ok = await post('/api/v1/send', { seed: SEED, to: 'a'.repeat(3000), lamports: '1000', extra: 'x' });
  assert.equal(ok.status, 200);
  assert.deepEqual(Object.keys(seen.at(-1).body).sort(), ['lamports', 'seed', 'to']);
  for (const bad of [{ seed: 'zz' }, { seed: SEED, to: 'a'.repeat(3000), lamports: '-1' }, { seed: SEED, to: 'a'.repeat(3000), lamports: 5 }]) assert.equal((await post('/api/v1/send', bad)).status, 400);
  assert.equal((await post('/api/v1/unshield', { seed: SEED, dest: CA, lamports: '1' })).status, 400);
  assert.equal((await post('/api/v1/send', {})).status, 400);
  assert.equal((await post('/api/v1/send', {})).status, 429);
  assert.equal((await post('/api/rpc', { method: 'requestAirdrop', params: [] })).status, 400);
  assert.equal((await post('/api/rpc', { method: 'getSlot' })).status, 200);
  assert.equal((await fetch(`${base}/api/v1/block/..%2f..%2fx`)).status, 404);
});

test('a wallet key never reaches the log', async () => {
  await post('/api/v1/balance', { seed: SEED });
  await post('/api/v1/balance', `{"seed":"${SEED}", broken`);
  await post('/api/v1/balance', { seed: SEED, pad: 'x'.repeat(40_000) });
  assert.ok(!logs.join('\n').includes(SEED.slice(0, 16)));
});
