// What a stranger tries first: skipping the limits, markup in every field, odd input, and reading what the site gives away.
import test, { after, before } from 'node:test';
import assert from 'node:assert/strict';
import { ID, fake, seen } from './fake.js';

let up; let srv; let base; let config; const logs = [];
before(async () => {
  up = await fake();
  Object.assign(process.env, { DAEMON_URL: up.url, NODE_RPC_URL: up.url, BRIDGE_URL: up.url, SOLANA_RPC_URL: up.url, SITE_URL: 'https://zsol.network', READS_PER_MINUTE: '20', PAGES_PER_MINUTE: '40', TRUST_PROXY: '1' });
  for (const k of ['log', 'error', 'warn']) console[k] = (...a) => { logs.push(a.join(' ')); };
  ({ config } = await import('../src/config.js'));
  const { createApp } = await import('../server.js');
  srv = (await createApp()).listen(0, '127.0.0.1');
  await new Promise((r) => { srv.once('listening', r); });
  base = `http://127.0.0.1:${srv.address().port}`;
});
after(() => { srv?.close(); srv?.closeAllConnections(); up?.close(); });

let n = 0; const fresh = () => `10.1.${(n >> 8) & 255}.${n++ & 255}`;
const get = (p, ip = fresh(), headers = {}) => fetch(base + p, { headers: { 'x-forwarded-for': ip, ...headers }, redirect: 'manual' });
const post = (p, body, ip = fresh()) => fetch(base + p, { method: 'POST', headers: { 'content-type': 'application/json', 'x-forwarded-for': ip }, body: JSON.stringify(body) });
const codes = async (many, f) => (await Promise.all(Array.from({ length: many }, (_, i) => f(i).then(async (r) => { await r.arrayBuffer(); return r.status; }))));

test('one IPv6 network is one visitor, however its addresses are written', async () => {
  const got = await codes(60, (i) => get('/api/v1/stats', `2001:db8::${(i + 1).toString(16)}`));
  assert.equal(got.filter((c) => c === 200).length, 20);
  assert.equal((await get('/api/v1/stats', '2001:db8:0:0:9::1')).status, 429);
  assert.equal((await get('/api/v1/stats', '2001:db8:0:1::1')).status, 200, 'the next network is somebody else');
  await codes(20, () => get('/api/v1/stats', '203.0.113.9'));
  assert.equal((await get('/api/v1/stats', '::ffff:203.0.113.9')).status, 429);
});

test('an address made up by the visitor does not count', async () => {
  const got = await codes(40, (i) => get('/api/v1/stats', `198.51.100.${i}, 203.0.113.77`));
  assert.equal(got.filter((c) => c === 200).length, 20);
});

test('pages have a limit too', async () => {
  const got = await codes(60, (i) => get(`/block/${i}`, '203.0.113.50'));
  assert.equal(got.filter((c) => c === 429).length, 20);
});

test('every answer carries the protective headers', async () => {
  for (const p of ['/', '/wallet', '/bridge', '/docs', '/nope', '/api/health', '/assets/site.js', '/assets/site.css', '/token.json', '/%zz']) {
    const r = await get(p, fresh(), { 'x-forwarded-proto': 'https' }); const h = (k) => r.headers.get(k) || '';
    assert.match(h('content-security-policy'), /script-src 'self' 'wasm-unsafe-eval'(;|$)/, p);
    for (const part of ["default-src 'self'", "object-src 'none'", "base-uri 'none'", "frame-ancestors 'none'", "connect-src 'self'"]) assert.ok(h('content-security-policy').includes(part), `${p} ${part}`);
    assert.equal(h('referrer-policy'), 'no-referrer', p); assert.equal(h('x-content-type-options'), 'nosniff', p); assert.equal(h('x-frame-options'), 'DENY', p);
    assert.match(h('strict-transport-security'), /max-age=\d{8}/, p); assert.match(h('permissions-policy'), /camera=\(\)/, p); assert.equal(h('x-powered-by'), '', p);
    assert.match(h('cross-origin-opener-policy'), /^same-origin/, p);
  }
  // the pages where a proof can be made are isolated, and so are the files they load
  for (const p of ['/', '/wallet', '/assets/wallet.js']) { const r = await get(p); assert.equal(r.headers.get('cross-origin-opener-policy'), 'same-origin', p); assert.equal(r.headers.get('cross-origin-embedder-policy'), 'require-corp', p); }
  assert.equal((await get('/assets/wallet.js')).headers.get('cross-origin-resource-policy'), 'same-origin');
  for (const p of ['/token.json', '/token.png']) assert.equal((await get(p)).headers.get('cross-origin-resource-policy'), 'cross-origin', p);
  assert.equal((await get('/')).headers.get('strict-transport-security'), null, 'not over plain http');
});

test('markup in any field stays text', async () => {
  const X = '"><img src=x onerror=alert(1)>\'</script><script>alert(2)</script>'; const q = encodeURIComponent(X);
  up.poison(X);
  try {
    for (const p of [`/find?q=${q}`, `/${q}`, `/block/${q}`, `/tx/${q}`, `/explorer?from=${q}`, `/explorer?from[__proto__][x]=${q}`, '/', '/explorer', '/block/7', `/tx/${ID}`, '/bridge', '/node', '/research']) {
      const r = await get(p); const h = await r.text();
      assert.ok(!/<img src=x|<script>alert/.test(h), `${p}: ${h.match(/.{40}<img src=x.{20}/s)?.[0]}`);
      assert.ok(!r.headers.get('location')?.includes('<'), p);
    }
  } finally { up.poison(null); }
  assert.equal({}.x, undefined);
});

test('no redirect leaves the site, and paths cannot climb', async () => {
  for (const p of ['/find?q=//evil.example', '/find?q=https://evil.example', '/find?q=/%5Cevil.example']) assert.equal((await get(p)).headers.get('location'), null, p);
  for (const p of ['/assets/..%2f..%2fpackage.json', '/assets/__proto__', '/assets/constructor', '/assets/site.js.map', '/assets/%2e%2e%2f.env', '/.env', '/package.json', '/api/v1/tx/..%2fbalance', '/api/bridge/transfer/..%2fhealth']) assert.equal((await get(p)).status, 404, p);
});

test('the browser files hold no source map, no local path and no address of our parts', async () => {
  const todo = ['landing', 'inner', 'explorer', 'wallet', 'bridge', 'mine', 'site'].map((x) => `${x}.js`); const had = new Set();
  while (todo.length) {
    const f = todo.pop(); if (had.has(f)) continue; had.add(f);
    const t = await (await get(`/assets/${f}`)).text();
    assert.ok(!/sourceMappingURL|\/home\/|node_modules|127\.0\.0\.1|api-key/i.test(t), f);
    assert.deepEqual((t.match(/https?:\/\/[\w.-]+/g) || []).filter((u) => !/www\.w3\.org|github\.com|mozilla|unpkg|jcgt|threejs|zsol|solscan\.io|phantom\.com|solflare\.com|backpack\.app/.test(u)), [], f);
    for (const [, m] of t.matchAll(/["']\.\/([\w.-]+\.js)["']/g)) todo.push(m);
  }
});

test('the relays pass a short list of calls, one at a time, and nothing large', async () => {
  const A = 'So11111111111111111111111111111111111111112';
  for (const m of ['getProgramAccounts', 'getAccountInfo', 'getBalance', 'getTransaction', 'constructor', '__proto__']) assert.equal((await post('/api/solana', { method: m, params: [A] })).status, 400, m);
  for (const m of ['getLatestBlockhash', 'getSignatureStatuses', 'sendTransaction']) assert.equal((await post('/api/solana', { method: m, params: [] })).status, 200, m);
  for (const m of ['getProgramAccounts', 'requestAirdrop', 'getBlock', 'getSupply']) assert.equal((await post('/api/rpc', { method: m, params: [A] })).status, 400, m);
  assert.equal((await post('/api/rpc', { method: 'getMultipleAccounts', params: [Array(100).fill(A)] })).status, 400);
  assert.equal((await post('/api/rpc', { method: 'getMultipleAccounts', params: [Array(5).fill(A)] })).status, 200);
  assert.equal((await post('/api/rpc', [{ method: 'getSlot' }, { method: 'getSlot' }])).status, 400);
  const from = '203.0.113.90'; assert.equal((await codes(12, () => post('/api/rpc', { method: 'getTransaction', params: ['x'] }, from))).filter((c) => c === 200).length, 5, 'costly calls run out sooner');
  seen.length = 0; await post('/api/rpc', { method: 'getSlot', id: { a: 'x'.repeat(5000) }, params: [], extra: 1 });
  assert.deepEqual(Object.keys(seen.at(-1).body).sort(), ['id', 'jsonrpc', 'method', 'params']); assert.equal(seen.at(-1).body.id, 1);
  assert.equal((await post('/api/rpc', { method: 'getSlot', pad: 'x'.repeat(30_000) })).status, 413);
});

test('nothing about a visitor is passed on or logged', async () => {
  seen.length = 0; logs.length = 0; const ip = '198.51.100.200';
  await get(`/tx/${ID}`, ip, { 'user-agent': 'Spy/1', cookie: 'a=b' }); await post('/api/rpc', { method: 'getBalance', params: ['So11111111111111111111111111111111111111112'] }, ip);
  up.poison('boom'); await get('/api/bridge', ip); up.poison(null);
  assert.ok(seen.length > 0); for (const s of seen) { const t = JSON.stringify(s.headers); assert.ok(!t.includes(ip) && !t.includes('Spy') && !t.includes('a=b'), t); }
  assert.equal(logs.join('\n'), '');
});

test('health says up or down and nothing else', async () => {
  const h = await (await get('/api/health')).json();
  assert.deepEqual(Object.keys(h).sort(), ['bridge', 'chain', 'name', 'ok', 'payments', 'time']);
  assert.equal(config.trustProxy, 1);
});

test('behind Railway the address comes from its own header, and only when it is one', async () => {
  const { group, visitor } = await import('../src/visitor.js'); const req = (h) => ({ ip: '100.64.0.2', headers: { 'x-real-ip': h } });
  assert.equal(visitor(req('9.9.9.9')), '100.64.0.2'); config.railway = true;
  try { assert.equal(visitor(req('9.9.9.9')), '9.9.9.9'); for (const x of ['junk', undefined, ['1.1.1.1'], '1.1.1.1, 2.2.2.2']) assert.equal(visitor(req(x)), '100.64.0.2'); } finally { config.railway = false; }
  assert.equal(group('2001:DB8::1'), '2001:db8:0:0'); assert.equal(group('2001:0db8:0000:0000:5::'), '2001:db8:0:0'); assert.equal(group('::1'), '0:0:0:0'); assert.equal(group('fe80::1%eth0'), 'fe80:0:0:0');
});

test('a deposit is sent by the visitor own wallet when it can', async () => {
  const { readFileSync } = await import('node:fs'); const t = readFileSync(new URL('../client/bridge.js', import.meta.url), 'utf8');
  assert.ok(t.indexOf('signAndSendTransaction({') > 0 && t.indexOf('signAndSendTransaction({') < t.indexOf("W.rpc('sendTransaction'"));
});
