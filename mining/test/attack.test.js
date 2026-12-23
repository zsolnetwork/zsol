// Against the running service: invented accounts, races, borrowed sessions, floods, and what is left in storage about a person.
import test, { after, before } from 'node:test';
import assert from 'node:assert/strict';
import * as T from '../../web/client/tx.js';
import { conf, person } from './help.js';

const c = conf({ daemonUrl: 'http://127.0.0.1:1', nodeRpcUrl: 'http://127.0.0.1:1', walletsPerIpPerDay: 3, attemptsPerMinute: 5 });
const clock = { t: Date.parse('2027-01-10T10:00:00Z') }; let mining; let srv; let base; const logs = [];
before(async () => {
  for (const k of ['log', 'error']) { const o = console[k]; console[k] = (...a) => { logs.push(a.join(' ')); o(...a); }; }
  const { createMining } = await import('../src/index.js'); const { createApp } = await import('../../web/server.js');
  mining = await createMining({ ...c, now: () => clock.t }); srv = (await createApp({ mining })).listen(0, '127.0.0.1'); await new Promise((r) => { srv.once('listening', r); }); base = `http://127.0.0.1:${srv.address().port}`;
  // no test process: the verdict is made up, everything around it is real
  Object.assign(mining.blocks, { chain: 'x', source: 'reference', heights: [3], about: new Map([[3, { txs: [] }]]), engine: { run: async (r) => ({ accepted: false, rule: 'K1.check', key: r.changes[0].path, hash: r.changes[0].path, fields: [r.changes[0].path], without: [] }), stop() {} } });
});
after(async () => { srv?.close(); srv?.closeAllConnections(); await mining?.stop(); });

let ips = 0; const ip = () => `10.2.${ips >> 8}.${ips++ & 255}`;
const post = (p, b, { cookie = '', from = ip(), ...headers } = {}) => fetch(base + p, { method: 'POST', headers: { 'content-type': 'application/json', accept: 'application/json, text/event-stream', cookie, 'x-forwarded-for': from, ...headers }, body: JSON.stringify(b) });
const prove = async (who, from, nonceFrom = ip()) => { const n = await (await post('/api/mining/nonce', { wallet: who.address }, { from: nonceFrom })).json(); const { signature } = await T.signTransaction(T.utf8(n.message), who.secret); return { wallet: who.address, nonce: n.nonce, signature: Buffer.from(T.b58decode(signature)).toString('base64') }; };
const signIn = async (who, from = ip(), o = {}) => post('/api/mining/signin', await prove(who, from), { from, ...o });
const cookieOf = (r) => r.headers.get('set-cookie').split(';')[0];
const rpc = (method, params, id = 1) => ({ jsonrpc: '2.0', id, method, params });
const tool = async (name, args, from) => { const r = await post('/mcp', rpc('tools/call', { name, arguments: args }), { from }); return (await r.json()).result.content[0].text; };

test('new addresses per connection: the limit holds in a race and over one IPv6 network', async () => {
  const people = await Promise.all(Array.from({ length: 8 }, person)); const papers = await Promise.all(people.map((p) => prove(p)));
  const race = await Promise.all(papers.map((b) => post('/api/mining/signin', b, { from: '203.0.113.1' }))); assert.equal(race.filter((r) => r.status === 200).length, 3);
  let ok = 0; for (let i = 0; i < 6; i++) if ((await signIn(await person(), `2001:db8::${i + 1}`)).status === 200) ok++; assert.equal(ok, 3);
});

test('storage keeps no trace of a connection, and expired requests and sessions go', async () => {
  const who = await person(); const from = '198.51.100.7'; const r = await signIn(who, from); assert.equal(r.status, 200);
  const a = await mining.store.get('accounts', who.address); assert.deepEqual(Object.keys(a).sort(), ['at', 'id', 'owner']);
  assert.equal(await mining.store.get('keys', 'salt'), null); assert.ok(!logs.join('\n').includes(from) && !logs.join('\n').includes(who.address));
  await post('/api/mining/nonce', { wallet: who.address }); await tool('get_challenge', { wallet: who.address }); assert.ok(await mining.store.count('nonces') > 0 && await mining.store.count('challenges') > 0 && await mining.store.count('sessions') > 0);
  clock.t += 8 * 86_400_000; await mining.sweep(); for (const x of ['nonces', 'challenges', 'sessions']) assert.equal(await mining.store.count(x), 0, x); assert.ok(await mining.store.get('accounts', who.address));
});

test('a signature works once, for one address, and signing in again ends the session before', async () => {
  const [a, b] = await Promise.all([person(), person()]); const paper = await prove(a);
  assert.equal((await post('/api/mining/signin', { ...paper, wallet: b.address })).status, 400); assert.equal((await post('/api/mining/signin', paper)).status, 400, 'a failed try uses it up');
  const good = await prove(a); const first = await post('/api/mining/signin', { ...good, session: { x: '1' }, ip: 'z' }); assert.equal(first.status, 200); assert.equal((await post('/api/mining/signin', good)).status, 400);
  assert.equal((await mining.store.get('accounts', a.address)).owner, `w:${a.address}`, 'fields of the request cannot become a session');
  const old = cookieOf(first); const me = async (cookie) => (await (await fetch(`${base}/api/mining/me`, { headers: { cookie } })).json()).signedIn; assert.equal(await me(old), true);
  const next = await signIn(a, ip(), { cookie: old }); assert.equal(await me(cookieOf(next)), true); assert.equal(await me(old), false);
  for (const s of ['mining=x', 'mining=__proto__', 'mining=' + 'a'.repeat(3000)]) assert.equal(await me(s), false);
});

test('cookies cannot be read by scripts, sent by other sites, or set from a neighbouring name', async () => {
  const r = await signIn(await person(), ip(), { 'x-forwarded-proto': 'https' }); const s = r.headers.get('set-cookie');
  for (const w of ['__Host-mining=', 'HttpOnly', 'Secure', 'SameSite=Strict', 'Path=/']) assert.ok(s.includes(w), w); assert.ok(!/Domain/i.test(s));
  const planted = s.split(';')[0].replace('__Host-', ''); assert.equal((await (await fetch(`${base}/api/mining/me`, { headers: { cookie: planted, 'x-forwarded-proto': 'https' } })).json()).signedIn, false);
  const form = await fetch(`${base}/api/mining/claim`, { method: 'POST', headers: { 'content-type': 'text/plain', 'x-forwarded-for': ip() }, body: '{}' }); assert.equal(form.status, 400);
});

test('one request to the connector is a few calls at most', async () => {
  const many = (n) => Array.from({ length: n }, (_, i) => rpc('tools/call', { name: 'how_it_works', arguments: {} }, i)); const r = await post('/mcp', many(300)); assert.equal(r.status, 400); assert.equal((await post('/mcp', many(3))).status, 200);
  assert.equal((await post('/mcp', { pad: 'x'.repeat(70_000) })).status, 413);
});

test('a stranger cannot use up the tries of somebody else, and asking for blocks has a limit', async () => {
  const who = await person(); await signIn(who); const junk = () => tool('submit_test', { wallet: who.address, challenge: 'none', changes: [{ op: 'replay' }] }, '203.0.113.66');
  for (let i = 0; i < 5; i++) assert.match(await junk(), /not open/); assert.match(await junk(), /a minute/);
  const mine = '203.0.113.67'; const ch = JSON.parse(await tool('get_challenge', { wallet: who.address }, mine)); assert.equal(JSON.parse(await tool('submit_test', { wallet: who.address, challenge: ch.challenge, changes: [{ op: 'set', path: 'header.prev', value: 1 }] }, mine)).counted, true);
  let last; for (let i = 0; i < 8; i++) last = await tool('get_challenge', { wallet: who.address }, '203.0.113.68'); assert.match(last, /a minute/);
});

test('markup from an AI never becomes markup on the page', async () => {
  const X = '<img src=x onerror=alert(1)>'; const who = await person(); await signIn(who); const from = ip(); const init = await post('/mcp', rpc('initialize', { protocolVersion: '2025-06-18', capabilities: {}, clientInfo: { name: X, version: X } }), { from }); const session = init.headers.get('mcp-session-id');
  const ch = JSON.parse(await tool('get_challenge', { wallet: who.address }, from)); await post('/mcp', rpc('tools/call', { name: 'submit_test', arguments: { wallet: who.address, challenge: ch.challenge, changes: [{ op: 'set', path: X, value: X }] } }), { from, 'mcp-session-id': session });
  const [t] = await mining.store.find('tests', { wallet: who.address }); assert.ok(t && !/[<>]/.test(t.appName)); for (const p of ['/mine', `/mine?wallet=${who.address}`, `/mine?wallet=${encodeURIComponent(`"${X}`)}`, '/mine?before=<b>', '/mine?wallet[]=1&wallet[]=2']) { const r = await fetch(base + p); assert.equal(r.status, 200, p); assert.ok(!(await r.text()).includes('<img'), p); }
});

test('a claim needs the session of the address, whatever the request says', async () => {
  const who = await person(); await signIn(who); const r = await post('/api/mining/claim', { wallet: who.address }); assert.equal(r.status, 400); assert.match((await r.json()).error, /Sign in/);
  assert.ok(!JSON.stringify(await (await post('/mcp', rpc('tools/list', {}))).json()).includes('"claim"'));
});
