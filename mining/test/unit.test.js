import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import http from 'node:http';
import { createHash } from 'node:crypto';
import path from 'node:path';
import * as T from '../../web/client/tx.js';
import { FileStore } from '../src/store.js';
import { Miner, Refusal, dayOf } from '../src/miner.js';
import { People } from '../src/people.js';
import { Rewards, checkPlan, split } from '../src/rewards.js';
import { decodeLock, released } from '../src/chain.js';
import { rule } from '../src/rules.js';
import { appOf, clean, nameFrom, sessionFor } from '../src/apps.js';
import { FakeRpc, LENGTH, PART, STREAMFLOW, TOKEN, UNIT, conf, lockBytes, mintBytes, person, plan, tmp } from './help.js';

const DAY = 86_400_000; const T0 = Date.parse('2027-01-10T00:00:00Z');
// A stand-in for the test process: it answers with the rule that the change asks for.
const engine = { run: async (r) => { const c = r.changes; if (c[0].path === 'crash') { const { EngineDied } = await import('../src/engine.js'); throw new EngineDied('SIGSEGV'); } return { accepted: c[0].path === 'hole', lawful: false, rule: c[0].path === 'hole' ? null : c[0].path, hash: `h${JSON.stringify(c)}${r.reseal}`, key: c.map((x) => `set ${x.path} ${x.value}`).join(' + '), fields: c.map((x) => x.path), without: c.length > 1 ? c.map((x) => x.value) : [] }; } };
const blocks = { engine, chain: 'x', source: 'reference', heights: [3], about: new Map([[3, {}]]) };
async function setup(over = {}) {
  const c = conf(over); const clock = { t: T0 + 3600_000 }; const now = () => clock.t; const store = new FileStore(path.join(c.data, 'store'));
  const miner = new Miner({ config: c, store, blocks, now }); const join = async () => { const p = await person(); await store.insert('accounts', { id: p.address, owner: `w:${p.address}` }); return p; };
  let v = 0; const mine = async (w, path = 'K1.check', value = ++v) => { const ch = await miner.challenge(w); return miner.submit(w, ch.id, [{ op: 'set', path, value }], true); };
  return { c, clock, now, store, miner, join, mine };
}

test('files: inserts never overwrite, unique fields hold, and a line cut by a crash is dropped', async () => {
  const dir = tmp(); let s = new FileStore(dir);
  assert.equal(await s.insert('tests', { id: 't1', n: 1, key: 'a', hash: 'x', slot: 's' }), null);
  assert.equal(await s.insert('tests', { id: 't1', n: 9, key: 'z' }), 'id');
  assert.equal(await s.insert('tests', { id: 't2', n: 2, key: 'a', hash: 'y', slot: 'q' }), 'key');
  assert.equal(await s.insert('tests', { id: 't2', n: 2, key: 'b', hash: 'x', slot: 'q' }), 'hash');
  await s.insert('keys', { id: 'memo', secret: 'first' }); assert.equal(await s.insert('keys', { id: 'memo', secret: 'second' }), 'id');
  await s.close(); fs.appendFileSync(path.join(dir, 'tests.jsonl'), '{"id":"t3","n":3,"ke');
  s = new FileStore(dir); assert.equal(await s.count('tests'), 1); assert.equal((await s.get('keys', 'memo')).secret, 'first');
  assert.equal(await s.insert('tests', { id: 't3', n: 3, key: 'c', hash: 'w', slot: 'r' }), null); await s.close();
  s = new FileStore(dir); assert.equal(await s.count('tests'), 2);
});

test('the same test counts once for everyone, and a day has a limit', async () => {
  const { miner, join, mine, clock, store } = await setup({ testsPerDay: 3 }); const [a, b] = [await join(), await join()];
  assert.equal((await mine(a.address, 'K1.check', 'same')).inscription.n, 1);
  const again = await mine(b.address, 'K1.check', 'same'); assert.equal(again.counted, false); assert.match(again.why, /already/);
  // at the same moment: one of two equal tests counts, and the daily limit holds
  const ch = await Promise.all(Array.from({ length: 6 }, () => miner.challenge(a.address)));
  const twin = await Promise.all(ch.map((x, i) => miner.submit(a.address, x.id, [{ op: 'set', path: 'K1.check', value: `v${Math.floor(i / 2)}` }], true).catch((e) => e)));
  assert.equal(twin.filter((r) => r.counted).length, 2); assert.equal(await store.count('tests', { account: `w:${a.address}` }), 3);
  await assert.rejects(miner.challenge(a.address), /tests of today are done/); clock.t += DAY; assert.ok((await mine(a.address)).counted);
  assert.deepEqual((await store.find('tests', {}, { sort: 'n', dir: 1 })).map((t) => t.n), [1, 2, 3, 4]);
});

test('difficulty rises, and a change that does nothing earns nothing', async () => {
  const { miner, join, mine } = await setup({}); const a = await join();
  const shallow = await mine(a.address, 'bytes.trailing'); assert.equal(shallow.counted, false);
  assert.ok((await mine(a.address, 'K0.link')).counted);
  miner.epoch = async () => ({ index: 4, rank: 4, combined: 3, text: 'x' });
  assert.equal((await mine(a.address, 'K4.tg0')).counted, false); assert.ok((await mine(a.address, 'K1.check')).counted);
  const two = async (without) => { const ch = await miner.challenge(a.address); return miner.submit(a.address, ch.id, without.map((value) => ({ op: 'set', path: 'K4.tg0', value })), true); };
  assert.equal((await two(['K4.tg0', 'K3.late'])).counted, false); assert.ok((await two(['K3.late', 'K0.link'])).counted);
});

test('a changed block that is accepted, or that stops the engine, pauses mining until a person has looked', async () => {
  for (const kind of ['hole', 'crash']) {
    const { miner, join, mine, store, c } = await setup(); const a = await join(); const ch = await miner.challenge(a.address);
    const out = await miner.submit(a.address, ch.id, [{ op: 'set', path: kind, value: 1 }], true).catch((e) => e); assert.ok(out.finding || out instanceof Refusal);
    assert.equal(await store.count('tests'), 0); await assert.rejects(mine(a.address), /paused/);
    c.reviewed = (await store.find('findings'))[0].id; assert.ok((await mine(a.address)).counted);
  }
});

test('challenges belong to one address and run out', async () => {
  const { miner, join, clock } = await setup(); const [a, b] = [await join(), await join()]; const ch = await miner.challenge(a.address); const go = (w, id = ch.id) => miner.submit(w, id, [{ op: 'set', path: 'K1.check', value: 1 }], true);
  await assert.rejects(go(b.address), /not open/); clock.t += 31 * 60_000; await assert.rejects(go(a.address), /not open/); await assert.rejects(miner.challenge((await person()).address), /not signed in/);
});

test('signing in: right wallet only, one use, limits per connection, one wallet per X account', async () => {
  const { c, store, now } = await setup({ walletsPerIpPerDay: 2 }); const p = new People({ config: c, store, now });
  const sign = async (who, n, session, from = '1.1.1.1') => { const { signature } = await T.signTransaction(T.utf8(n.message), who.secret); return p.signIn({ wallet: who.address, nonce: n.nonce, signature: Buffer.from(T.b58decode(signature)).toString('base64'), session, from }); };
  const [a, b, d, e] = await Promise.all([person(), person(), person(), person()]); const n = await p.nonce(a.address, 'x'); const t = await sign(a, n); assert.equal((await p.session(t)).wallet, a.address);
  await assert.rejects(sign(a, n), /expired/);
  const m = await p.nonce(b.address, 'x'); await assert.rejects(p.signIn({ wallet: b.address, nonce: m.nonce, signature: Buffer.alloc(64).toString('base64'), from: '1.1.1.1' }), /does not match/);
  await sign(b, await p.nonce(b.address, 'x')); await assert.rejects(sign(d, await p.nonce(d.address, 'x')), /Too many/); await sign(a, await p.nonce(a.address, 'x')); // known wallets still can
  c.xClientId = 'id'; await assert.rejects(sign(d, await p.nonce(d.address, 'x'), null, '2.2.2.2'), /X first/); await sign(d, await p.nonce(d.address, 'x'), { x: '77' }, '2.2.2.2'); await assert.rejects(sign(e, await p.nonce(e.address, 'x'), { x: '77' }, '2.2.2.2'), /another address/);
});

test('X sign in: PKCE, state, one use, against a stand-in for X', async () => {
  const { c, store, now } = await setup(); let challenge; const bodies = [];
  const x = http.createServer(async (q, s) => { let raw = ''; for await (const d of q) raw += d; const b = new URLSearchParams(raw); bodies.push(b); const good = createHash('sha256').update(b.get('code_verifier') || '').digest('base64url') === challenge; s.setHeader('content-type', 'application/json'); if (q.url === '/2/oauth2/token') { s.statusCode = good ? 200 : 400; return s.end('{"access_token":"tok"}'); } s.statusCode = q.headers.authorization === 'Bearer tok' ? 200 : 401; s.end('{"data":{"id":"4242"}}'); }).listen(0, '127.0.0.1');
  await new Promise((r) => { x.once('listening', r); });
  try {
    Object.assign(c, { xClientId: 'client', xApiUrl: `http://127.0.0.1:${x.address().port}` }); const p = new People({ config: c, store, now }); const origin = 'https://a.test'; const s = await p.xStart(origin); const u = new URL(s.url); challenge = u.searchParams.get('code_challenge'); assert.equal(u.searchParams.get('code_challenge_method'), 'S256');
    await assert.rejects(p.xFinish({ origin, code: 'k', state: s.state, cookieState: 'other' }), /expired/); const t = await p.xFinish({ origin, code: 'k', state: s.state, cookieState: s.state }); assert.equal((await p.session(t)).x, '4242'); assert.equal(bodies[0].get('client_id'), 'client');
    await assert.rejects(p.xFinish({ origin, code: 'k', state: s.state, cookieState: s.state }), /expired/);
  } finally { x.close(); }
});

test('the lock: schedule, cancel and pause', () => {
  const k = 'So11111111111111111111111111111111111111112'; const l = (o) => decodeLock(lockBytes({ recipient: k, mint: k, start: 1000, period: 10, perPeriod: 5, deposited: 100, cliffAmount: 7, ...o }));
  assert.deepEqual([999, 1000, 1009, 1010, 1100, 99_999].map((t) => released(l(), t)), [0n, 7n, 7n, 12n, 57n, 100n]); assert.equal(released(l({ canceledAt: 1050n }), 9999), 32n); assert.equal(released(l({ pausedAt: 1020n }), 9999), 17n);
});

test('a day is split by tests, with a cap, and never above the pot', () => {
  const t = (w, n) => Array.from({ length: n }, () => ({ wallet: w })); const a = split(1000n, [...t('a', 3), ...t('b', 1)], 1); assert.deepEqual(a.parts.map((p) => p.amount), [750n, 250n]);
  assert.equal(split(1000n, t('a', 9), 0.05).total, 50n);
  for (let i = 0; i < 300; i++) { const tests = Array.from({ length: 1 + (i % 17) }, () => ({ wallet: `w${Math.floor(Math.random() * 7)}` })); const pot = BigInt(Math.floor(Math.random() * 1e6)); assert.ok(split(pot, tests, Math.random()).total <= pot); }
});

test('the plan: three locks back to back in halving amounts, or nothing', () => {
  const recipient = 'So11111111111111111111111111111111111111112'; const mint = 'MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr'; const at = T0 / 1000; const budget = 200_000_000n * UNIT; const rules = { mint, recipient, budget, periods: [4, 2, 1], days: 182 };
  const list = (change = {}) => plan({ recipient, mint, at, change }).map((b, i) => ({ address: `lock${i + 1}`, ...decodeLock(b) })); const ok = list().reverse(); checkPlan(ok, rules); assert.deepEqual(ok.map((l) => l.address), ['lock1', 'lock2', 'lock3'], 'any order is fine');
  assert.deepEqual(PART.map((p) => p / UNIT), [114_285_714n, 57_142_857n, 28_571_428n]);
  const bad = (change, why) => assert.throws(() => checkPlan(list(change), rules), why);
  bad({ 0: { mint: recipient } }, /another token/); bad({ 1: { recipient: mint } }, /another wallet/); bad({ 2: { cancelable: true } }, /cancelled/); bad({ 0: { canceledAt: 5n } }, /cancelled/); bad({ 1: { deposited: PART[0] } }, /needs/); bad({ 0: { cliffAmount: PART[0] } }, /evenly/);
  bad({ 1: { start: at + LENGTH - 7200, end: at + 2 * LENGTH } }, /has ended/); bad({ 1: { start: at + LENGTH + 2 * 86_400, end: at + 2 * LENGTH } }, /more than a day/); bad({ 2: { end: at + 4 * LENGTH } }, /lasts/);
  bad({ 1: { start: at, end: at + LENGTH } }, /before the one before/); assert.throws(() => checkPlan(list().slice(0, 2), rules), /3 periods, and 2/); const twice = list(); twice[1].address = 'lock1'; assert.throws(() => checkPlan(twice, rules), /twice/);
});

async function rewarded(over = {}) {
  const x = await setup({ accountShare: 1, ...over }); const { c, store, clock, now } = x; const [a, b, reward, mint, ...l] = await Promise.all([x.join(), x.join(), person(), person(), person(), person(), person()]); const rpc = new FakeRpc(); const at = T0 / 1000;
  const put = (o = {}) => plan({ recipient: reward.address, mint: mint.address, at, ...o }).forEach((data, i) => rpc.accounts.set(l[i].address, { owner: STREAMFLOW, data })); put(); rpc.accounts.set(mint.address, { owner: TOKEN, data: mintBytes(1_000_000_000n * UNIT, 6) });
  const on = () => Object.assign(c, { tokenCa: mint.address, locks: l.map((p) => p.address), rewardKey: reward.key }); const make = () => new Rewards({ config: c, store, rpc, now });
  const due = (ms) => l.reduce((s, p) => s + released(decodeLock(rpc.accounts.get(p.address).data), ms / 1000), 0n); return { ...x, c, store, clock, a, b, reward, mint, rpc, put, on, make, due };
}
test('rewards: closed once, claimed once, sent once, never above what the locks handed over', async () => {
  const x = await rewarded(); const { store, clock, a, b, rpc, put, make } = x; for (let i = 0; i < 3; i++) await x.mine(a.address); await x.mine(b.address);
  let r = make(); assert.equal(await r.status(), null, 'nothing is said before all settings are there'); x.on(); assert.equal(await r.closeDays(), 0, 'the day is not over');
  clock.t = T0 + DAY + 600_000; const both = await Promise.all([r.closeDays(), make().closeDays()]); assert.equal(both[0] + both[1], 1, 'two instances close a day once');
  const [day] = await store.find('closes'); assert.equal(day.id, dayOf(T0)); assert.equal(BigInt(day.pot), x.due(T0 + DAY)); assert.ok(BigInt(day.total) <= BigInt(day.pot)); const mine = (BigInt(day.pot) * 3n) / 4n;
  assert.equal((await r.owed(a.address)).open, mine);
  const claims = await Promise.all([r.claim(a.address), r.claim(a.address), make().claim(a.address)]); assert.equal(new Set(claims.map((k) => k.id)).size, 1); assert.equal(await store.count('claims'), 1);
  await r.settle(); assert.equal(rpc.sent.length, 0, 'released on paper, but nothing has been handed over'); put({ withdrawn: [mine - 1n, 0n, 0n] }); await r.settle(); assert.equal(rpc.sent.length, 0);
  put({ withdrawn: [0n, mine, 0n] }); await r.settle(); assert.equal(rpc.sent.length, 0, 'what a later lock handed over early does not count before it is released'); put({ withdrawn: [mine, 0n, 0n] });
  // the first transaction is lost, and the process stops right after it was stored
  rpc.lost = true; await r.settle(); r = make(); await r.settle(); await r.settle(); assert.equal(new Set(rpc.sent).size, 1, 'after a restart the same transaction goes out again'); assert.equal(await store.count('attempts'), 1);
  rpc.height += 1000; rpc.lost = false; await r.settle(); assert.equal(await store.count('attempts'), 2, 'a new one only after the old one can no longer land'); await r.settle(); await r.settle(); assert.equal(await store.count('done'), 1); assert.equal(new Set(rpc.sent).size, 2);
  await assert.rejects(r.claim(a.address), /nothing to claim/); await r.claim(b.address); await r.settle(); assert.equal(await store.count('attempts'), 2, 'the second claim waits for the lock'); put({ withdrawn: [BigInt(day.pot), 0n, 0n] }); await r.settle(); await r.settle(); assert.equal(await store.count('done'), 2);
  put({ recipient: a.address }); assert.equal(await make().status(), null, 'locks that pay someone else are refused');
});
test('emission: 182 days, two halvings, days without tests roll over, and the sum is the release', async () => {
  const x = await rewarded(); x.on(); const { store, clock, a } = x; const r = x.make(); const st = await r.status(); assert.equal(st.next, T0 / 1000 + LENGTH); assert.deepEqual(st.schedule.map((p) => p.daily / UNIT), [1_883_830n, 941_915n, 470_957n]);
  for (let d = 0; d < 182; d++) if (d < 10 || d > 14) { clock.t = T0 + d * DAY + 3600_000; await x.mine(a.address); } clock.t = T0 + 182 * DAY + 600_000; await r.closeDays();
  const closes = await store.find('closes', {}, { sort: 'id', dir: 1 }); assert.equal(closes.length, 182); const total = closes.reduce((s, k) => s + BigInt(k.total), 0n); assert.ok(total <= x.due(clock.t)); assert.equal(total, PART.reduce((s, p) => s + p));
  assert.equal(BigInt(closes[12].total), 0n); const six = BigInt(closes[15].total); assert.ok(six > 5n * BigInt(closes[0].total) && six < 7n * BigInt(closes[0].total)); const rate = (d) => Number(BigInt(closes[d].total)) / Number(BigInt(closes[0].total)); assert.ok(Math.abs(rate(90) - 0.5) < 0.001 && Math.abs(rate(150) - 0.25) < 0.001);
  clock.t = T0 + 130 * DAY; assert.equal((await x.make().status()).next, 0, 'after the last halving there is no next one'); clock.t = T0 - DAY; assert.equal(await x.make().status(), null, 'nothing is said before the first lock starts');
});
test('no account takes more than its share of a day, and the rest rolls over', async () => { const x = await rewarded({ accountShare: 0.05 }); x.on(); await x.mine(x.a.address); x.clock.t = T0 + DAY + 600_000; await x.make().closeDays(); const [d] = await x.store.find('closes'); assert.equal(BigInt(d.total), BigInt(d.pot) / 20n); assert.equal(BigInt(d.left), BigInt(d.pot) - BigInt(d.total)); });

test('app names: cleaned, capped, put in a short list, and carried in the session id', async () => {
  for (const [name, app] of [['claude-ai', 'Claude'], ['Anthropic/ClaudeAI', 'Claude'], ['claude-code', 'Claude'], ['ChatGPT', 'ChatGPT'], ['openai-mcp', 'ChatGPT'], ['grok', 'Grok'], ['xAI', 'Grok'], ['gemini-cli-mcp-client', 'Gemini'], ['cursor-vscode', 'Cursor'], ['maxair', 'Other'], ['', 'Other']]) assert.equal(appOf(clean(name)), app, name);
  assert.equal(clean('<script>alert(1)</script>\n"x"'), 'scriptalert1/scriptx'); assert.equal(clean('a'.repeat(5000)).length, 40); assert.equal(clean({ a: 1 }), '');
  const init = (name) => ({ method: 'initialize', params: { clientInfo: { name } } }); for (const n of ['claude-ai', '', 'z'.repeat(90)]) { const s = sessionFor(init(n)); assert.match(s, /^[\x21-\x7e]+$/); assert.equal(nameFrom(s), clean(n)); } assert.equal(sessionFor({ method: 'tools/call' }), null); assert.equal(nameFrom(sessionFor([init('grok')])), 'grok');
  for (const bad of [undefined, 'x', 'a1..', ['a'], `a1.${'A'.repeat(500)}.aaaaaaaaaaaa`]) assert.equal(nameFrom(bad), '');
  const { miner, join, store } = await setup(); const p = await join(); for (const [i, n] of ['claude-ai', undefined].entries()) { const ch = await miner.challenge(p.address); await miner.submit(p.address, ch.id, [{ op: 'set', path: 'K1.check', value: `n${i}` }], true, n); }
  assert.deepEqual((await store.find('tests', {}, { sort: 'n', dir: 1 })).map((d) => [d.app, d.appName]), [['Claude', 'claude-ai'], ['Other', '']]);
});

test('every rule name has a depth', () => { assert.equal(rule('K1.check').rank, 4); assert.equal(rule('K4.tg0').rank, 3); assert.equal(rule('K6.phi').rank, 2); assert.equal(rule('K0.wtx').rank, 1); assert.equal(rule('bytes.short').rank, 0); });
