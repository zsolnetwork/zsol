// The same promises on a real MongoDB. Set MONGODB_TEST_URI, or MONGOD to a mongod program; without either this is skipped.
import test from 'node:test';
import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import { randomBytes } from 'node:crypto';
import { MongoStore } from '../src/store.js';
import { tmp } from './help.js';

const bin = process.env.MONGOD; let uri = process.env.MONGODB_TEST_URI; let p;
test('mongo: unique fields, insert only, order and paging', { skip: bin || uri ? false : 'no MongoDB to test with' }, async (t) => {
  if (!uri) { const port = 27_100 + Math.floor(Math.random() * 500); p = spawn(bin, ['--dbpath', tmp(), '--port', String(port), '--bind_ip', '127.0.0.1', '--wiredTigerCacheSizeGB', '0.25'], { stdio: 'ignore' }); uri = `mongodb://127.0.0.1:${port}`; }
  const prefix = `t${randomBytes(4).toString('hex')}`; const s = await MongoStore.open(uri, prefix, 'mining_test'); t.after(async () => { await s.db.dropDatabase(); await s.close(); p?.kill('SIGKILL'); });
  assert.ok((await s.db.listCollections().toArray()).every((c) => c.name.startsWith(`${prefix}_mining_`)));
  assert.equal(await s.insert('keys', { id: 'memo', secret: 'a' }), null); assert.equal(await s.insert('keys', { id: 'memo', secret: 'b' }), 'id'); assert.equal((await s.get('keys', 'memo')).secret, 'a');
  const doc = (n, o = {}) => ({ id: `t${n}`, n, key: `k${n}`, hash: `h${n}`, slot: `s${n}`, wallet: n % 2 ? 'a' : 'b', day: 'd', ...o });
  for (let n = 1; n <= 5; n++) assert.equal(await s.insert('tests', doc(n)), null);
  assert.equal(await s.insert('tests', doc(6, { key: 'k1' })), 'key'); assert.equal(await s.insert('tests', doc(6, { hash: 'h1' })), 'hash'); assert.equal(await s.insert('tests', doc(6, { slot: 's1' })), 'slot'); assert.equal(await s.count('tests'), 5);
  const race = await Promise.all(Array.from({ length: 20 }, () => s.insert('claims', { id: 'w:1', wallet: 'w', k: 1 }))); assert.equal(race.filter((x) => x === null).length, 1);
  assert.deepEqual((await s.find('tests', { wallet: 'a' }, { sort: 'n', limit: 2, below: 5 })).map((d) => d.n), [3, 1]);
  await s.insert('nonces', { id: 'n', v: 1 }); const once = await Promise.all([s.take('nonces', 'n'), s.take('nonces', 'n')]); assert.equal(once.filter(Boolean).length, 1);
  await s.insert('challenges', { id: 'old', until: 5 }); await s.insert('challenges', { id: 'new', until: 50 }); await s.expire('challenges', 10); assert.deepEqual((await s.find('challenges')).map((d) => d.id), ['new']);
  assert.equal(await s.insert('sessions', { id: '1' }), null); assert.equal(await s.insert('accounts', { id: 'a', owner: 'x:1' }), null); assert.equal(await s.insert('accounts', { id: 'b', owner: 'x:1' }), 'owner');
});
