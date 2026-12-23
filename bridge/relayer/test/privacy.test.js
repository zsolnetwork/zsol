// What the relayer keeps about people, and what a stranger can do to its port.
import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import net from 'node:net';
import os from 'node:os';
import path from 'node:path';
import { spawn } from 'node:child_process';
import { FileStore } from '../src/store.js';

test('a journal keeps the present state only once it is opened again', async () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'bridge-')), file = path.join(dir, 'bridge.journal');
  let s = new FileStore(dir);
  await s.insert('deposits', 'a', { dest: 'SOMEBODY', lamports: '5', signature: 'x' }); await s.update('deposits', 'a', { dest: null, lamports: null, status: 'credited' });
  await s.insert('deposits', 'b', { dest: 'OTHER', signature: 'y' }); await s.close();
  s = new FileStore(dir);
  assert.ok(!fs.readFileSync(file, 'utf8').includes('SOMEBODY'));
  assert.deepEqual(await s.all('deposits', { signature: 'x' }), [{ dest: null, lamports: null, signature: 'x', status: 'credited', id: 'a' }]);
  assert.equal(await s.count('deposits'), 2); await s.insert('deposits', 'c', {}); await s.close(); assert.equal(await new FileStore(dir).count('deposits'), 3);
});

test('odd request lines do not stop the relayer', { timeout: 30_000 }, async (t) => {
  const port = 19_100 + Math.floor(Math.random() * 500);
  const p = spawn(process.execPath, ['src/main.js'], { cwd: new URL('..', import.meta.url), env: { PATH: process.env.PATH, BRIDGE_PORT: String(port) }, stdio: ['ignore', 'pipe', 'ignore'] });
  t.after(() => p.kill()); await new Promise((r) => { p.stdout.once('data', r); });
  for (const line of ['GET // HTTP/1.1', 'GET http://[ HTTP/1.1', 'GET /transfer/%zz HTTP/1.1', 'POST / HTTP/1.1']) await new Promise((r) => { const c = net.connect(port, '127.0.0.1', () => c.end(`${line}\r\nhost: x\r\nconnection: close\r\n\r\n`)); c.on('data', () => {}).on('close', r).on('error', r); });
  assert.equal((await fetch(`http://127.0.0.1:${port}/health`)).status, 200); assert.equal(p.exitCode, null);
});
