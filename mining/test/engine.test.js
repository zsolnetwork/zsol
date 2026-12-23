// The limits around the test process, with the file that ships.
import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { conf, tmp } from './help.js';
import { Engine, EngineDied, command } from '../src/engine.js';

const c = conf();
test('limits are set, and without prlimit the process still starts with its own ceiling', () => {
  const run = command(c, true); assert.equal(run[0], 'prlimit'); assert.ok(run.includes(`--data=${2048 * 1048576}`)); assert.equal(command(c, false)[0], process.execPath);
  const m = new WebAssembly.Module(fs.readFileSync(c.verifier)); assert.ok(WebAssembly.Module.imports(m).every((i) => i.kind === 'function' && i.module === 'wasi_snapshot_preview1'), 'memory is its own, capped');
  assert.ok(!WebAssembly.Module.imports(m).some((i) => /^sock_|unlink|rename|create_directory/.test(i.name)));
});
test('a changed file is not run', async () => {
  const dir = tmp(), verifier = path.join(dir, 'verifier.wasm'); const b = fs.readFileSync(c.verifier); b[b.length - 1] ^= 1; fs.writeFileSync(verifier, b); fs.copyFileSync(c.verifier.replace('.wasm', '.sha256'), path.join(dir, 'verifier.sha256'));
  const e = new Engine({ ...c, verifier }); await assert.rejects(e.run({ cmd: 'load', files: [] }), (x) => x instanceof EngineDied && x.why === 'start');
});
test('a process that takes too long is ended, and the next request starts a new one', { timeout: 200_000 }, async () => {
  const e = new Engine(c); const files = [0, 1, 2].map((n) => path.join(c.reference, `${n}.bin`)); assert.equal((await e.load(files, true)).next, 3); const pid = e.child.pid;
  await assert.rejects(e.run({ cmd: 'load', files: [3, 4, 5].map((n) => path.join(c.reference, `${n}.bin`)) }, 0.02), (x) => x instanceof EngineDied && x.why === 'timeout');
  const r = await e.run({ cmd: 'describe', height: 2 }); assert.equal(r.height, 2); assert.notEqual(e.child.pid, pid); assert.match(e.circuits, /^026651a0/);
  assert.match((await e.run({ cmd: 'load', files: ['/etc/passwd'] })).error, /No such file/i); e.stop();
});
