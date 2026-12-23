import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import * as T from '../client/tx.js';

test('base58 and program addresses match the node', async () => {
  const p = JSON.parse(fs.readFileSync(new URL('../../shared/program.json', import.meta.url)));
  for (const k of [p.programId, T.SYSTEM, T.MEMO]) assert.equal(T.b58encode(T.key32(k)), k);
  assert.equal(await T.pda([T.utf8('pool')], p.programId), p.pool);
  assert.equal(await T.pda([T.utf8('mints')], p.programId), p.mints);
});

test('a Shield transaction has the bytes the program reads', () => {
  const [payer, pool, mints, program] = [1, 2, 3, 4].map((n) => T.b58encode(new Uint8Array(32).fill(n)));
  const ix = T.shield({ program, pool, mints }, payer, 77n, new Uint8Array(67).fill(9));
  assert.deepEqual([...ix.data.slice(0, 11)], [1, 77, 0, 0, 0, 0, 0, 0, 0, 67, 0]);
  const m = T.message({ payer, ixs: [T.computeLimit(60_000), ix], blockhash: payer });
  // one signer, no read only signers, and system, compute budget and program are read only
  assert.deepEqual([...m.slice(0, 4)], [1, 0, 3, 6]);
  assert.equal(T.b58encode(m.slice(4, 36)), payer);
  assert.ok(65 + m.length <= 1232);
});
