// The wallet opened by a signature: same signer, same key; anything altered is refused.
import assert from 'node:assert/strict';
import test from 'node:test';
import * as ed from '@noble/ed25519';
import * as T from '../client/tx.js';
import * as W from '../client/wallet-core.js';
test('a signature opens the same wallet every time', async () => {
  const secret = new Uint8Array(32).fill(7), address = await T.publicKey(secret), text = W.linkText('zsol.network', address), message = T.utf8(text);
  const sign = async (m = message, s = secret) => ({ signedMessage: m, signature: await ed.signAsync(m, s) });
  const key = await W.keyFrom(text, address, await sign());
  assert.match(key, /^[0-9a-f]{64}$/);
  assert.equal(await W.keyFrom(text, address, await sign()), key);
  // This value is fixed for good: if it changes, every wallet opened this way is lost.
  assert.equal(key, process.env.SHOW ? key : '477d1d4ae43ef6eb310e8a0fe52473c7644dc8c0ea17899cd77540997d072724');
  if (process.env.SHOW) console.log(`KEY=${key}`);
  await assert.rejects(W.keyFrom(text, address, await sign(T.utf8(`${text} `))));
  await assert.rejects(W.keyFrom(text, address, await sign(message, new Uint8Array(32).fill(8))));
});
