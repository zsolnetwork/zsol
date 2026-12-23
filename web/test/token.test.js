import test from 'node:test';
import assert from 'node:assert/strict';

test('the coin has details and a picture, and burns appear with the first real one', async (t) => {
  const CA = 'So11111111111111111111111111111111111111112';
  Object.assign(process.env, { TOKEN_CA: CA, TOKEN_SYMBOL: 'ZSOL', SITE_URL: 'https://zsol.network', DAEMON_URL: 'http://127.0.0.1:1', NODE_RPC_URL: 'http://127.0.0.1:1', BRIDGE_URL: 'http://127.0.0.1:1' });
  const { createApp } = await import('../server.js');
  let shown = null;
  const srv = (await createApp({ fees: { burns: async () => { if (shown instanceof Error) throw shown; return shown; } } })).listen(0, '127.0.0.1');
  await new Promise((r) => srv.once('listening', r));
  t.after(() => { srv.close(); srv.closeAllConnections(); });
  const base = `http://127.0.0.1:${srv.address().port}`, home = async () => (await fetch(base)).text();

  const j = await (await fetch(`${base}/token.json`)).json();
  assert.deepEqual([j.name, j.symbol, j.image, j.website, j.uri], ['ZSOL', 'ZSOL', 'https://zsol.network/token.png', 'https://zsol.network', undefined]);
  const p = await fetch(`${base}/token.png`);
  assert.equal(p.headers.get('content-type'), 'image/png'); assert.equal(Buffer.from(await p.arrayBuffer()).readUInt32BE(16), 512);

  const sig = '5'.repeat(88), one = { ours: true, burned: '1234567890000', burns: 1, latest: [{ signature: sig, amount: '1234567890000', time: 1798000000 }] };
  for (shown of [null, { ...one, burned: '0', burns: 0, latest: [] }, { ...one, ours: false }, new Error('rpc away')]) assert.ok(!(await home()).includes('Burned'));
  shown = one;
  const h = await home();
  for (const part of ['Burned', '1,234,568 ZSOL', '0.123%', `/tx/${sig}`]) assert.ok(h.includes(part), part);
});
