// The rewards part of the page: absent until the locks are live, then the schedule as it stands on chain.
import test, { after, before } from 'node:test';
import assert from 'node:assert/strict';
import http from 'node:http';
import { STREAMFLOW, TOKEN, UNIT, conf, mintBytes, person, plan } from './help.js';

let rpc; let srv; let base; let mining; let locks; let reward; let mint; const accounts = new Map(); const at = Math.floor(Date.now() / 1000) - 70 * 86_400; // in the second period
before(async () => {
  [reward, mint, ...locks] = await Promise.all(Array.from({ length: 5 }, person)); const put = (start) => plan({ recipient: reward.address, mint: mint.address, at: start }).forEach((d, i) => accounts.set(locks[i].address, { owner: STREAMFLOW, data: d })); put(at + 100 * 86_400); accounts.set(mint.address, { owner: TOKEN, data: mintBytes(1_000_000_000n * UNIT, 6) }); before.put = put;
  rpc = http.createServer(async (q, s) => { let raw = ''; for await (const c of q) raw += c; const { id, method, params } = JSON.parse(raw); const a = accounts.get(params[0]); s.setHeader('content-type', 'application/json'); s.end(JSON.stringify(method === 'getAccountInfo' ? { id, result: { value: a ? { owner: a.owner, data: [a.data.toString('base64'), 'base64'] } : null } } : { id, error: { message: 'no' } })); }).listen(0, '127.0.0.1'); await new Promise((r) => { rpc.once('listening', r); });
  const { createMining } = await import('../src/index.js'); const { createApp } = await import('../../web/server.js');
  mining = await createMining(conf({ solanaRpcUrl: `http://127.0.0.1:${rpc.address().port}`, tokenCa: mint.address, symbol: 'ZSOL', locks: locks.map((l) => l.address), rewardKey: reward.key }));
  srv = (await createApp({ mining })).listen(0, '127.0.0.1'); await new Promise((r) => { srv.once('listening', r); }); base = `http://127.0.0.1:${srv.address().port}`;
});
after(async () => { srv?.close(); srv?.closeAllConnections(); rpc?.close(); rpc?.closeAllConnections(); await mining?.stop(); });
const page = async () => (await fetch(`${base}/mine`)).text(); const seen = (h) => h.replace(/<(script|style|pre|code|svg)[\s\S]*?<\/\1>/g, ' ').replace(/<(\w+)[^>]*class="[^"]*mono[^"]*"[^>]*>[\s\S]*?<\/\1>/g, ' ').replace(/<head>[\s\S]*?<title>/, ' ').replace(/<[^>]+>/g, ' ');

test('nothing about rewards before the first lock starts', async () => { const p = await page(); assert.ok(!/halving|Emission|Vesting|Released/.test(p)); assert.ok(p.includes('Rewards begin when the coin launches')); assert.equal((await (await fetch(`${base}/api/mining/status`)).json()).rewards, null); });
test('the schedule and the next halving are in the raw HTML once the locks are live', async () => {
  before.put(at); mining.rewards.cache = null; const p = await page(); const day = (s) => new Date(s * 1000).toLocaleDateString('en-GB', { day: 'numeric', month: 'short', year: 'numeric', timeZone: 'UTC' });
  for (const w of ['114,285,714', '57,142,857', '28,571,428', '1,883,830', '941,915', '470,957', 'Next halving', day(at + 2 * ((182 * 86_400) / 3)), ...locks.map((l) => l.address)]) assert.ok(p.includes(w), w);
  const t = seen(p); assert.ok(!/[-‐‑–—]/.test(t), t.match(/.{30}[-‐‑–—].{30}/s)?.[0]); assert.ok(!/\b(boost|soon|loading|server|undefined|NaN|null)\b/i.test(t)); assert.ok(!/>0( ZSOL)?</.test(p));
  const s = (await (await fetch(`${base}/api/mining/status`)).json()).rewards; assert.equal(s.schedule.length, 3); assert.equal(s.nextHalving, at + 2 * ((182 * 86_400) / 3));
  accounts.get(locks[2].address).data[457] = 1; mining.rewards.cache = null; assert.ok(!/halving/.test(await page()), 'one wrong lock switches the whole part off');
});
