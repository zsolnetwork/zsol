// Bridge relayer. Until every setting is present it serves /health and sends nothing at all.
import http from 'node:http';
import { Chain } from './chain.js';
import { FileStore, MongoStore } from './store.js';
import { parseKey } from './keys.js';
import { Attestor, RemoteAttestor } from './attestor.js';
import { Relayer } from './relayer.js';
import { MIN_LAMPORTS, returnMemo } from './program.js';

const env = process.env;
const name = env.PROJECT_NAME || 'ZSOL';
const codename = env.PROJECT_CODENAME || 'zsol';
const port = Number(env.BRIDGE_PORT || 8950);
const pollMs = Number(env.BRIDGE_POLL_MS || 5000);

const missing = ['BRIDGE_MAINNET_RPC', 'BRIDGE_CHAIN_RPC', 'BRIDGE_PROGRAM_ID', 'BRIDGE_RESERVE_PROGRAM_ID',
  'BRIDGE_MAINNET_PAYER_KEY', 'BRIDGE_CHAIN_PAYER_KEY'].filter((k) => !env[k]);
if (!env.BRIDGE_ATTESTOR_URLS && !env.BRIDGE_ATTESTOR_KEYS) missing.push('BRIDGE_ATTESTOR_URLS or BRIDGE_ATTESTOR_KEYS');
if (!env.MONGO_URL && !env.BRIDGE_DATA_DIR) missing.push('MONGO_URL or BRIDGE_DATA_DIR');

let relayer = null, stopping = false;

const json = (res, code, body) => {
  res.writeHead(code, { 'content-type': 'application/json', 'cache-control': 'no-store' });
  res.end(JSON.stringify(body));
};
const server = http.createServer(async (req, res) => {
  const pathname = req.url.split('?')[0];
  if (req.method !== 'GET') return json(res, 405, { error: 'GET only' });
  try {
    if (pathname === '/health') return json(res, 200, { ok: !!relayer && !Object.keys(relayer.errors).length, configured: !missing.length, missing, lastCycle: relayer?.lastCycle ?? null, errors: relayer?.errors ?? {} });
    if (!relayer) return json(res, 503, { error: 'not configured' });
    if (pathname === '/reserve') return json(res, 200, await relayer.report());
    if (pathname === '/info') return json(res, 200, { program: relayer.program, reserveProgram: relayer.reserveProgram, vault: relayer.vault, reserve: relayer.reserveAddress, memo: returnMemo(codename, '<mainnet address>'), minLamports: String(MIN_LAMPORTS) });
    const m = pathname.match(/^\/transfer\/([1-9A-HJ-NP-Za-km-z]{64,88}|[0-9a-f]{64})$/);
    if (m) {
      const pick = async (c) => (await relayer.store.all(c, { signature: m[1] }))
        .map(({ index, dest, lamports, status, sent, error }) => ({ index, ...(dest && { dest }), ...(lamports && { lamports }), status, sent: sent ?? null, note: error ?? null }));
      return json(res, 200, { deposits: await pick('deposits'), returns: await pick('withdrawals') });
    }
    json(res, 404, { error: 'not found' });
  } catch (e) { json(res, 503, { error: e.message }); }
});
server.listen(port, env.BRIDGE_HOST || '127.0.0.1', () => console.log(`${name} bridge on port ${port}`));

if (missing.length) {
  console.log(`bridge is idle, nothing will be sent. Missing: ${missing.join(', ')}`);
} else {
  const key = (k) => parseKey(env[k], k);
  const mainnet = new Chain(env.BRIDGE_MAINNET_RPC), chain = new Chain(env.BRIDGE_CHAIN_RPC);
  const chainPayer = key('BRIDGE_CHAIN_PAYER_KEY'), mainnetPayer = key('BRIDGE_MAINNET_PAYER_KEY');
  const program = env.BRIDGE_PROGRAM_ID, reserveProgram = env.BRIDGE_RESERVE_PROGRAM_ID;
  const attestors = [
    ...(env.BRIDGE_ATTESTOR_URLS ?? '').split(',').filter(Boolean).map((u) => new RemoteAttestor(u.trim())),
    ...(env.BRIDGE_ATTESTOR_KEYS ?? '').split(',').filter(Boolean).map((k) =>
      new Attestor({ keypair: parseKey(k, 'BRIDGE_ATTESTOR_KEYS'), mainnet, chain, program, reserveProgram, codename })),
  ];
  const store = env.MONGO_URL ? await MongoStore.open(env.MONGO_URL, codename, env.MONGO_DB) : new FileStore(env.BRIDGE_DATA_DIR);
  relayer = new Relayer({ store, mainnet, chain, program, reserveProgram, chainPayer, mainnetPayer, attestors, codename,
    userDailyPercent: Number(env.BRIDGE_USER_DAILY_PERCENT || 25) });

  const printFunding = async () => {
    const line = async (c, k, what, need) => {
      const have = (await c.account(k.publicKey))?.lamports ?? 0n;
      console.log(`${have < need ? 'NEEDS FUNDING' : 'funded'}  ${what}  ${k.publicKey.toBase58()}  ${have} lamports`);
    };
    await line(mainnet, mainnetPayer, 'mainnet payer (release fees and record rent)', 50_000_000n);
    await line(chain, chainPayer, 'our chain payer (credit fees and record rent)', 50_000_000n);
    console.log(`reserve  ${relayer.reserveAddress}  held by the reserve program, funded at genesis`);
  };
  const loop = async () => {
    let shown = false, ready = false;
    while (!stopping) {
      try {
        if (!shown) { await printFunding(); shown = true; }
        if (!ready) {
          if (await mainnet.genesisHash() === await chain.genesisHash()) throw new Error('both RPC urls point at the same chain');
          await relayer.books();
          ready = true;
        }
        await relayer.cycle();
      } catch (e) { relayer.errors.start = e.message; console.log(`waiting: ${e.message}`); await sleep(pollMs); continue; }
      delete relayer.errors.start;
      await sleep(pollMs);
    }
    await store.close();
    process.exit(0);
  };
  loop();
}
let wake = () => {};
function sleep(ms) { return new Promise((r) => { const t = setTimeout(r, ms); wake = () => { clearTimeout(t); r(); }; }); }
for (const s of ['SIGINT', 'SIGTERM']) process.on(s, () => { stopping = true; server.close(); if (!relayer) process.exit(0); wake(); });
