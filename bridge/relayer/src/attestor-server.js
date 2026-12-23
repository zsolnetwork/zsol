// One attestor, meant to run on its own machine with its own RPC node for each chain and its own key.
import http from 'node:http';
import { Chain } from './chain.js';
import { parseKey } from './keys.js';
import { Attestor } from './attestor.js';

const env = process.env;
const missing = ['BRIDGE_MAINNET_RPC', 'BRIDGE_CHAIN_RPC', 'BRIDGE_PROGRAM_ID', 'BRIDGE_RESERVE_PROGRAM_ID', 'BRIDGE_ATTESTOR_KEY'].filter((k) => !env[k]);
if (missing.length) { console.error(`missing: ${missing.join(', ')}`); process.exit(1); }
const attestor = new Attestor({
  keypair: parseKey(env.BRIDGE_ATTESTOR_KEY, 'BRIDGE_ATTESTOR_KEY'), mainnet: new Chain(env.BRIDGE_MAINNET_RPC), chain: new Chain(env.BRIDGE_CHAIN_RPC),
  program: env.BRIDGE_PROGRAM_ID, reserveProgram: env.BRIDGE_RESERVE_PROGRAM_ID, codename: env.PROJECT_CODENAME || 'zsol',
});
const reply = (res, code, body) => { res.writeHead(code, { 'content-type': 'application/json' }); res.end(JSON.stringify(body)); };
http.createServer(async (req, res) => {
  if (req.method === 'GET' && req.url === '/pubkey') return reply(res, 200, { attestor: attestor.address });
  if (req.method !== 'POST' || req.url !== '/attest') return reply(res, 404, { error: 'not found' });
  try {
    let body = '';
    for await (const chunk of req) { body += chunk; if (body.length > 4096) return reply(res, 413, { error: 'too large' }); }
    reply(res, 200, await attestor.attest(JSON.parse(body)));
  } catch (e) { reply(res, 400, { error: e.message }); }
}).listen(Number(env.BRIDGE_ATTESTOR_PORT || 8951), env.BRIDGE_HOST || '127.0.0.1', () => console.log(`attestor ${attestor.address}`));
