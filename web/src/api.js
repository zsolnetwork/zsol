// The public API. It passes a fixed list of calls to the shielded engine, the chain's RPC, Solana's
// RPC and the bridge report. Nothing here logs a request body.
import express from 'express';
import { Readable } from 'node:stream';
import { config } from './config.js';
import { bridge, node, pool } from './upstream.js';
import { limiter } from './visitor.js';

const OUR_RPC = new Set([
  'getAccountInfo', 'getBalance', 'getBlockHeight', 'getEpochInfo', 'getGenesisHash', 'getHealth', 'getLatestBlockhash',
  'getMinimumBalanceForRentExemption', 'getMultipleAccounts', 'getSignatureStatuses', 'getSignaturesForAddress', 'getSlot',
  'getTransaction', 'getVersion', 'sendTransaction', 'simulateTransaction',
]);
// Just enough to send a deposit from a wallet that cannot send by itself. Balances on Solana are never asked for here.
const SOLANA_RPC = new Set(['getLatestBlockhash', 'getSignatureStatuses', 'sendTransaction']);
// Calls that can cost our node much more than a small read.
const HEAVY = new Set(['getAccountInfo', 'getMultipleAccounts', 'getSignaturesForAddress', 'getTransaction', 'simulateTransaction']);

const HEX32 = /^[0-9a-f]{64}$/;
const BASE58 = /^[1-9A-HJ-NP-Za-km-z]{32,44}$/;
const AMOUNT = /^[1-9][0-9]{0,18}$/;
const ADDRESS = /^[\x21-\x7e]{16,8000}$/;
const checks = {
  address: { seed: (v) => HEX32.test(v) },
  balance: { seed: (v) => HEX32.test(v) },
  send: { seed: (v) => HEX32.test(v), to: (v) => ADDRESS.test(v), lamports: (v) => AMOUNT.test(v), memo: (v) => v === undefined || (typeof v === 'string' && Buffer.byteLength(v) <= 510) },
  unshield: { seed: (v) => HEX32.test(v), dest: (v) => BASE58.test(v), lamports: (v) => AMOUNT.test(v) },
};

async function forward(res, url, init, timeout) {
  let r;
  try {
    r = await fetch(url, { ...init, signal: AbortSignal.timeout(timeout) });
  } catch (e) {
    return res.status(e.name === 'TimeoutError' ? 504 : 503).json({ error: e.name === 'TimeoutError' ? 'This is taking longer than usual. Check your balance before trying again.' : 'The network cannot be reached right now.' });
  }
  res.status(r.status).type(r.headers.get('content-type') || 'application/json');
  if (!r.body) return res.end();
  const body = Readable.fromWeb(r.body);
  body.on('error', () => res.destroy());
  body.pipe(res);
}

export function api() {
  const app = express.Router();
  const read = limiter(config.readsPerMinute);
  const prove = limiter(config.provesPerMinute);
  const json = express.json({ limit: '24kb' });

  app.get('/health', async (req, res) => {
    const [engine, slot, report] = await Promise.all([pool.health(), node.slot(), bridge.report()]);
    res.json({ ok: true, name: config.name, payments: Boolean(engine), chain: slot !== null, bridge: Boolean(report), time: new Date().toISOString() });
  });

  // A wallet that proves on its own machine reads every block once, so whole blocks get a wider limit.
  app.get(['/v1/raw/:h', '/v1/proof/:h'], limiter(config.readsPerMinute * 25), (req, res, next) => {
    if (!/^\d{1,12}$/.test(req.params.h)) return next();
    const kind = req.path.split('/')[2];
    res.set('content-disposition', `attachment; filename="block-${req.params.h}.${kind === 'raw' ? 'bin' : 'proof'}"`);
    forward(res, `${config.daemonUrl}/v1/${kind}/${req.params.h}`, {}, 15_000);
  });

  app.use(read);
  app.get('/bridge', async (req, res) => {
    const r = await bridge.report();
    r ? res.json(r) : res.status(503).json({ error: 'The bridge report cannot be reached right now.' });
  });

  app.get('/bridge/transfer/:sig', (req, res, next) => (/^([1-9A-HJ-NP-Za-km-z]{64,88}|[0-9a-f]{64})$/.test(req.params.sig) ? forward(res, `${config.bridgeUrl}/transfer/${req.params.sig}`, {}, 5000) : next()));

  for (const name of ['health', 'head', 'stats']) app.get(`/v1/${name}`, (req, res) => forward(res, `${config.daemonUrl}/v1/${name}`, {}, 5000));
  app.get('/v1/blocks', (req, res) => {
    const q = new URLSearchParams();
    if (/^\d{1,12}$/.test(req.query.from || '')) q.set('from', req.query.from);
    q.set('limit', String(Math.min(100, Math.max(1, Number.parseInt(req.query.limit, 10) || 20))));
    forward(res, `${config.daemonUrl}/v1/blocks?${q}`, {}, 5000);
  });
  app.get('/v1/block/:h', (req, res, next) => (/^\d{1,12}$/.test(req.params.h) ? forward(res, `${config.daemonUrl}/v1/block/${req.params.h}`, {}, 5000) : next()));
  app.get('/v1/tx/:id', (req, res, next) => (/^[0-9a-zA-Z]{16,128}$/.test(req.params.id) ? forward(res, `${config.daemonUrl}/v1/tx/${req.params.id}`, {}, 5000) : next()));

  for (const [name, fields] of Object.entries(checks)) {
    const heavy = name === 'send' || name === 'unshield';
    app.post(`/v1/${name}`, heavy ? prove : (q, s, n) => n(), json, (req, res) => {
      const body = {};
      for (const [k, ok] of Object.entries(fields)) {
        const v = req.body?.[k];
        if ((v !== undefined && typeof v !== 'string') || !ok(v)) return res.status(400).json({ error: k === 'seed' ? 'That wallet key is not valid.' : k === 'lamports' ? 'Enter an amount above zero.' : k === 'memo' ? 'The note is too long.' : 'That address is not valid.' });
        if (v !== undefined) body[k] = v;
      }
      forward(res, `${config.daemonUrl}/v1/${name}`, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify(body) }, heavy ? 300_000 : 60_000);
    });
  }

  // A payment proved on someone's own machine. It carries no key.
  app.post('/v1/submit', prove, express.raw({ type: () => true, limit: '1mb' }), (req, res) =>
    forward(res, `${config.daemonUrl}/v1/submit`, { method: 'POST', headers: { 'content-type': 'application/octet-stream' }, body: req.body }, 60_000));

  const relay = (url, allowed) => async (req, res) => {
    const { method, params = [], id } = req.body || {};
    if (!allowed.has(method) || !Array.isArray(params) || (method === 'getMultipleAccounts' && !(params[0]?.length <= 10))) return res.status(400).json({ jsonrpc: '2.0', id: null, error: { code: -32601, message: 'Method not available' } });
    forward(res, url, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: ['string', 'number'].includes(typeof id) && String(id).length <= 64 ? id : 1, method, params }) }, 15_000);
  };
  app.post('/rpc', json, limiter(config.readsPerMinute, { cost: (req) => (HEAVY.has(req.body?.method) ? 4 : 0) }), relay(config.nodeRpcUrl, OUR_RPC));
  app.post('/solana', json, relay(config.solanaRpcUrl, SOLANA_RPC));

  app.use((req, res) => res.status(404).json({ error: 'Not found' }));
  return app;
}
