// Mounts mining on the site: /mcp for AIs, /api/mining for the page, and the steady work behind both.
import express from 'express';
import { config } from './config.js';
import { openStore } from './store.js';
import { Blocks } from './blocks.js';
import { Miner, Refusal } from './miner.js';
import { People, isWallet } from './people.js';
import { Rewards } from './rewards.js';
import { Outbox, Rpc } from './chain.js';
import { stored } from './keys.js';
import { mcp, units } from './mcp.js';
import * as T from '../../web/client/tx.js';
import { limiter, visitor } from '../../web/src/visitor.js';

// With the __Host- prefix a browser takes the cookie only from this very host over TLS, so no neighbouring name can plant one.
const full = (req, name) => (req.secure ? `__Host-${name}` : name);
const cookie = (req, name) => (req.headers.cookie || '').split(';').map((c) => c.trim().split('=')).find(([k]) => k === full(req, name))?.[1];
const setCookie = (req, res, name, value, seconds, same = 'Strict') => res.append('set-cookie', `${full(req, name)}=${value}; Path=/; HttpOnly; SameSite=${same}; Max-Age=${seconds}${req.secure ? '; Secure' : ''}`);

export async function createMining(over = {}) {
  const c = { ...config, ...over }; const now = over.now || Date.now;
  const store = over.store || await openStore(c); const blocks = new Blocks(c); const miner = new Miner({ config: c, store, blocks, now }); const people = new People({ config: c, store, now });
  const rewards = new Rewards({ config: c, store, rpc: new Rpc(c.solanaRpcUrl), now });
  const ctx = { c, store, blocks, miner, people, rewards, isWallet, units };

  // Memos on our own chain. The key is made once, holds only transaction costs, and its address is printed so it can be funded.
  const own = new Rpc(c.nodeRpcUrl); let memo;
  async function inscribe(most = 25) {
    if (!memo) { const secret = await stored(store, 'memo'); const address = await T.publicKey(secret); await own.call('getHealth'); memo = { address, outbox: new Outbox({ store, rpc: own, secret, now }) }; console.log(`mining memos are written by ${address} on ${c.name}`); }
    if ((await own.call('getBalance', [memo.address, { commitment: 'finalized' }])).value < 5000) { if (!memo.asked) { memo.asked = true; console.log(`fund ${memo.address} on ${c.name} to write mining memos`); } return; }
    const doneTo = (await store.find('memos', {}, { sort: 'n', limit: 1 }))[0]?.n || 0; let n = doneTo + 1; let row = true;
    const total = await store.count('tests');
    for (let i = 0; i < most && n <= total; i++, n++) {
      const t = await store.get('tests', `t${n}`);
      const final = !t || await memo.outbox.step(`memo:${n}`, async () => [T.memo(JSON.stringify(miner.inscription(t)))]);
      if (row && final) await store.insert('memos', { id: `to:${n}`, n }); else row = false; // the mark moves only over an unbroken row
    }
  }
  const quiet = (name, f) => { let busy = false; let said = ''; return async () => { if (busy) return; busy = true; try { await f(); said = ''; } catch (e) { if (e.message !== said) { said = e.message; console.error(`mining ${name}: ${said}`); } } finally { busy = false; } }; };
  let rest = 0; // a test process that cannot start is tried again after five minutes, not at once
  const jobs = [
    [quiet('blocks', async () => { if (!blocks.engine) { if (Date.now() < rest) return; rest = Date.now() + 300_000; await blocks.start(); rest = 0; return; } await blocks.sync().catch((e) => { if (blocks.source === 'chain') throw e; }); }), 15_000],
    [quiet('memos', () => inscribe().catch((e) => { if (memo) throw e; })), 10_000],
    [quiet('rewards', async () => { if (!rewards.configured) return; await rewards.closeDays(); await rewards.settle(); }), 30_000],
  ];
  // What has run out is deleted: sign in requests, challenges and sessions.
  ctx.sweep = async () => { for (const x of ['nonces', 'challenges', 'sessions']) await store.expire(x, now()); };
  jobs.push([quiet('sweep', ctx.sweep), 60_000]);
  const timers = [];
  ctx.run = () => { for (const [f, ms] of jobs) { f(); const t = setInterval(f, ms); t.unref(); timers.push(t); } };
  ctx.stop = async () => { timers.forEach(clearInterval); blocks.stop(); await store.close().catch(() => {}); };
  ctx.inscribe = inscribe;

  const calls = limiter(c.callsPerMinute); const web = limiter(90); const sign = limiter(12); const json = express.json({ limit: '64kb' });
  const origin = (req) => c.siteUrl || `${req.protocol}://${req.get('host')}`;
  const run = (f) => async (req, res) => { try { await f(req, res); } catch (e) { if (e instanceof Refusal) return res.status(400).json({ error: e.message }); console.error(`mining: ${req.method} ${req.path}: ${e.message}`); res.status(500).json({ error: 'This did not work right now. Try again in a minute.' }); } };
  const app = express.Router();
  app.all('/mcp', calls, json, run(mcp(ctx)));

  const a = express.Router(); a.use(web);
  a.get('/status', run(async (req, res) => { const e = await miner.epoch(); res.json({ open: await miner.open(), ready: blocks.heights.length > 0, blocks: blocks.source === 'chain' ? 'our chain' : 'reference', heights: blocks.heights, inscriptions: await store.count('tests'), epoch: { index: e.index, from: e.from, until: Number.isFinite(e.until) ? e.until : null, text: e.text }, rewards: tidy(await rewards.status()) }); }));
  a.get('/board', run(async (req, res) => {
    const w = req.query.wallet; if (w !== undefined && !isWallet(w)) throw new Refusal('That Solana address is not valid.');
    const before = /^\d{1,9}$/.test(req.query.before || '') ? Number(req.query.before) : undefined;
    res.json({ inscriptions: await miner.board({ wallet: w, before }) });
  }));
  const me = (req) => people.session(cookie(req, 'mining'));
  a.get('/me', run(async (req, res) => {
    const s = await me(req); if (!s) return res.json({ x: people.x, signedIn: false });
    if (!s.wallet) return res.json({ x: people.x, xDone: true, signedIn: false });
    const m = await miner.mine(s.wallet); const r = await rewards.status(); const o = r && await rewards.owed(s.wallet); const last = o?.claims.at(-1);
    res.json({ x: people.x, signedIn: true, wallet: s.wallet, today: m.today, perDay: m.perDay, total: m.total, ...(r ? { open: units(o.open, r.unit), claimed: units(o.claimed, r.unit), claimable: o.open >= BigInt(Math.floor(c.minClaim)) * r.unit && o.open > 0n, sending: Boolean(last && !(await store.get('done', `claim:${last.id}`))), symbol: r.symbol } : {}) });
  }));
  a.post('/nonce', sign, json, run(async (req, res) => res.json(await people.nonce(req.body?.wallet, new URL(origin(req)).host))));
  a.post('/signin', sign, json, run(async (req, res) => { const t = await people.signIn({ ...req.body, session: await me(req), from: visitor(req) }); await people.leave(cookie(req, 'mining')); setCookie(req, res, 'mining', t, c.sessionDays * 86_400); res.json({ signedIn: true }); }));
  a.post('/signout', json, run(async (req, res) => { await people.leave(cookie(req, 'mining')); setCookie(req, res, 'mining', '', 0); res.json({ signedIn: false }); }));
  a.post('/claim', sign, json, run(async (req, res) => { const s = await me(req); if (!s?.wallet) throw new Refusal('Sign in first.'); if (!rewards.configured || !(await rewards.status())) throw new Refusal('There is nothing to claim yet.'); const k = await rewards.claim(s.wallet); res.json({ claim: k.k, amount: units(BigInt(k.amount), (await rewards.lock()).unit) }); }));
  app.use('/api/mining', a);
  if (people.x) {
    app.get('/mine/x/start', web, run(async (req, res) => { const { url, state } = await people.xStart(origin(req)); setCookie(req, res, 'xstate', state, 600, 'Lax'); res.redirect(url); }));
    app.get('/mine/x/callback', web, run(async (req, res) => {
      try { const t = await people.xFinish({ origin: origin(req), code: req.query.code, state: req.query.state, cookieState: cookie(req, 'xstate') }); setCookie(req, res, 'mining', t, c.sessionDays * 86_400, 'Lax'); res.redirect('/mine#start'); } catch (e) { if (!(e instanceof Refusal)) throw e; res.redirect('/mine?x=again#start'); }
    }));
  }
  ctx.router = app; return ctx;
}
const tidy = (r) => (r ? { schedule: r.schedule.map((p) => ({ ...p, amount: units(p.amount, r.unit), daily: units(p.daily, r.unit) })), nextHalving: r.next || null, wallet: r.wallet, token: r.token, released: units(r.released, r.unit), shared: units(r.shared, r.unit), paid: units(r.paid, r.unit), start: r.start, end: r.end } : null);
