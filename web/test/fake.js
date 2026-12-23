// A stand-in for the engine, the RPC and the bridge. Test files only: the site never imports this.
import http from 'node:http';
export const ID = 'ab'.repeat(32);
export const seen = [];
const block = (h) => ({ height: h, hash: 'cd'.repeat(32), prev: 'ef'.repeat(32), time: 1_790_000_000 + h * 60, payments: h % 3, proofBytes: 60_412, verifyMs: 18, fees: '10000', txs: h % 3 ? [{ id: ID }] : [], mints: [{ lamports: '1500000000' }], unshields: [{ dest: 'So11111111111111111111111111111111111111112', lamports: '250000000' }] });
// With poison(text) every text in an answer becomes that text, to see where it ends up.
let bad = null;
const spoil = (v) => (typeof v === 'string' ? bad : Array.isArray(v) ? v.map(spoil) : v && typeof v === 'object' ? Object.fromEntries(Object.entries(v).map(([k, x]) => [k, spoil(x)])) : v);
export function fake() {
  const srv = http.createServer(async (req, res) => {
    let raw = '';
    for await (const c of req) raw += c;
    const body = raw ? JSON.parse(raw) : null;
    seen.push({ method: req.method, url: req.url, body, headers: req.headers });
    const send = (o, code = 200) => { if (bad && !body?.jsonrpc) o = spoil(o); res.writeHead(code, { 'content-type': 'application/json' }); res.end(JSON.stringify(o)); };
    const { pathname } = new URL(req.url, 'http://x');
    if (body?.jsonrpc) return send({ jsonrpc: '2.0', id: body.id, result: { getSlot: 4321, getVersion: { 'solana-core': '4.0.0' }, getGenesisHash: 'G'.repeat(32), getBalance: { value: 2_000_000_000 }, getLatestBlockhash: { value: { blockhash: 'So11111111111111111111111111111111111111112', lastValidBlockHeight: 99 } } }[body.method] ?? null });
    if (pathname === '/v1/health') return send({ ok: true });
    if (pathname === '/v1/stats') return send({ height: 7, blocks: 7, payments: 9, shielded: '12500000000', fee: '10000' });
    if (pathname === '/v1/blocks') return send({ blocks: [7, 6, 5].map(block) });
    if (pathname.startsWith('/v1/block/')) return pathname.endsWith('/7') ? send(block(7)) : send({ error: 'no such block' }, 404);
    if (pathname === `/v1/tx/${ID}`) return send({ id: ID, height: 7, time: 1_790_000_000, tachygrams: ['11'.repeat(32), '22'.repeat(32)] });
    if (pathname === '/v1/address') return send({ address: 'a'.repeat(3000), addressHex: 'aa'.repeat(1507), depositHex: 'dd'.repeat(67) });
    if (pathname === '/v1/balance') return send({ spendable: '3250000000', pending: '100000000', history: [{ id: ID, kind: 'in', lamports: '3250000000', height: 6, memo: 'for lunch' }] });
    if (pathname === '/v1/send') return send({ id: ID, proofMs: 412, proofBytes: 71_020 });
    if (pathname === '/v1/unshield') return send({ error: 'Not enough private balance.' }, 400);
    if (pathname === '/info') return send({ program: 'ShieLdedPooLPQ11111111111111111111111111111', vault: '8WTsmKQaJKPBrJ1NCgXT5LFxVuvygw5LQqjEwognG7mb', reserve: 'CXGw7RcEpBt2j62BS4bzesXEnmSuC6X9AAkPBMpCkgCg', minLamports: '1000000' });
    if (pathname === '/reserve') return send({ vault: '8WTsmKQaJKPBrJ1NCgXT5LFxVuvygw5LQqjEwognG7mb', vaultBalance: '42000000000', wrapped: '40000000000', limits: { perTx: '5000000000', perDay: '50000000000', cap: '100000000000' }, attestors: { threshold: 2, total: 3 }, pausedDeposits: false });
    send({ error: 'not found' }, 404);
  });
  return new Promise((r) => srv.listen(0, '127.0.0.1', () => r({ url: `http://127.0.0.1:${srv.address().port}`, poison: (t) => { bad = t; }, close: () => srv.close() })));
}
