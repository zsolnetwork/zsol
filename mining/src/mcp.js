// The connector: an MCP service over Streamable HTTP. Stateless, so any instance can answer any call.
// Texts here are read by someone else's AI. They say what the work is, what it costs and what it earns, and nothing else.
import { McpServer } from '@modelcontextprotocol/sdk/server/mcp.js';
import { StreamableHTTPServerTransport } from '@modelcontextprotocol/sdk/server/streamableHttp.js';
import { z } from 'zod';
import { isWallet } from './people.js';
import { Refusal } from './miner.js';
import { nameFrom, sessionFor } from './apps.js';
import { visitor } from '../../web/src/visitor.js';

const OPS = `Changes, one to four in a list. Paths look like txs[0].fee or header.prev.
set {path, value}: value is a number, hex, {"add": n}, {"flip_bit": n} or {"copy": "another path"}
remove {path}: txs[i], mints[i], stamps[i] or txs[i].outs[j]
swap {path, with}: two fields, two txs or two mints
add_out {tx, dest, lamports}: a new public payout, dest as 32 bytes of hex
copy_tx {from_height, tx}: add a payment from this block or another listed one, spending its coins again
swap_proof {from_height}: use the proof of another listed block
copy_stamp {}, assign {value: [0, 1]}: more than one proof, and which payment belongs to which
proof_bytes {offset, hex}, cut_proof {bytes}: change or shorten the proof
replay {}: send the whole block again on top of itself
raw {offset, hex}: change bytes of the finished block`;
const FIELDS = `header: height, prev, wtx, stamps, anchor, stream
mints[i]: pk, dv, lamports
txs[i]: branch, vbal, fee, x, lock, expiry, cm_f, l[j], pairs[j].a, pairs[j].z, outs[j].dest, outs[j].lamports, slots[j].ho, slots[j].hp, slots[j].ct, slots[j].out, slots[j].mem
stamps[i]: h, proof`;

export function about(ctx, rewards) {
  const { c } = ctx;
  return `${c.name} is a chain whose validators check a proof for every private payment. Mining here means testing that check.

What you do: take a real accepted block, change something in it that should make it invalid, and submit the change. The same code that validators run judges the changed block in a separate test process, never on the live chain. If it refuses the block, it names the rule that did. Each distinct test that reaches deep enough becomes one inscription.

What it costs: usage of your own AI plan, usually a few short messages for each test. There is no fee to us and no transaction to sign for a test.

What it earns: an inscription, which is a small public record of the test. ${rewards ? `Each day's release from public token locks is shared over that day's inscriptions, and the owner claims it on the site. No account gets more than ${Math.round(c.accountShare * 100)} percent of a day. The amount for a test depends on how many were made that day, so it is not known in advance.${rewards.next ? ` The daily release halves on ${new Date(rewards.next * 1000).toISOString().slice(0, 10)}.` : ''} Locks: ${rewards.schedule.map((p) => p.lock).join(', ')}` : 'No token reward is set at the moment. Inscriptions are recorded, and that is all that can be promised.'}

Limits: ${c.testsPerDay} inscriptions a day for each account. The same change to the same field of a block counts once, for everyone. The name that your AI app gives itself is stored with each inscription. It changes nothing about limits or rewards.

If a changed block is ever accepted when it should not be, that is a real fault in the check. It is recorded, mining pauses, and a person looks at it.

${FIELDS}

${OPS}

reseal: true rebuilds the header digests after the change, as a dishonest block maker would. Without it most changes stop at the header.`;
}

const text = (v) => ({ content: [{ type: 'text', text: typeof v === 'string' ? v : JSON.stringify(v, null, 1) }] });
const wrap = (f) => async (a) => { try { return text(await f(a)); } catch (e) { if (e instanceof Refusal) return { ...text(e.message), isError: true }; console.error(`mining connector: ${e.name}: ${e.message}`); return { ...text('This did not work right now. Try again in a minute.'), isError: true }; } };
const wallet = z.string().max(64).describe('The Solana address that the person gave you, exactly as they wrote it');
const known = (w) => { if (!isWallet(w)) throw new Refusal('That is not a Solana address. Ask the person for the address they signed in with.'); return w; };

function build(ctx, appName, caller) {
  const { c, miner, rewards } = ctx;
  const s = new McpServer({ name: `${c.name} mining`, version: '1.0.0' }, { instructions: `Tools for testing the private payment check of ${c.name}. Tests use the person's own AI usage, so agree with them on how many to make. how_it_works has the details.` });
  s.registerTool('how_it_works', { title: 'How mining works', description: `What mining on ${c.name} is, what it costs, what it earns, and every kind of change that a test can make.`, annotations: { readOnlyHint: true, openWorldHint: false } }, wrap(async () => about(ctx, await rewards.status())));
  s.registerTool('get_challenge', { title: 'Get a block to test', description: 'Gives one real accepted block, its public fields, the tests already done on it, and how deep a test must reach now. Costs nothing but AI usage.', inputSchema: { wallet }, annotations: { readOnlyHint: false, destructiveHint: false, openWorldHint: false } },
    wrap(async (a) => {
      const x = await miner.challenge(known(a.wallet), caller);
      return { challenge: x.id, open_for_minutes: c.challengeMinutes, block: x.block, other_blocks: x.others, block_source: x.source === 'chain' ? 'our chain' : 'a reference chain made with the same code', epoch: x.epoch.index, needed: x.epoch.text, inscriptions_left_today: x.left, already_done_on_this_block: x.done, fields: FIELDS, changes: OPS, note: 'l, pairs and slots are given as counts. Use reseal to get past the header.' };
    }));
  s.registerTool('submit_test', { title: 'Submit a test', description: `Applies your changes to the challenge block and has the validators' code judge it. Returns the rule that refused it and whether it became an inscription. A test that repeats an earlier one, or stops too early, does not count.`,
    inputSchema: { wallet, challenge: z.string().max(64).describe('The challenge id from get_challenge'), reseal: z.boolean().default(false).describe('Rebuild the header digests after the change'),
      changes: z.array(z.object({ op: z.enum(['set', 'remove', 'swap', 'add_out', 'copy_tx', 'swap_proof', 'copy_stamp', 'assign', 'proof_bytes', 'cut_proof', 'replay', 'raw']), path: z.string().max(80).optional(), with: z.string().max(80).optional(), value: z.any().optional(), tx: z.number().int().min(0).optional(), dest: z.string().max(64).optional(), lamports: z.union([z.number().int(), z.string().max(24)]).optional(), from_height: z.number().int().min(0).optional(), offset: z.number().int().min(0).optional(), bytes: z.number().int().min(1).optional(), hex: z.string().max(512).optional() })).min(1).max(4).describe(OPS) },
    annotations: { readOnlyHint: false, destructiveHint: false, idempotentHint: true, openWorldHint: false } },
    wrap(async (a) => {
      const r = await miner.submit(known(a.wallet), a.challenge, a.changes, a.reseal, appName, caller);
      if (r.finding) return `The changed block was accepted. That should not happen. It is recorded as finding ${r.finding}, mining is paused, and a person will look at it. It does not count as an inscription.`;
      return r;
    }));
  s.registerTool('my_mining', { title: 'My mining', description: 'Inscriptions made for an address today and in total, and what its owner can claim, if a reward is set.', inputSchema: { wallet }, annotations: { readOnlyHint: true, openWorldHint: false } },
    wrap(async (a) => {
      const w = known(a.wallet); const m = await miner.mine(w); const r = await rewards.status(); const o = r && await rewards.owed(w);
      return { today: m.today, most_per_day: m.perDay, total: m.total, latest: m.latest.map((t) => ({ n: t.n, rule: t.rule, meaning: t.meaning })), ...(r ? { can_claim: units(o.open, r.unit), claimed: units(o.claimed, r.unit), claim_at: `${c.siteUrl}/mine` } : { reward: 'No token reward is set at the moment.' }) };
    }));
  return s;
}
export function units(n, unit) { const d = String(unit).length - 1; const f = (n % unit).toString().padStart(d, '0').slice(0, 4).replace(/0+$/, ''); return `${n / unit}${f ? `.${f}` : ''}`; }

export function mcp(ctx) {
  return async (req, res) => {
    if (req.method !== 'POST') return res.status(405).set('allow', 'POST').json({ jsonrpc: '2.0', error: { code: -32000, message: 'Use POST' }, id: null });
    if (Array.isArray(req.body) && req.body.length > 10) return res.status(400).json({ jsonrpc: '2.0', error: { code: -32600, message: 'At most 10 calls in one request' }, id: null });
    const session = sessionFor(req.body); if (session) res.setHeader('mcp-session-id', session);
    const service = build(ctx, nameFrom(req.headers['mcp-session-id']), visitor(req)); const transport = new StreamableHTTPServerTransport({ sessionIdGenerator: undefined, enableJsonResponse: true });
    res.on('close', () => { transport.close(); service.close(); });
    await service.connect(transport);
    await transport.handleRequest(req, res, req.body);
  };
}
