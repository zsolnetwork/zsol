// The real payout code against a real local validator: SPL token, three Streamflow accounts loaded at genesis, a claim, a crash and a resume,
// and mining memos. Local only. Needs solana-test-validator (SOLANA_TEST_VALIDATOR or on the PATH).
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { spawn } from 'node:child_process';
import { randomBytes } from 'node:crypto';
import * as T from '../../web/client/tx.js';
import { Outbox, Rpc, tokenAccount } from '../src/chain.js';
import { Rewards } from '../src/rewards.js';
import { FileStore } from '../src/store.js';
import { dayOf } from '../src/miner.js';
import { LENGTH, PART, STREAMFLOW, TOKEN, conf, holding, mintBytes, person, plan, tmp } from './help.js';

const dir = tmp(); const sleep = (ms) => new Promise((r) => { setTimeout(r, ms); }); const until = async (f, what, ms = 90_000) => { const t = Date.now(); for (;;) { const v = await f().catch(() => null); if (v) return v; if (Date.now() - t > ms) throw new Error(`timed out: ${what}`); await sleep(700); } };
const [reward, miner, mint, ...locks] = await Promise.all(Array.from({ length: 6 }, person)); const now = Date.now(); const start = Math.floor(now / 1000) - 3 * 86_400;
const save = (address, owner, data) => { const f = path.join(dir, `${address}.json`); fs.writeFileSync(f, JSON.stringify({ pubkey: address, account: { lamports: 10_000_000, data: [data.toString('base64'), 'base64'], owner, executable: false, rentEpoch: 0 } })); return ['--account', address, f]; };
const handed = (PART[0] / BigInt(LENGTH)) * 200_000n; const lockAt = plan({ recipient: reward.address, mint: mint.address, at: start, withdrawn: [handed, 0n, 0n] });
const args = ['--ledger', path.join(dir, 'ledger'), '--reset', '--quiet', '--rpc-port', '18699', '--faucet-port', '18697', '--gossip-port', '18601', '--dynamic-port-range', '18602-18640', ...locks.flatMap((l, i) => save(l.address, STREAMFLOW, lockAt[i])), ...save(mint.address, TOKEN, mintBytes(10n ** 15n, 6)), ...save(await tokenAccount(reward.address, mint.address, TOKEN), TOKEN, holding(mint.address, reward.address, handed))];
const child = spawn('nice', ['-n', '5', process.env.SOLANA_TEST_VALIDATOR || 'solana-test-validator', ...args], { stdio: 'ignore' }); process.on('exit', () => { child.kill('SIGKILL'); fs.rmSync(dir, { recursive: true, force: true }); });
const rpc = new Rpc('http://127.0.0.1:18699'); await until(() => rpc.call('getHealth'), 'validator'); await until(() => rpc.call('requestAirdrop', [reward.address, 1e9]), 'faucet'); await until(async () => (await rpc.call('getBalance', [reward.address, { commitment: 'finalized' }])).value > 0, 'airdrop');

const c = conf({ tokenCa: mint.address, locks: locks.map((l) => l.address), rewardKey: reward.key }); let store = new FileStore(path.join(dir, 'store')); const day = dayOf(now - 86_400_000);
for (let n = 1; n <= 20; n++) { const w = n <= 2 ? miner.address : (await person()).address; await store.insert('tests', { id: `t${n}`, n, key: `k${n}`, hash: `h${n}`, slot: `s${n}`, wallet: w, account: w, day, at: now - 86_400_000 }); }
let r = new Rewards({ config: c, store, rpc }); const s = await r.status(); assert.ok(s.released > 0n); console.log(`lock read from the validator: released ${s.released / s.unit}, handed over ${s.withdrawn / s.unit}`);
// closing needs ten minutes of a new day; move the clock if the test runs just after midnight
assert.ok(await new Rewards({ config: c, store, rpc, now: () => Math.max(Date.now(), Date.parse(`${dayOf(now)}T00:10:01Z`)) }).closeDays() >= 1);
const claim = await r.claim(miner.address); console.log(`day ${day} closed, miner claims ${claim.amount}`); const want = BigInt(claim.amount); assert.ok(want > 0n);
// stop right after the transaction is stored and sent, then carry on from the files alone
await r.settle(); assert.equal(await store.count('attempts'), 1); await store.close(); store = new FileStore(path.join(dir, 'store')); r = new Rewards({ config: c, store, rpc });
await until(async () => { await r.settle(); return (await store.count('done')) === 1; }, 'claim');
const ata = await tokenAccount(miner.address, mint.address, TOKEN); const got = async () => (await rpc.account(ata)).data.readBigUInt64LE(64); assert.equal(await got(), want); for (let i = 0; i < 3; i++) await r.settle(); assert.equal(await got(), want); assert.equal(await store.count('attempts'), 1);
console.log(`paid once: ${want} units reached the miner, one transaction, ${(await store.get('done', `claim:${claim.id}`)).signature}`);
const box = new Outbox({ store, rpc, secret: reward.secret }); const text = JSON.stringify({ p: c.tick, op: 'test', n: 1, rule: 'K1.check', hash: randomBytes(32).toString('hex') }); await until(() => box.step('memo:1', async () => [T.memo(text)]), 'memo');
const tx = await rpc.call('getTransaction', [(await store.get('done', 'memo:1')).signature, { commitment: 'finalized', maxSupportedTransactionVersion: 0 }]); assert.ok(tx.meta.err === null && tx.meta.logMessages.some((l) => l.includes(c.tick))); console.log('memo is on chain:', tx.meta.logMessages.find((l) => l.includes(c.tick)).slice(0, 140));
console.log('payout e2e ok'); process.exit(0);
