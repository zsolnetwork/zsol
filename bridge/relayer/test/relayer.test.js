// The relayer against two in-process Solana VMs. Only the RPC transport is replaced, by VmChain
// below; the escrow program, the system program and every signature check are real.
import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { Transaction, TransactionInstruction } from '@solana/web3.js';
import bs58 from 'bs58';
import { bridge, Vm, P, SOL, DAY, Keypair, PublicKey, SystemProgram } from './helpers.js';
import { Chain, flatten } from '../src/chain.js';
import { FileStore, MongoStore } from '../src/store.js';
import { Attestor } from '../src/attestor.js';
import { Relayer } from '../src/relayer.js';
import { createKeyFile, parseKey } from '../src/keys.js';

const CODE = 'zsol';
const MEMO = 'MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr';
class Crash extends Error { crash = true; }

class VmChain {
  height = 1000;
  constructor(vm) { this.vm = vm; this.genesis = Keypair.generate().publicKey.toBase58(); this.sent = 0; this.hook = () => {}; }
  async genesisHash() { return this.genesis; }
  async rentMin(n) { return this.vm.svm.minimumBalanceForRentExemption(BigInt(n)); }
  async blockHeight() { return this.height; }
  async blockhash() { this.vm.svm.expireBlockhash(); return { blockhash: this.vm.svm.latestBlockhash(), lastValidBlockHeight: this.height + 150 }; }
  async account(a) { return this.vm.account(a); }
  async signaturesFor(address, until) {
    const hits = this.vm.history.filter((h) => h.raw.transaction.message.accountKeys.includes(String(address)));
    return hits.slice(hits.findIndex((h) => h.signature === until) + 1).map((h) => ({ signature: h.signature, err: null }));
  }
  async tx(sig) { const h = this.vm.history.find((x) => x.signature === sig); return h ? flatten(sig, h.raw) : null; }
  async status(sig) { return this.vm.history.some((h) => h.signature === sig) ? { err: null, finalized: true } : null; }
  async supply() { return SUPPLY * 2n; }
  async send(raw) {
    this.sent++;
    const r = this.vm.raw(raw);
    if (!r.ok) throw new Error(`sendTransaction: ${r.error}`);
    return r.signature;
  }
}
/** Counts every call that can be interrupted and crashes on the chosen one, before or after it acts. */
const failpoint = (target, names, state) => new Proxy(target, {
  get(t, k) {
    const v = Reflect.get(t, k);
    if (typeof v !== 'function') return v;
    if (!names.includes(k)) return v.bind(t);
    return async (...a) => {
      const n = state.n++;
      if (n === state.at && !state.after) throw new Crash('before');
      const r = await v.apply(t, a);
      if (n === state.at && state.after) throw new Crash('after');
      return r;
    };
  },
});

const SUPPLY = 1_000_000n * SOL;
const OPEN = { perTx: 1000n * SOL, perDay: 10_000n * SOL, cap: 2n ** 63n };

async function world({ share = 100, limits } = {}) {
  const b = bridge(limits && { limits });
  const r = bridge({ limits: OPEN, supply: SUPPLY, attestors: b.attestors });
  const other = r.vm;
  const chainPayer = other.wallet(), user = other.wallet();
  const mainnet = new VmChain(b.vm), chain = new VmChain(other);
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'bridge-'));
  const w = { b, r, other, chainPayer, user, mainnet, chain, dir, clock: 1_800_000_000_000 };
  w.attestors = b.attestors.map((keypair) => new Attestor({ keypair, mainnet, chain, program: b.program, reserveProgram: r.program, codename: CODE }));
  w.open = (o = {}) => new Relayer({ store: new FileStore(dir), mainnet, chain, program: b.program, reserveProgram: r.program, chainPayer, mainnetPayer: b.payer,
    attestors: w.attestors, codename: CODE, userDailyPercent: share, log: () => {}, now: () => w.clock, ...o });
  w.run = async (x, n = 4) => { for (let i = 0; i < n; i++) { await x.cycle(); w.clock += 61_000; } return x; };
  w.giveBack = (lamports, dest, { memo = P.returnMemo(CODE, dest), from = user, before = false } = {}) => {
    const t = SystemProgram.transfer({ fromPubkey: from.publicKey, toPubkey: r.vault, lamports });
    const m = new TransactionInstruction({ programId: new PublicKey(MEMO), keys: [], data: Buffer.from(memo) });
    const x = other.send(before ? [m, t] : [t, m], [from]);
    assert.ok(x.ok, x.error);
    return x.signature;
  };
  return w;
}
const fresh = () => Keypair.generate().publicKey;

test('round trip: deposit is credited once, return is released once, report balances', async () => {
  const w = await world();
  const dest = fresh(), home = fresh();
  assert.ok(w.b.deposit(9n * SOL, dest).ok);
  const r = await w.run(w.open());
  assert.equal(w.other.balance(dest), 9n * SOL);
  w.giveBack(4n * SOL, home.toBase58());
  await w.run(r);
  assert.equal(w.b.vm.balance(home), 4n * SOL);
  const rep = await r.report();
  assert.deepEqual([rep.vaultBalance, rep.credited, rep.returned, rep.released, rep.wrapped, rep.backed, rep.fullyBacked],
    [String(5n * SOL), String(9n * SOL), String(4n * SOL), String(4n * SOL), String(5n * SOL), true, true]);
  const sent = [w.chain.sent, w.mainnet.sent];
  await w.run(r);
  assert.deepEqual([w.chain.sent, w.mainnet.sent], sent, 'nothing is sent again');
});

test('finished transfers leave no names and no amounts behind, in the store or in the log', async () => {
  const lines = [], w = await world({ share: 50 }), home = fresh(), dest = fresh();
  w.b.deposit(9n * SOL, dest); const r = await w.run(w.open({ log: (x) => lines.push(x) }));
  assert.deepEqual((({ from, dest: d, lamports, inflight, status }) => [from, d, lamports, inflight, status])((await r.store.all('deposits'))[0]), [null, null, null, null, 'credited']);
  w.giveBack(4n * SOL, home.toBase58()); await w.run(r);
  assert.equal((await r.store.all('withdrawals'))[0].lamports, String(4n * SOL), 'still counts towards the share of today');
  w.clock += 86_400_000; await w.run(r);
  const [d] = await r.store.all('withdrawals'); assert.deepEqual([d.from, d.dest, d.lamports, d.inflight, d.status], [null, null, null, null, 'released']);
  const text = lines.join('\n'); for (const x of [home.toBase58(), dest.toBase58(), String(4n * SOL), String(9n * SOL)]) assert.ok(!text.includes(x), text);
  r.lastFull = 0; await w.run(r); assert.equal(w.b.vm.balance(home), 4n * SOL, 'a full rescan pays nothing again');
});

test('two deposits in one transaction are two credits', async () => {
  const w = await world();
  const x = fresh(), y = fresh();
  const ix = (dest, lamports) => P.depositIx(w.b.program, { depositor: w.b.user.publicKey, lamports, dest });
  assert.ok(w.b.vm.send([ix(x, SOL), ix(y, 2n * SOL), ix(x, SOL)], [w.b.user]).ok);
  await w.run(w.open());
  assert.equal(w.other.balance(x), 2n * SOL);
  assert.equal(w.other.balance(y), 2n * SOL);
});

test('crash before and after every single write and network call, then restart', { timeout: 300_000 }, async () => {
  let points = 0;
  for (const after of [false, true]) for (let at = 0; ; at++) {
    const w = await world();
    const dest = fresh(), home = fresh();
    w.b.deposit(9n * SOL, dest);
    const state = { n: 0, at, after };
    const names = ['insert', 'update', 'get', 'all', 'send', 'tx', 'status', 'account', 'signaturesFor', 'blockhash', 'blockHeight'];
    const boot = () => w.open({ store: failpoint(new FileStore(w.dir), names, state), mainnet: failpoint(w.mainnet, names, state), chain: failpoint(w.chain, names, state) });
    let crashed = false, returned = false, r = boot();
    for (let i = 0; i < 14; i++) {
      try { await r.cycle(); } catch (e) { if (!e.crash) throw e; crashed = true; r = boot(); }
      w.clock += 61_000;
      if (!returned && w.other.balance(dest) > 0n) { w.giveBack(4n * SOL, home.toBase58()); returned = true; }
      if (i === 6) { w.chain.height += 1000; w.mainnet.height += 1000; }
    }
    assert.equal(w.other.balance(dest), 9n * SOL, `credit, crash at ${at} after=${after}`);
    assert.equal(w.b.vm.balance(home), 4n * SOL, `release, crash at ${at} after=${after}`);
    state.at = -1;
    const rep = await r.report();
    assert.equal(rep.credited, String(9n * SOL)); assert.equal(rep.released, String(4n * SOL)); assert.ok(rep.fullyBacked);
    if (!crashed) break;
    points++;
  }
  console.log(`# ${points} crash points`);
  assert.ok(points > 60);
});

test('losing the whole database does not pay anyone twice', async () => {
  const w = await world();
  const dest = fresh(), home = fresh();
  w.b.deposit(9n * SOL, dest);
  const r = await w.run(w.open());
  w.giveBack(4n * SOL, home.toBase58());
  await w.run(r);
  const sent = [w.chain.sent, w.mainnet.sent];
  fs.rmSync(path.join(w.dir, 'bridge.journal'));
  const again = await w.run(w.open());
  assert.deepEqual([w.chain.sent, w.mainnet.sent], sent);
  assert.equal(w.other.balance(dest), 9n * SOL);
  assert.equal(w.b.vm.balance(home), 4n * SOL);
  assert.equal((await again.report()).released, String(4n * SOL));
});

test('two relayers running at once credit and release once', async () => {
  const w = await world();
  const dir2 = fs.mkdtempSync(path.join(os.tmpdir(), 'bridge-'));
  const dest = fresh(), home = fresh();
  w.b.deposit(9n * SOL, dest);
  const r1 = w.open(), r2 = w.open({ store: new FileStore(dir2) });
  for (let i = 0; i < 4; i++) { await Promise.all([r1.cycle(), r2.cycle()]); w.clock += 61_000; }
  assert.equal(w.other.balance(dest), 9n * SOL);
  w.giveBack(4n * SOL, home.toBase58());
  for (let i = 0; i < 6; i++) { await Promise.all([r1.cycle(), r2.cycle()]); w.clock += 61_000; w.chain.height += 200; w.mainnet.height += 200; }
  assert.equal(w.b.vm.balance(home), 4n * SOL);
  assert.equal((await r2.report()).released, String(4n * SOL));
});

test('dust on the record address neither blocks nor fakes a credit', async () => {
  const w = await world();
  const dest = fresh();
  const d = w.b.deposit(2n * SOL, dest);
  const record = P.recordAddress(w.r.program, P.creditId(w.mainnet.genesis, w.b.program, d.signature, '0'));
  assert.ok(w.other.send(SystemProgram.transfer({ fromPubkey: w.user.publicKey, toPubkey: record, lamports: SOL }), [w.user]).ok);
  await w.run(w.open());
  assert.equal(w.other.balance(dest), 2n * SOL);
});

test('returns without a usable memo are held and shown, never released', async () => {
  const w = await world();
  w.b.deposit(20n * SOL, w.user.publicKey);
  const r = await w.run(w.open());
  const good = fresh().toBase58();
  w.giveBack(SOL, good, { memo: 'hello' });
  w.giveBack(SOL, good, { memo: 'zsol:unwrap:notanaddress' });
  w.giveBack(SOL, good, { memo: `other:unwrap:${good}` });
  w.giveBack(SOL, good, { memo: `zsol:unwrap:${good} ` });
  w.giveBack(SOL, good, { before: true });
  w.giveBack(999_999n, good);
  await w.run(r);
  assert.equal(w.b.vm.balance(good), 0n);
  assert.equal(w.mainnet.sent, 0);
  const rep = await r.report();
  assert.deepEqual(rep.held, { tooSmall: '999999', unrouted: String(5n * SOL) });
});

test('H3: coins that never came over the bridge are refused by every attestor', async () => {
  const w = await world();
  w.b.deposit(2n * SOL, fresh());
  const r = await w.run(w.open());
  const home = fresh();
  const signature = w.giveBack(3n * SOL, home.toBase58());
  await w.run(r);
  assert.equal(w.b.vm.balance(home), 0n);
  assert.equal(w.mainnet.sent, 0);
  // A dishonest relayer that skips its own check gets no signature either.
  for (const a of w.attestors) await assert.rejects(a.attest({ kind: 'release', signature, index: '0', payer: w.b.payer.publicKey.toBase58(),
    attestors: w.attestors.map((x) => x.address), blockhash: fresh().toBase58() }), /more than was ever credited/);
});

test('H3: one stray lamport sent to the reserve does not stop credits or releases', async () => {
  const w = await world();
  w.giveBack(1n, fresh().toBase58(), { memo: 'x' });
  const dest = w.user.publicKey, home = fresh(), before = w.other.balance(dest);
  w.b.deposit(9n * SOL, dest);
  const r = await w.run(w.open());
  assert.equal(w.other.balance(dest), before + 9n * SOL);
  w.giveBack(4n * SOL, home.toBase58());
  await w.run(r);
  assert.equal(w.b.vm.balance(home), 4n * SOL);
});

test('H3: a credit is signed only for a real finalized deposit the vault still covers', async () => {
  const w = await world();
  const [a, b] = w.attestors;
  const d = w.b.deposit(2n * SOL, fresh());
  const req = { kind: 'credit', signature: d.signature, index: '0', payer: w.chainPayer.publicKey.toBase58(), attestors: [a.address, b.address], blockhash: fresh().toBase58() };
  await a.attest(req);
  await assert.rejects(a.attest({ ...req, signature: bs58.encode(Buffer.alloc(64, 9)) }), /not finalized/);
  // A return shown as if it were a deposit.
  await assert.rejects(a.attest({ ...req, signature: w.giveBack(SOL, fresh().toBase58()) }), /not finalized/);
  // The vault already paid everything out: crediting old deposits again (new genesis, empty records) is refused.
  assert.ok(w.b.release({ lamports: 2n * SOL }).ok);
  await assert.rejects(a.attest(req), /refused/);
});

test('H3: a credit signature can never be used on mainnet', async () => {
  const w = await world();
  const [a, b] = [...w.attestors].sort((x, y) => (x.address < y.address ? -1 : 1));
  const dest = fresh();
  const d = w.b.deposit(2n * SOL, dest);
  const { blockhash } = await w.mainnet.blockhash();
  const names = [a.address, b.address], payer = w.b.payer.publicKey.toBase58();
  const sigs = await Promise.all([a, b].map((x) => x.attest({ kind: 'credit', signature: d.signature, index: '0', payer, attestors: names, blockhash })));
  const tx = P.releaseTx(w.r.program, { id: P.creditId(w.mainnet.genesis, w.b.program, d.signature, '0'), dest, lamports: 2n * SOL }, { payer, attestors: names, blockhash });
  sigs.forEach((s) => tx.addSignature(new PublicKey(s.attestor), Buffer.from(bs58.decode(s.signature))));
  tx.partialSign(w.b.payer);
  assert.equal(w.b.vm.raw(tx.serialize()).ok, false);
  assert.equal(w.b.vm.balance(dest), 0n);
  assert.throws(() => new Attestor({ keypair: Keypair.generate(), program: w.b.program, reserveProgram: w.b.program }), /different ids/);
  assert.throws(() => w.open({ reserveProgram: w.b.program }), /different ids/);
});

test('H2: a transaction no client can read is set aside, retried, and blocks nobody', async () => {
  const w = await world();
  w.b.deposit(9n * SOL, w.user.publicKey);
  const r = await w.run(w.open());
  const [x, y, z] = [fresh(), fresh(), fresh()];
  const odd = w.giveBack(SOL, x.toBase58());
  const plain = w.chain.tx.bind(w.chain);
  let mode = 'error';
  w.chain.tx = async (sig) => {
    if (sig !== odd || mode === 'ok') return plain(sig);
    if (mode === 'error') throw new Error('getTransaction: Transaction version (2) is not supported by the requesting client');
    if (mode === 'null') return null;
    return flatten(sig, { slot: 1, version: 3, transaction: { signatures: [sig], message: { somethingNew: true } }, meta: { err: null } });
  };
  w.giveBack(SOL, y.toBase58());
  await w.run(r);
  assert.equal(w.b.vm.balance(y), SOL, 'the return behind it goes through');
  assert.deepEqual((await r.report()).unread, [odd]);
  for (mode of ['null', 'shape']) await w.run(r, 2);
  w.giveBack(SOL, z.toBase58());
  await w.run(r);
  assert.equal(w.b.vm.balance(z), SOL);
  assert.equal(w.b.vm.balance(x), 0n);
  mode = 'ok'; w.clock += 3_600_000;
  await w.run(r);
  assert.equal(w.b.vm.balance(x), SOL, 'and it is paid once it can be read');
  assert.deepEqual((await r.report()).unread, []);
});

test('H2: the client asks for any version and reads format 2', async () => {
  const http = await import('node:http');
  let asked;
  const srv = http.createServer(async (req, res) => {
    let body = ''; for await (const c of req) body += c;
    asked = JSON.parse(body).params[1].maxSupportedTransactionVersion;
    const v2 = { slot: 5, version: 2, meta: { err: null, innerInstructions: [] }, transaction: { signatures: ['x'], message: { accountKeys: ['11111111111111111111111111111111', MEMO], instructions: [{ programIdIndex: 1, accounts: [], data: bs58.encode(Buffer.from('hi')) }] } } };
    res.end(JSON.stringify(asked >= 2 ? { result: v2 } : { error: { message: 'Transaction version (2) is not supported' } }));
  }).listen(0, '127.0.0.1');
  await new Promise((ok) => srv.once('listening', ok));
  const tx = await new Chain(`http://127.0.0.1:${srv.address().port}`).tx('ab'.repeat(32));
  srv.closeAllConnections(); srv.close();
  assert.equal(tx.ixs[0].data.toString(), 'hi');
});

test('H2: a format 2 return is released once, and no other spelling of its name is ever signed', async () => {
  const w = await world();
  w.b.deposit(9n * SOL, w.user.publicKey);
  const r = await w.run(w.open());
  const home = fresh();
  const plain = w.chain.tx.bind(w.chain);
  const signature = w.giveBack(2n * SOL, home.toBase58());
  // Give the transaction a format 2 name, and let the node answer to any spelling, as our fork does.
  const h = w.chain.vm.history.at(-1), name = 'ab01'.repeat(16);
  h.signature = name; h.raw.version = 2;
  const spellings = [name.toUpperCase(), 'AB01' + name.slice(4), signature, bs58.encode(Buffer.from(name, 'hex')), ` ${name}`];
  w.chain.tx = async (s) => (spellings.includes(s) || s === name ? flatten(s, h.raw) : plain(s));
  await w.run(r);
  assert.equal(w.b.vm.balance(home), 2n * SOL);
  const [a, b] = w.attestors;
  const req = { kind: 'release', index: '0', payer: w.b.payer.publicKey.toBase58(), attestors: [a.address, b.address], blockhash: fresh().toBase58() };
  w.giveBack(2n * SOL, fresh().toBase58()); // so that the totals would allow a second release
  await a.attest({ ...req, signature: name });
  for (const s of spellings) await assert.rejects(a.attest({ ...req, signature: s }), /canonical/);
  // The same for the older formats: only the first signature names the transaction.
  const old = w.giveBack(SOL, fresh().toBase58()), raw = w.chain.vm.history.at(-1).raw;
  w.chain.tx = async (s) => flatten(s, raw);
  await a.attest({ ...req, signature: old });
  await assert.rejects(a.attest({ ...req, signature: 'cd'.repeat(32) }), /canonical/);
});

test('M4: the report comes from the chains; wiping or forging the database changes no amount', async () => {
  const w = await world();
  const home = fresh();
  w.b.deposit(9n * SOL, w.user.publicKey);
  const r = await w.run(w.open());
  w.giveBack(4n * SOL, home.toBase58());
  await w.run(r);
  const amounts = ({ vaultBalance, deposited, credited, returned, released, pending, wrapped, backed, fullyBacked, reserveBalance }) => ({ vaultBalance, deposited, credited, returned, released, pending, wrapped, backed, fullyBacked, reserveBalance });
  const good = amounts(await r.report());
  assert.equal(good.credited, String(9n * SOL));
  const forged = new FileStore(fs.mkdtempSync(path.join(os.tmpdir(), 'bridge-')));
  await forged.insert('deposits', 'x', { status: 'credited', lamports: '1' });
  await forged.insert('withdrawals', 'y', { status: 'released', lamports: String(777n * SOL) });
  assert.deepEqual(amounts(await w.open({ store: forged }).report()), good);
  // Coins missing from the vault or the reserve show at once.
  const v = w.b.vm.account(w.b.vault);
  w.b.vm.set(w.b.vault, { ...v, lamports: v.lamports - SOL });
  assert.equal((await r.report()).backed, false);
  w.b.vm.set(w.b.vault, v);
  assert.equal((await r.report()).backed, true);
  const res = w.other.account(w.r.vault);
  w.other.set(w.r.vault, { ...res, lamports: res.lamports - 6n * SOL });
  const bad = await r.report();
  assert.equal(bad.backed, false); assert.match(bad.problems.join(), /reserve holds less/);
});

test('M5: one account gets its share of the day, others are not held up', async () => {
  const w = await world({ share: 25 }); // 25 percent of 25 SOL a day is 6.25
  for (let i = 0; i < 4; i++) w.b.deposit(20n * SOL, w.user.publicKey);
  const r = await w.run(w.open());
  const greedy = fresh(), others = [w.other.wallet(), w.other.wallet()], homes = [fresh(), fresh()];
  for (let i = 0; i < 6; i++) w.giveBack(4n * SOL, greedy.toBase58());
  // Another destination from the same sending account counts as the same person.
  const alias = fresh(); w.giveBack(4n * SOL, alias.toBase58());
  // A stranger sending dust to somebody's address must not use up that person's share.
  w.giveBack(1_000_000n, homes[0].toBase58(), { from: w.other.wallet() });
  others.forEach((from, i) => w.giveBack(8n * SOL, homes[i].toBase58(), { from }));
  await w.run(r);
  assert.equal(w.b.vm.balance(greedy), 4n * SOL);
  assert.equal(w.b.vm.balance(alias), 0n);
  assert.equal(w.b.vm.balance(homes[0]), 8n * SOL + 1_000_000n);
  assert.equal(w.b.vm.balance(homes[1]), 8n * SOL);
  // The rest follows on later days.
  for (let i = 0; i < 6; i++) { const t = w.b.vm.time() + DAY; w.b.vm.setTime(t); w.clock = Number(t) * 1000; await w.run(r); }
  assert.equal(w.b.vm.balance(greedy), 24n * SOL);
  assert.equal(w.b.vm.balance(alias), 4n * SOL);
});

test('a return through the program instruction is released once and not counted twice', async () => {
  const w = await world();
  const home = fresh();
  w.b.deposit(9n * SOL, w.user.publicKey);
  const r = await w.run(w.open());
  assert.ok(w.r.deposit(4n * SOL, home, w.user).ok);
  await w.run(r);
  assert.equal(w.b.vm.balance(home), 4n * SOL);
  const rep = await r.report();
  assert.equal(rep.returned, String(4n * SOL)); assert.equal(rep.held.unrouted, '0');
  // The transfer that funded the reserve at the start is not a return.
  await r.store.insert('withdrawals', 'funding', { status: 'unrouted', lamports: String(SUPPLY) });
  assert.equal((await r.report()).held.unrouted, '0');
  w.giveBack(7n, home.toBase58(), { memo: 'x' });
  await w.run(r);
  assert.equal((await r.report()).held.unrouted, '7');
});

test('pause, one release limit and daily limit make a return wait, then it goes through', async () => {
  const w = await world();
  const { b } = w;
  for (let i = 0; i < 4; i++) b.deposit(20n * SOL, w.user.publicKey);
  const r = await w.run(w.open());
  const homes = [fresh(), fresh(), fresh()];
  b.vm.send(P.pauseIx(b.program, b.admin.publicKey, 2), [b.admin]);
  for (const h of homes) w.giveBack(10n * SOL, h.toBase58());
  await w.run(r);
  assert.equal(w.mainnet.sent, 0);
  b.vm.send(P.pauseIx(b.program, b.admin.publicKey, 0), [b.admin]);
  await w.run(r);
  assert.equal(homes.filter((h) => b.vm.balance(h) === 10n * SOL).length, 2);
  const tomorrow = b.vm.time() + DAY;
  b.vm.setTime(tomorrow); w.clock = Number(tomorrow) * 1000;
  await w.run(r);
  assert.equal(homes.filter((h) => b.vm.balance(h) === 10n * SOL).length, 3);
});

test('attestors: a dead one and a lying one are routed around, two bad ones stop the release', async () => {
  const w = await world();
  w.b.deposit(9n * SOL, w.user.publicKey);
  const dead = { pubkey: async () => { throw new Error('down'); }, attest: async () => { throw new Error('down'); } };
  const liar = (a) => ({ pubkey: () => a.pubkey(), attest: async () => ({ attestor: a.address, signature: bs58.encode(Buffer.alloc(64, 3)) }) });
  const [x, y, z] = w.attestors;
  const home = fresh();
  const stuck = await w.run(w.open({ attestors: [dead, liar(y), z] }));
  w.giveBack(SOL, home.toBase58());
  await w.run(stuck);
  assert.equal(w.mainnet.sent, 0);
  await w.run(w.open({ attestors: [x, liar(y), z] }));
  assert.equal(w.b.vm.balance(home), SOL);
});

test('an attestor signs only what our chain shows, whatever the relayer claims', async () => {
  const w = await world();
  const home = fresh().toBase58();
  w.b.deposit(9n * SOL, w.user.publicKey);
  await w.run(w.open());
  const signature = w.giveBack(SOL, home);
  const [a, b] = w.attestors;
  const req = { kind: 'release', signature, index: '0', payer: w.b.payer.publicKey.toBase58(), attestors: [a.address, b.address], blockhash: fresh().toBase58() };
  const ok = await a.attest(req);
  // Extra fields asking for another destination or amount change nothing.
  assert.deepEqual(await a.attest({ ...req, dest: fresh().toBase58(), lamports: '99' }), ok);
  await assert.rejects(a.attest({ ...req, signature: bs58.encode(Buffer.alloc(64, 5)) }), /not finalized/);
  await assert.rejects(a.attest({ ...req, index: '1' }), /no valid return/);
  await assert.rejects(a.attest({ ...req, attestors: [b.address] }), /not in the requested set/);
  await assert.rejects(a.attest({ ...req, payer: a.address }), /never pays/);
  await assert.rejects(a.attest(null), /malformed/);
  const unrouted = w.giveBack(SOL, home, { memo: 'x' });
  await assert.rejects(a.attest({ ...req, signature: unrouted }), /no valid return/);
});

test('file store survives a torn last line and insert never overwrites', async () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'bridge-'));
  let s = new FileStore(dir);
  assert.equal(await s.insert('deposits', 'a', { v: '1' }), true);
  assert.equal(await s.insert('deposits', 'a', { v: '2' }), false);
  await s.close();
  fs.appendFileSync(path.join(dir, 'bridge.journal'), '["deposits","b",{"v"');
  s = new FileStore(dir);
  assert.deepEqual(await s.all('deposits'), [{ v: '1', id: 'a' }]);
  await s.insert('deposits', 'c', { v: '3' }); await s.close();
  assert.equal((await new FileStore(dir).all('deposits')).length, 2);
});

test('key files are created once and never overwritten; bad keys are not echoed', () => {
  const file = path.join(fs.mkdtempSync(path.join(os.tmpdir(), 'bridge-')), 'k.json');
  const address = createKeyFile(file);
  const bytes = fs.readFileSync(file);
  assert.throws(() => createKeyFile(file), { code: 'EEXIST' });
  assert.deepEqual(fs.readFileSync(file), bytes);
  assert.equal(fs.statSync(file).mode & 0o777, 0o600);
  assert.equal(parseKey(bytes.toString(), 'X').publicKey.toBase58(), address);
  assert.throws(() => parseKey('supersecretvalue', 'X'), (e) => !e.message.includes('supersecret'));
});

test('mongo store behaves the same', { skip: !process.env.TEST_MONGO_URL && 'set TEST_MONGO_URL to a local MongoDB' }, async () => {
  const code = `t${Date.now()}`;
  const s = await MongoStore.open(process.env.TEST_MONGO_URL, code, 'bridge_test');
  assert.equal(await s.insert('deposits', 'a', { v: '1' }), true);
  assert.equal(await s.insert('deposits', 'a', { v: '2' }), false);
  await s.update('deposits', 'a', { w: 1 });
  assert.deepEqual(await s.get('deposits', 'a'), { v: '1', w: 1, id: 'a' });
  await assert.rejects(s.update('deposits', 'zz', {}));
  const w = await world();
  const dest = fresh();
  w.b.deposit(2n * SOL, dest);
  await w.run(w.open({ store: s }));
  assert.equal(w.other.balance(dest), 2n * SOL);
  await s.close();
});
