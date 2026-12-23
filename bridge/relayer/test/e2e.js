// End to end on two real local validators, with the relayer and attestors as separate processes.
//   [TEST_MONGO_URL=<local MongoDB>] VALIDATOR=<solana-test-validator> [CHAIN_VALIDATOR=<our fork's binary> SHIELD_CTL=<its shield-ctl>] npm run e2e
// Everything lives in a fresh temporary directory on this machine. No public network is contacted.
import { spawn, spawnSync } from 'node:child_process';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction } from '@solana/web3.js';
import * as P from '../src/program.js';
import { Chain } from '../src/chain.js';
import { MongoStore } from '../src/store.js';
import { SO, SOL } from './helpers.js';

const here = path.dirname(fileURLToPath(import.meta.url));
const VALIDATOR = process.env.VALIDATOR || 'solana-test-validator';
const CHAIN_VALIDATOR = process.env.CHAIN_VALIDATOR || VALIDATOR;
const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'bridge-e2e-'));
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const children = [];
const start = (name, cmd, args, env = {}) => {
  const log = fs.openSync(path.join(dir, `${name}.log`), 'a');
  const c = spawn(cmd, args, { stdio: ['ignore', log, log], env: { PATH: process.env.PATH, HOME: dir, ...env } });
  c.on('error', (e) => console.error(`${name}: ${e.message}`));
  children.push(c);
  return c;
};
const stop = () => children.forEach((c) => c.exitCode === null && c.kill('SIGKILL'));
const until = async (what, fn, seconds = 400) => {
  const t = Date.now();
  let last;
  while (Date.now() - t < seconds * 1000) { try { const v = await fn(); if (v) { console.log(`  ok  ${what} (${((Date.now() - t) / 1000).toFixed(1)}s)`); return v; } } catch (e) { last = e.message; } await sleep(500); }
  throw new Error(`timed out: ${what}${last ? ` (${last})` : ''}`);
};
const mongoUrl = process.env.TEST_MONGO_URL;
const codename = mongoUrl ? `e2e${Date.now()}` : 'zsol';
const b64 = (k) => JSON.stringify([...k.secretKey]);

async function send(chain, ixs, signers) {
  const { blockhash } = await chain.blockhash();
  const tx = new Transaction({ feePayer: signers[0].publicKey, recentBlockhash: blockhash }).add(...ixs);
  tx.sign(...signers);
  const sig = await chain.send(tx.serialize());
  await until(`finalized ${sig.slice(0, 12)}`, async () => { const s = await chain.status(sig); if (s?.err) throw new Error(JSON.stringify(s.err)); return s?.finalized; });
  return sig;
}

async function main() {
  const k = Object.fromEntries(['program', 'reserveProgram', 'authority', 'chainMint', 'payer', 'chainPayer', 'user', 'a1', 'a2', 'a3'].map((n) => [n, Keypair.generate()]));
  const program = k.program.publicKey.toBase58(), reserveProgram = k.reserveProgram.publicKey.toBase58();
  const reserve = P.vaultAddress(reserveProgram), supply = 1_000_000n * SOL;
  console.log(`work dir ${dir}`);
  start('mainnet', VALIDATOR, ['--ledger', `${dir}/mainnet`, '--rpc-port', '18899', '--faucet-port', '18900', '--gossip-port', '18001', '--dynamic-port-range', '18002-18030',
    '--mint', k.authority.publicKey.toBase58(), '--upgradeable-program', program, SO, k.authority.publicKey.toBase58(), '--quiet']);
  start('chain', CHAIN_VALIDATOR, ['--ledger', `${dir}/chain`, '--rpc-port', '28899', '--faucet-port', '28900', '--gossip-port', '28001', '--dynamic-port-range', '28002-28030',
    '--mint', k.chainMint.publicKey.toBase58(), '--upgradeable-program', reserveProgram, SO, k.authority.publicKey.toBase58(), '--quiet']);
  const mainnet = new Chain('http://127.0.0.1:18899'), chain = new Chain('http://127.0.0.1:28899');
  for (const [n, c] of [['mainnet side', mainnet], ['our chain side', chain]]) {
    await until(`${n} is up`, async () => (await c.blockHeight()) > 0, 180);
    console.log(`      version ${JSON.stringify(await c.call('getVersion'))}`);
  }

  const give = (from, to, lamports) => SystemProgram.transfer({ fromPubkey: from.publicKey, toPubkey: to.publicKey, lamports });
  await send(mainnet, [give(k.authority, k.payer, 5n * SOL), give(k.authority, k.user, 50n * SOL)], [k.authority]);
  await send(chain, [give(k.chainMint, k.chainPayer, 5n * SOL), give(k.chainMint, k.authority, 5n * SOL),
    SystemProgram.transfer({ fromPubkey: k.chainMint.publicKey, toPubkey: reserve, lamports: supply + 890_880n })], [k.chainMint]);
  const admin = (...args) => {
    const r = spawnSync(process.execPath, [`${here}/../src/admin.js`, ...args], { encoding: 'utf8', timeout: 400_000,
      env: { PATH: process.env.PATH, BRIDGE_MAINNET_RPC: mainnet.url, BRIDGE_CHAIN_RPC: chain.url, BRIDGE_PROGRAM_ID: program, BRIDGE_RESERVE_PROGRAM_ID: reserveProgram, BRIDGE_ADMIN_KEY: b64(k.authority) } });
    return { code: r.status, out: r.stdout + r.stderr };
  };
  const init = ['init', k.authority.publicKey.toBase58(), '86400', ...[10n, 20n, 40n].map((n) => String(n * SOL)), '0', '2', [k.a1, k.a2, k.a3].map((a) => a.publicKey.toBase58()).join()];
  assert.match(admin(...init).out, /would succeed\nnot sent/);
  assert.match(admin('show').out, /not initialised/);
  const done = admin(...init, '--send');
  assert.equal(done.code, 0, done.out);
  assert.match(admin(...init).out, /would fail, AlreadyInitialized/);
  const initReserve = [...init]; initReserve[3] = String(1000n * SOL); initReserve[4] = String(1000n * SOL); initReserve[5] = String(2n ** 63n); initReserve[6] = String(supply);
  const doneReserve = admin(...initReserve, '--reserve', '--send');
  assert.equal(doneReserve.code, 0, doneReserve.out);
  console.log('  ok  admin tool: dry run sends nothing, init lands, second init refused');

  // Two of three attestors run; the third stays down for the whole test.
  const node = process.execPath;
  [k.a1, k.a2].forEach((a, i) => start(`attestor${i + 1}`, node, [`${here}/../src/attestor-server.js`], {
    BRIDGE_MAINNET_RPC: mainnet.url, BRIDGE_CHAIN_RPC: chain.url, BRIDGE_PROGRAM_ID: program, BRIDGE_RESERVE_PROGRAM_ID: reserveProgram, BRIDGE_ATTESTOR_KEY: b64(a), BRIDGE_ATTESTOR_PORT: String(18951 + i), PROJECT_CODENAME: codename }));
  const env = {
    BRIDGE_MAINNET_RPC: mainnet.url, BRIDGE_CHAIN_RPC: chain.url, BRIDGE_PROGRAM_ID: program, BRIDGE_RESERVE_PROGRAM_ID: reserveProgram,
    BRIDGE_MAINNET_PAYER_KEY: b64(k.payer), BRIDGE_CHAIN_PAYER_KEY: b64(k.chainPayer),
    BRIDGE_ATTESTOR_URLS: 'http://127.0.0.1:18953,http://127.0.0.1:18951,http://127.0.0.1:18952',
    ...(mongoUrl ? { MONGO_URL: mongoUrl, MONGO_DB: 'bridge_e2e', PROJECT_CODENAME: codename } : { BRIDGE_DATA_DIR: `${dir}/data` }), BRIDGE_PORT: '18950', BRIDGE_POLL_MS: '1000' };
  const get = (p) => fetch(`http://127.0.0.1:18950${p}`).then((r) => r.json());

  // Without its settings the relayer must sit still.
  const idle = start('idle', node, [`${here}/../src/main.js`], { ...env, BRIDGE_RESERVE_PROGRAM_ID: '' });
  await until('unconfigured relayer reports what is missing', async () => (await get('/health')).missing.includes('BRIDGE_RESERVE_PROGRAM_ID'));
  idle.kill('SIGKILL'); await sleep(500);

  let relayer = start('relayer', node, [`${here}/../src/main.js`], env);
  await until('relayer is healthy', async () => (await get('/health')).ok);

  const dest = Keypair.generate();
  const peek = mongoUrl && await MongoStore.open(mongoUrl, codename, 'bridge_e2e');
  const signedCredit = async () => (peek ? (await peek.all('deposits')).some((d) => d.inflight)
    : fs.existsSync(`${dir}/data/bridge.journal`) && fs.readFileSync(`${dir}/data/bridge.journal`, 'utf8').includes('"inflight":{'));
  await send(mainnet, [P.depositIx(program, { depositor: k.user.publicKey, lamports: 9n * SOL, dest: dest.publicKey })], [k.user]);
  // Kill it hard as soon as a signed credit is on disk, then start again.
  await until('credit signed and saved', signedCredit);
  relayer.kill('SIGKILL'); console.log('  --  relayer killed with SIGKILL'); await sleep(1000);
  relayer = start('relayer', node, [`${here}/../src/main.js`], env);
  await until('deposit credited on our chain', async () => (await chain.account(dest.publicKey))?.lamports === 9n * SOL);
  await until('report shows the credit', async () => (await get('/reserve')).credited === String(9n * SOL));

  // On our fork: a format 2 transaction to the reserve, sent with the fork's own tool, must not stop the scan.
  const odd = process.env.SHIELD_CTL ? 1n : 0n;
  if (odd) {
    const file = path.join(dir, 'mint.json');
    fs.writeFileSync(file, b64(k.chainMint), { flag: 'wx', mode: 0o600 });
    const x = spawnSync(process.env.SHIELD_CTL, ['--url', chain.url, 'transfer', file, reserve.toBase58(), String(odd)], { encoding: 'utf8', timeout: 120_000 });
    assert.equal(x.status, 0, x.stdout + x.stderr);
    await until('format 2 transaction read and held', async () => (await get('/reserve')).held.unrouted === String(odd));
  }
  const home = Keypair.generate();
  const ret = await send(chain, [SystemProgram.transfer({ fromPubkey: dest.publicKey, toPubkey: reserve, lamports: 4n * SOL }), new TransactionInstruction({
    programId: new PublicKey('MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr'), keys: [], data: Buffer.from(P.returnMemo(codename, home.publicKey.toBase58())) })], [dest]);
  await until('return released on the mainnet side', async () => (await mainnet.account(home.publicKey))?.lamports === 4n * SOL);
  const rep = await until('report settles', async () => { const r = await get('/reserve'); return r.released === String(4n * SOL) && r.unread.length === 0 && r; });
  await sleep(5000);
  assert.equal((await chain.account(dest.publicKey)).lamports, 5n * SOL - 5000n, 'credited exactly once');
  assert.equal((await mainnet.account(home.publicKey)).lamports, 4n * SOL, 'released exactly once');
  assert.equal(rep.vaultBalance, String(5n * SOL));
  assert.deepEqual([rep.credited, rep.wrapped, rep.reserveSupply, rep.problems], [String(9n * SOL), String(5n * SOL - odd), String(supply), []]);
  assert.ok(rep.backed && rep.fullyBacked);

  // Replay the same withdrawal on the real chain with genuine attestor signatures.
  const id = P.withdrawalId(await chain.genesisHash(), ret, '0');
  await assert.rejects(send(mainnet, [P.releaseIx(program, { payer: k.payer.publicKey, id, dest: home.publicKey, lamports: 4n * SOL, attestors: [k.a1.publicKey, k.a2.publicKey] })], [k.payer, k.a1, k.a2]), /0x10/);
  console.log('  ok  replay refused by the program (custom error 0x10, AlreadyReleased)');
  console.log(JSON.stringify(rep, null, 2));
  console.log(JSON.stringify(await get(`/transfer/${ret}`)));
  console.log('END TO END PASSED');
}
main().then(() => { stop(); process.exit(0); }, (e) => { console.error(`FAILED ${e.stack}\nlogs in ${dir}`); stop(); process.exit(1); });
for (const s of ['SIGINT', 'SIGTERM']) process.on(s, () => { stop(); process.exit(1); });
