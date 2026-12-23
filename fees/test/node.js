// The keeper and the burn figures over real RPC:  VALIDATOR=<solana-test-validator> node test/node.js
// Raydium's own wallet has to sign the move to a pool, so the coin grows up in the simulated chain and its accounts are
// handed to the validator.
import { spawn } from 'node:child_process';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
import { ComputeBudgetProgram, Connection, Transaction } from '@solana/web3.js';
import { feeVault } from '../src/index.js';
import { quoteFrom, readable } from '../src/quotes.js';
import { RENT_FUND, LOADER, amountIn, holding, openAccount, readLedger } from '../src/vault.js';
import { VAULT_CODE, programFiles, scene } from './sim.js';

const nap = (ms) => new Promise((r) => setTimeout(r, ms));

/** A validator that starts with everything `sim` holds. `installed` are fee vaults to have on chain, with their deployer. */
export async function startNode({ sim, installed, rich, port = 48899 }) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'fee-node-')), accounts = path.join(dir, 'accounts');
  fs.mkdirSync(accounts);
  const own = installed.flatMap(({ vault }) => [vault.program.toBase58(), vault.programData.toBase58()]), native = /^(NativeLoader|Sysvar)/;
  for (const id of sim.seen) {
    const a = sim.read(id);
    if (!a || a.executable || own.includes(id) || native.test(a.owner.toBase58()) || a.owner.equals(LOADER)) continue;
    // Written by hand because the last number is too large for JSON.stringify.
    fs.writeFileSync(path.join(accounts, `${id}.json`), `{"pubkey":"${id}","account":{"lamports":${a.lamports},"owner":"${a.owner}","executable":false,"space":${a.data.length},"rentEpoch":18446744073709551615,"data":["${a.data.toString('base64')}","base64"]}}`);
  }
  const log = fs.openSync(path.join(dir, 'log'), 'w'), args = ['--ledger', path.join(dir, 'ledger'), '--account-dir', accounts, '--mint', rich, '--rpc-port', port, '--faucet-port', port + 2, '--gossip-port', port + 100, '--dynamic-port-range', `${port + 101}-${port + 130}`, '--bind-address', '127.0.0.1', '--quiet',
    ...programFiles().flatMap(([id, file]) => ['--bpf-program', id, file]), ...installed.flatMap(({ vault, deployer }) => ['--upgradeable-program', vault.program, VAULT_CODE, deployer])].map(String);
  const child = spawn(process.env.VALIDATOR || 'solana-test-validator', args, { stdio: ['ignore', log, log] });
  const stop = () => { if (child.exitCode === null) child.kill('SIGKILL'); fs.rmSync(dir, { recursive: true, force: true }); };
  process.on('exit', stop);
  const url = `http://127.0.0.1:${port}`, rpc = new Connection(url, 'confirmed');
  for (let i = 0; i < 600 && child.exitCode === null; i++) { if (await rpc.getSlot('finalized').catch(() => 0)) return { url, rpc, stop, send: sender(rpc) }; await nap(1000); }
  throw new Error('the validator did not start');
}
const sender = (rpc) => async (people, instructions, commitment = 'confirmed') => {
  people = [people].flat();
  const at = await rpc.getLatestBlockhash(), tx = new Transaction({ feePayer: people[0].publicKey, recentBlockhash: at.blockhash }).add(ComputeBudgetProgram.setComputeUnitLimit({ units: 900_000 }), ...instructions.flat());
  tx.sign(...people);
  const signature = await rpc.sendRawTransaction(tx.serialize());
  const { value } = await rpc.confirmTransaction({ signature, ...at }, commitment);
  if (value.err) throw new Error(JSON.stringify(value.err));
  return signature;
};
/** The same trades as in the simulated chain, sent to the validator. */
export function onNode(sim, node) {
  const twin = Object.create(sim); let last;
  twin.do = (people, ...instructions) => { last = node.send(people, instructions.flat()); return last; };
  return twin;
}
/** Mainnet and the VM ask 2,575 lamports a byte, a fresh validator 6,960. Accounts made at the lower rate would be short. */
export const RENT = 6960;

async function main() {
  const quote = quoteFrom(process.env.QUOTE_MINT);
  const s = scene('bonded', { rentPerByte: RENT, quote }), { sim, vault, coin, trader, custodian, launcher, stranger, gas } = s;
  const node = await startNode({ sim, rich: launcher.publicKey, installed: [{ vault, deployer: launcher.publicKey }] }), { rpc, send } = node, live = onNode(sim, node);
  const has = async (id) => amountIn(await rpc.getAccountInfo(id)), book = async () => { const b = readLedger((await rpc.getAccountInfo(vault.ledger)).data), held = await has(vault.purse); return { ...b, held, income: held + b.withdrawn }; }, supply = async () => BigInt((await rpc.getTokenSupply(coin.mint)).value.amount);
  await live.trade(trader, coin, { buy: sim.q(90) });
  await live.trade(trader, coin, { sell: BigInt((await rpc.getTokenAccountBalance((await rpc.getTokenAccountsByOwner(trader.publicKey, { mint: coin.mint })).value[0].pubkey)).value.amount) / 4n });

  const heard = [], env = { SOLANA_RPC_URL: node.url, FEE_PROGRAM_ID: vault.program.toBase58(), TOKEN_CA: coin.mint.toBase58(), KEEPER_KEY: JSON.stringify([...gas.secretKey]), KEEPER_MINUTES: '0.05', QUOTE_MINT: quote.mint.toBase58() };
  const service = feeVault(env, { say: (x) => { heard.push(x); console.log(x); } }), before = await supply(), start = await book();
  assert.equal((await service.burns()).burned, '0');
  service.start();
  for (let i = 0; !(await book()).burns; i++) { assert.ok(i < 200, 'nothing was burned'); await nap(1000); }
  await nap(7000); await service.stop();
  const end = await book();
  assert.ok(!heard.some((x) => x.includes('could not')));
  assert.equal(end.burns, 1n); assert.equal(end.burned, before - await supply()); assert.ok(end.income > start.income); assert.equal(end.withdrawn, 0n);
  assert.ok(BigInt(await rpc.getBalance(vault.address)) <= RENT_FUND);

  await send(stranger, [vault.burn(coin.mint)], 'finalized'); // names the furnace, burns nothing
  let figures;
  for (let i = 0; i < 60 && !figures?.latest.length; i++) { figures = await feeVault({ ...env, KEEPER_KEY: '' }).burns(); await nap(1000); }
  assert.deepEqual([figures.ours, figures.burned, figures.burns, figures.latest.length, figures.latest[0].amount], [true, String(end.burned), 1, 1, String(end.burned)]);

  for (const who of [launcher, stranger, gas]) await assert.rejects(send(who, [vault.withdraw(who.publicKey)]), /0x17e2|6114/);
  const own = custodian.publicKey;
  await send(custodian, [openAccount(own, own, quote.mint), vault.withdraw(own)]);
  assert.equal(await has(holding(own, quote.mint)), end.held);
  console.log(`burned ${Number(end.burned) / 1e6} coins, the custodian withdrew ${readable(end.held, quote.decimals)} ${quote.symbol}. All good.`);
  node.stop();
}
if (import.meta.url === pathToFileURL(process.argv[1]).href) main().then(() => process.exit(0), (e) => { console.error(e); process.exit(1); });
