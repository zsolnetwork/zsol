// Everything that must not work.
import test from 'node:test';
import assert from 'node:assert/strict';
import { Keypair, PublicKey, SystemProgram, TransactionInstruction } from '@solana/web3.js';
import { ASSOCIATED, LAUNCHLAB, LOADER, LOCKER, OP, POOLS, TOKEN, TOKEN_2022, WRAPPED_SOL, amountIn, holding, launchOf, openAccount } from '../src/vault.js';
import { WRAPPED } from '../src/quotes.js';
import { Keeper } from '../src/keeper.js';
import { PLATFORM, SOL, Sim, ready, scene, spl } from './sim.js';

const chain = { skip: !ready && 'first run: node test/copy-raydium.js', timeout: 240_000 };
const refused = (r, fault) => { assert.equal(r.done, false, 'this went through'); if (fault) assert.equal(r.fault, fault, r.logs.join('\n')); };
const trader = (sim) => sim.person().publicKey;
/** The same instruction with some accounts swapped by position, or without its signatures. */
const twist = (ix, swaps = {}, unsigned = false) => new TransactionInstruction({ programId: ix.programId, data: ix.data, keys: ix.keys.map((k, i) => ({ ...k, pubkey: swaps[i] ?? k.pubkey, isSigner: k.isSigner && !unsigned })) });

test('ZEC leaves only for the custodian, into an account of the custodian', chain, () => {
  const s = scene(), { sim, vault, launcher, custodian, stranger, trader } = s;
  sim.curve(trader, s.coin, { buy: sim.q(20) });
  sim.do(stranger, vault.collectCurve());
  const { held } = sim.ledger(vault), own = custodian.publicKey, zec = sim.quote.mint;
  assert.ok(held > 0n);
  refused(sim.attempt(custodian, vault.withdraw(own)), 'WrongAccount'); // no account to receive it yet
  sim.do(custodian, openAccount(own, own, zec));
  for (const who of [launcher, trader]) sim.do(who, openAccount(who.publicKey, who.publicKey, zec));
  // the custodian signs, but it would go to somebody else, or back into the vault
  for (const to of [holding(stranger.publicKey, zec), vault.purse, own, vault.address]) refused(sim.attempt(custodian, vault.withdraw(own, 5n, zec, to)), 'WrongAccount');
  for (const who of [launcher, stranger, trader]) refused(sim.attempt(who, vault.withdraw(who.publicKey)), 'NotCustodian');
  refused(sim.attempt(stranger, twist(vault.withdraw(own), {}, true)), 'NotCustodian');
  refused(sim.attempt(custodian, vault.withdraw(own, held + 1n)), 'MoreThanHeld');
  refused(sim.attempt(custodian, vault.withdraw(own, 0n)), 'MoreThanHeld');
  refused(sim.attempt(custodian, vault.withdraw(own, 2n ** 64n - 1n)), 'MoreThanHeld');
  // Straight at the token program, as if the vault's address were a wallet
  for (const who of [custodian, launcher, stranger]) for (const by of [vault.address, who.publicKey]) refused(sim.attempt(who, twist(spl.createTransferInstruction(vault.purse, holding(who.publicKey, zec), by, 1n), {}, by === vault.address)));
  const short = vault.withdraw(own, 5n); short.data = short.data.subarray(0, 6);
  refused(sim.attempt(custodian, short), 'Malformed');
  // a ledger that names the stranger, owned by somebody else; and another program's vault
  const forged = Buffer.from(sim.read(vault.ledger).data), fake = Keypair.generate().publicKey;
  stranger.publicKey.toBuffer().copy(forged, 96);
  sim.put(fake, stranger.publicKey, SOL, forged);
  refused(sim.attempt(stranger, twist(vault.withdraw(stranger.publicKey), { 1: fake })), 'WrongAccount');
  refused(sim.attempt(custodian, twist(vault.withdraw(own), { 2: trader.publicKey })), 'WrongAccount');
  assert.equal(sim.ledger(vault).held, held);
});

test('the coin cannot be withdrawn, not even by the custodian', chain, () => {
  const s = scene('bonded'), { sim, vault, custodian, trader, coin } = s, own = custodian.publicKey;
  sim.do(trader, sim.give(trader, vault.address, coin, 9_000n));
  sim.do(custodian, sim.open(custodian, own, coin), openAccount(own, own, sim.quote.mint), openAccount(own, own, coin.position));
  for (const mint of [coin.mint, coin.position]) refused(sim.attempt(custodian, vault.withdraw(own, undefined, mint)), 'NotWithdrawable');
  // the ZEC mint named, the coin's accounts handed over, and the other way round
  refused(sim.attempt(custodian, twist(vault.withdraw(own, 5n), { 4: holding(vault.address, coin.mint) })), 'WrongAccount');
  refused(sim.attempt(custodian, twist(vault.withdraw(own, 5n), { 4: holding(vault.address, coin.mint), 5: holding(own, coin.mint) })), 'WrongAccount');
  assert.equal(sim.coins(vault.address, coin), 9_000n);
});

test('fees from coins that strangers launch against SOL on our platform can be fetched too', chain, () => {
  const s = scene(), { sim, vault, custodian, stranger, trader } = s, own = custodian.publicKey, sol = WRAPPED.mint;
  const theirs = sim.launch(stranger, { creator: stranger.publicKey, platform: vault.platform, quote: WRAPPED });
  sim.curve(trader, theirs, { buy: 20n * SOL });
  sim.do(stranger, vault.collectCurve(sol));
  const came = sim.held(vault.address, sol);
  assert.ok(came > SOL / 10n);
  sim.do(custodian, openAccount(own, own, sol));
  refused(sim.attempt(stranger, sim.wrap(stranger, 1n), vault.withdraw(stranger.publicKey, undefined, sol)), 'NotCustodian');
  sim.do(custodian, vault.withdraw(own, undefined, sol));
  assert.equal(sim.held(own, sol), came);
  assert.equal(sim.ledger(vault).withdrawn, 0n, 'the ledger counts the quote only');
});

test('coins leave only by fire', chain, () => {
  const s = scene('bonded'), { sim, vault, launcher, custodian, stranger, trader, coin } = s, box = holding(vault.address, coin.mint);
  sim.do(trader, sim.give(trader, vault.address, coin, 7_000_000n));
  for (const who of [custodian, launcher, stranger]) {
    const mine = holding(who.publicKey, coin.mint);
    sim.do(who, sim.open(who, who.publicKey, coin));
    refused(sim.attempt(who, twist(spl.createTransferInstruction(box, mine, vault.address, 1n), {}, true)));
    refused(sim.attempt(who, spl.createTransferInstruction(box, mine, who.publicKey, 1n)));
  }
  // Collect as a way to make the vault sign something else
  const sneak = (program, data, keys) => new TransactionInstruction({ programId: vault.program, data: Buffer.concat([Buffer.from([OP.collect]), data]), keys: [...vault.collectCurve().keys.slice(0, 3), { pubkey: program, isSigner: false, isWritable: false }, ...keys] });
  const transfer = twist(spl.createTransferInstruction(box, holding(custodian.publicKey, coin.mint), vault.address, 1n), {}, true);
  refused(sim.attempt(custodian, sneak(TOKEN, transfer.data, transfer.keys)), 'CallNotListed');
  for (const selector of ['c33c4c81922d438f', '8fbe5adac41e33de', 'b712469c946da122', '1416567bc61cdb84'])
    for (const program of [LAUNCHLAB, LOCKER]) refused(sim.attempt(custodian, sneak(program, Buffer.from(selector, 'hex'), vault.collectCurve().keys.slice(4))), 'CallNotListed');
  // Every op there could be, with the custodian signing and the coin's accounts at hand
  const accounts = [vault.ledger, vault.address, coin.mint, box, holding(custodian.publicKey, coin.mint), TOKEN, vault.purse, vault.furnace, SystemProgram.programId].map((pubkey) => ({ pubkey, isSigner: false, isWritable: ![TOKEN, SystemProgram.programId].some((p) => p.equals(pubkey)) }));
  const signer = { pubkey: custodian.publicKey, isSigner: true, isWritable: true };
  for (let op = 0; op < 256; op++) if (op !== OP.burn) for (const body of [0, 8]) for (const keys of [[signer, ...accounts], accounts]) sim.attempt(custodian, new TransactionInstruction({ programId: vault.program, keys, data: Buffer.concat([Buffer.from([op]), Buffer.alloc(body, 1)]) }));
  assert.equal(amountIn(sim.read(box)), 7_000_000n);
  assert.equal(amountIn(sim.read(coin.positionAccount)), 1n);
  const supply = sim.supply(coin);
  sim.do(stranger, vault.burn(coin.mint));
  assert.equal(supply - sim.supply(coin), 7_000_000n);
});

test('only our coin burns, and only what the vault holds', chain, () => {
  const s = scene('bonded'), { sim, vault, stranger, trader, coin } = s;
  const other = sim.launch(stranger, { creator: vault.address, platform: vault.platform });
  sim.curve(trader, other, { buy: sim.q(1) });
  sim.do(trader, sim.give(trader, vault.address, other, 50n), sim.give(trader, vault.address, coin, 60n), openAccount(trader.publicKey, vault.address, WRAPPED_SOL));
  for (const mint of [other.mint, coin.position, WRAPPED_SOL, sim.quote.mint]) refused(sim.attempt(stranger, vault.burn(mint)), 'NotOurCoin');
  refused(sim.attempt(stranger, vault.burn(coin.mint, TOKEN, holding(trader.publicKey, coin.mint))), 'WrongAccount');
  refused(sim.attempt(stranger, vault.burn(coin.mint, TOKEN, holding(vault.address, other.mint))), 'WrongAccount');
  refused(sim.attempt(stranger, vault.burn(coin.mint, TOKEN_2022)), 'WrongAccount');
  for (const at of [4, 5]) refused(sim.attempt(stranger, twist(vault.burn(coin.mint), { [at]: stranger.publicKey })), 'WrongAccount');
  assert.equal(sim.coins(vault.address, coin), 60n);
});

test('fees cannot be collected into another pocket', chain, () => {
  const s = scene('bonded'), { sim, vault, launcher, stranger, trader, coin } = s, theirs = (mint) => holding(stranger.publicKey, mint);
  sim.trade(trader, coin, { buy: sim.q(40) });
  const zec = sim.quote.mint;
  sim.do(stranger, sim.open(stranger, stranger.publicKey, coin));
  const p = sim.market(coin);
  refused(sim.attempt(stranger, twist(vault.collectCurve(), { 8: theirs(zec) })), 'PaysSomeoneElse');
  refused(sim.attempt(stranger, twist(vault.collectCurve(), { 2: theirs(zec), 8: theirs(zec) })));
  refused(sim.attempt(stranger, twist(vault.collectCurve(), { 2: theirs(zec) })), 'WrongAccount');
  for (const [ix, pays] of [[vault.collectPool(p), [[12, 10], [13, 11]]], [vault.collectLocked(p, coin.position), [[12, 16], [13, 17]]]]) for (const [to, mint] of pays) {
    refused(sim.attempt(stranger, twist(ix, { [to]: theirs(ix.keys[mint].pubkey) })), 'PaysSomeoneElse');
    refused(sim.attempt(stranger, twist(ix, { [to]: theirs(zec), [mint]: coin.position })));
  }
  // Straight at Raydium, without us
  const inner = vault.collectPool(p);
  for (const who of [launcher, stranger]) refused(sim.attempt(who, new TransactionInstruction({ programId: POOLS, data: inner.data.subarray(1), keys: [{ pubkey: who.publicKey, isSigner: true, isWritable: true }, ...inner.keys.slice(5)] })));
  sim.do(stranger, inner); // the honest version is open to anybody
});

test('the vault opens once, for whoever deployed it', chain, () => {
  const sim = new Sim(), launcher = sim.person(20n), stranger = sim.person(20n), custodian = sim.person(1n), vault = sim.install(launcher.publicKey);
  const open = (who, to = custodian) => vault.open({ launcher: who.publicKey, custodian: to.publicKey ?? to, platform: PLATFORM });
  refused(sim.attempt(stranger, open(stranger, stranger)), 'NotDeployer');
  const head = Buffer.alloc(45), fake = Keypair.generate().publicKey; head[0] = 3; head[12] = 1; stranger.publicKey.toBuffer().copy(head, 13);
  sim.put(fake, LOADER, SOL, head);
  refused(sim.attempt(stranger, twist(open(stranger, stranger), { 4: fake })), 'WrongAccount');
  refused(sim.attempt(launcher, twist(open(launcher), { 3: trader(sim) })));
  refused(sim.attempt(stranger, twist(open(launcher, stranger), {}, true)), 'MissingSignature');
  for (const bad of [launcher, PublicKey.default, vault.address, vault.ledger, vault.program]) refused(sim.attempt(launcher, open(launcher, bad)), 'BadCustodian');
  for (const early of [vault.ledger, vault.address]) sim.do(stranger, SystemProgram.transfer({ fromPubkey: stranger.publicKey, toPubkey: early, lamports: 3_000_000 }));
  sim.do(launcher, open(launcher));
  for (const again of [custodian, stranger]) refused(sim.attempt(launcher, open(launcher, again)), 'AlreadyOpen');
});

test('the coin is registered once, by us, and has to be ours', chain, async () => {
  const s = scene('launched'), { sim, vault, launcher, custodian, stranger, trader, coin } = s;
  refused(sim.attempt(stranger, vault.burn(coin.mint)), 'NoCoinYet');
  const decoy = sim.launch(stranger, { creator: vault.address, platform: vault.platform });
  for (const c of [coin, decoy]) refused(sim.attempt(stranger, vault.register(stranger.publicKey, c.mint)), 'MissingSignature');
  refused(sim.attempt(stranger, twist(vault.register(launcher.publicKey, decoy.mint), {}, true)), 'MissingSignature');
  const second = sim.install(stranger.publicKey);
  sim.do(stranger, second.open({ launcher: stranger.publicKey, custodian: custodian.publicKey, platform: PLATFORM }));
  const elsewhere = sim.launch(stranger, { creator: second.address, platform: second.platform }), walletMade = sim.launch(stranger, { creator: stranger.publicKey, platform: vault.platform });
  for (const c of [elsewhere, walletMade, { mint: WRAPPED_SOL }, { mint: sim.quote.mint }]) refused(sim.attempt(launcher, vault.register(launcher.publicKey, c.mint)), 'NotOurCoin');
  refused(sim.attempt(launcher, twist(vault.register(launcher.publicKey, elsewhere.mint), { 3: launchOf(coin.mint) })), 'NotOurCoin');
  refused(sim.attempt(launcher, vault.register(launcher.publicKey, Keypair.generate().publicKey)), 'WrongAccount');
  sim.do(custodian, vault.register(custodian.publicKey, coin.mint));
  for (const who of [launcher, custodian]) refused(sim.attempt(who, vault.register(who.publicKey, decoy.mint)), 'CoinAlreadyRegistered');

  sim.curve(trader, decoy, { buy: sim.q(1) });
  sim.do(trader, sim.give(trader, vault.address, decoy, 5n));
  const heard = [];
  await new Keeper({ rpc: sim.rpc(), vault: vault.program, coin: decoy.mint, gasKey: s.gas, say: (x) => heard.push(x), pause: 0 }).round({ everything: true });
  assert.match(heard.join(), /TOKEN_CA differs/);
  assert.equal(sim.ledger(vault).burns, 0n);
});
void ASSOCIATED;
