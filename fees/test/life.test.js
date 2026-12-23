// From the launch to the withdrawal, the way it is meant to go.
import test from 'node:test';
import assert from 'node:assert/strict';
import BN from 'bn.js';
import { Keypair, PublicKey, SystemProgram } from '@solana/web3.js';
import { Keeper } from '../src/keeper.js';
import { feeVault } from '../src/index.js';
import { ZEC, WRAPPED, quoteFrom, readable } from '../src/quotes.js';
import { RENT_FUND, LAUNCHLAB, LOCKER, POOLS, POOL_SETTINGS, TOKEN_2022, amountIn, openAccount, platformData } from '../src/vault.js';
import { PLATFORM, SOL, raydium, ready, scene } from './sim.js';
import { follow } from './split.js';

const chain = { skip: !ready && 'first run: node test/copy-raydium.js', timeout: 240_000 };
export const keeperOf = (s, more) => new Keeper({ rpc: s.sim.rpc(), vault: s.vault.program, coin: s.coin.mint, gasKey: s.gas, quote: s.sim.quote, say: () => {}, pause: 0, ...more });
/** The SOL in the vault is rent and nothing else: it can pay for accounts and never grows from fees. */
const balanced = ({ sim, vault }) => { const book = sim.ledger(vault), sol = sim.lamports(vault.address); assert.ok(sol <= RENT_FUND && sol > RENT_FUND / 3n, `${sol}`); return book; };

for (const [name, options] of [['ZEC, coin first in the pool', { first: true }], ['ZEC, coin second in the pool', { first: false }], ['SOL', { quote: WRAPPED }]]) test(`a coin lives its whole life against ${name}`, chain, async () => {
  const s = scene('launched', options), { sim, vault, launcher, custodian, trader } = s;
  const platform = raydium.PlatformConfig.decode(sim.read(vault.platform).data), launched = raydium.LaunchpadPool.decode(sim.read(s.coin.pool).data);
  for (const role of [platform.platformClaimFeeWallet, platform.platformLockNftWallet, launched.creator]) assert.ok(role.equals(vault.address));
  assert.ok(platform.cpConfigId.equals(POOL_SETTINGS));

  // On the curve every fee is in the quote. The keeper takes it in and has nothing to burn, registered or not.
  sim.curve(trader, s.coin, { buy: sim.q(25) });
  sim.curve(trader, s.coin, { sell: sim.coins(trader.publicKey, s.coin) / 5n });
  const waiting = amountIn(sim.read(vault.curveFees)), heard = [], keeper = keeperOf(s, { say: (x) => heard.push(x) });
  assert.equal((await keeper.round()).length, 1);
  sim.do(launcher, vault.register(launcher.publicKey, s.coin.mint));
  assert.equal((await keeper.round()).length, 0);
  assert.ok(!heard.some((x) => x.includes('could not')), heard.join('\n'));
  let book = balanced(s);
  assert.ok(waiting > 0n && book.held >= waiting && book.burns === 0n);

  // Bonded. The vault is the pool's creator and holds the position in the locked liquidity.
  sim.curve(trader, s.coin, { buy: sim.q(100) });
  s.coin = sim.graduate(s.coin);
  assert.ok(sim.market(s.coin).creator.equals(vault.address));
  if ('first' in options) assert.equal(sim.market(s.coin).first.mint.equals(s.coin.mint), options.first);
  sim.trade(trader, s.coin, { buy: sim.q(80) });
  sim.trade(trader, s.coin, { sell: sim.coins(trader.publicKey, s.coin) / 4n });
  const supply = sim.supply(s.coin), theirs = sim.coins(trader.publicKey, s.coin), locked = amountIn(sim.read(s.coin.locked));
  const due = amountIn(sim.read(vault.curveFees)) + (sim.market(s.coin).quote.creatorFee * 95n) / 100n, was = book.income;
  assert.equal((await keeperOf(s).round()).length, 4);
  book = balanced(s);
  assert.ok(book.burned > 0n && book.burns === 1n);
  assert.equal(supply - sim.supply(s.coin), book.burned, 'the supply fell by exactly what was counted');
  assert.equal(sim.coins(vault.address, s.coin), 0n);
  assert.equal(sim.coins(trader.publicKey, s.coin), theirs);
  assert.ok(book.income - was > due, 'curve, creator fee and the quote half of the liquidity fees');
  assert.equal(amountIn(sim.read(s.coin.positionAccount)), 1n);
  assert.ok(amountIn(sim.read(s.coin.locked)) * 100n > locked * 99n, 'the liquidity stays locked');
  assert.equal(sim.held(custodian.publicKey), 0n, 'nothing is sent by itself');

  // Again, by a keeper and by hand: nothing changes.
  assert.equal((await keeperOf(s).round()).length, 0);
  sim.do(s.stranger, vault.burn(s.coin.mint), vault.burn(s.coin.mint));
  assert.deepEqual(balanced(s), book);

  // The custodian takes a third, then everything, and needs neither Raydium nor the coin for it.
  const third = book.held / 3n;
  sim.do(custodian, openAccount(custodian.publicKey, custodian.publicKey, sim.quote.mint), vault.withdraw(custodian.publicKey, third));
  assert.equal(sim.held(custodian.publicKey), third);
  for (const gone of [LAUNCHLAB, POOLS, LOCKER, s.coin.mint]) sim.put(gone, SystemProgram.programId, 0);
  sim.do(custodian, vault.withdraw(custodian.publicKey));
  assert.equal(sim.held(custodian.publicKey), book.held);
  assert.deepEqual([balanced(s).withdrawn, balanced(s).held], [book.held, 0n]);
});

test('a coin of the newer token program burns as well', chain, async () => {
  const s = scene('open'), { sim, vault, launcher, trader } = s;
  s.coin = sim.launch(launcher, { creator: vault.address, platform: vault.platform, extended: true });
  assert.ok(sim.read(s.coin.mint).owner.equals(TOKEN_2022));
  sim.do(launcher, vault.register(launcher.publicKey, s.coin.mint));
  sim.curve(trader, s.coin, { buy: sim.q(1) });
  sim.do(trader, sim.give(trader, vault.address, s.coin, 654_321n));
  const supply = sim.supply(s.coin);
  await keeperOf(s).round({ everything: true });
  assert.equal(supply - sim.supply(s.coin), 654_321n);
  assert.equal(sim.ledger(vault).burned, 654_321n);
});

test('two keepers at once, and dust', chain, async () => {
  const s = scene('bonded'), { sim, vault, trader, gas } = s;
  await keeperOf(s).round({ everything: true });
  const purse = sim.lamports(gas.publicKey), start = balanced(s);
  sim.do(trader, sim.give(trader, vault.address, s.coin, 900n));
  assert.equal((await keeperOf(s).round()).length, 0);
  assert.equal(sim.lamports(gas.publicKey), purse, 'dust is not worth a transaction');
  sim.trade(trader, s.coin, { buy: sim.q(90) });
  sim.trade(trader, s.coin, { sell: sim.coins(trader.publicKey, s.coin) / 4n });
  const supply = sim.supply(s.coin);
  await Promise.all([keeperOf(s).round(), keeperOf(s).round()]);
  const end = balanced(s);
  assert.ok(end.income > start.income);
  assert.equal(end.burned - start.burned, supply - sim.supply(s.coin));
});

test('the keeper refuses to sign a withdrawal, whatever it is handed', chain, async () => {
  const s = scene('registered'), heard = [], keeper = keeperOf(s, { say: (x) => heard.push(x) });
  s.sim.curve(s.trader, s.coin, { buy: s.sim.q(20) });
  keeper.vault.collectCurve = () => s.vault.withdraw(s.gas.publicKey);
  assert.deepEqual(await keeper.round(), []);
  assert.match(heard.join(), /refusing to send/);
});

test('the service part does nothing until it is told everything, and keeps the key to itself', () => {
  const id = Keypair.generate().publicKey.toBase58(), key = JSON.stringify([...Keypair.generate().secretKey]), heard = [], more = { rpc: {}, say: (x) => heard.push(x) };
  for (const env of [{}, { FEE_PROGRAM_ID: id }, { TOKEN_CA: id, KEEPER_KEY: key }, { FEE_PROGRAM_ID: id, TOKEN_CA: id }]) assert.equal(feeVault(env, more).running, false);
  assert.equal(feeVault({ FEE_PROGRAM_ID: id, TOKEN_CA: id, KEEPER_KEY: key }, more).running, true);
  assert.equal(feeVault({ FEE_PROGRAM_ID: id, TOKEN_CA: id, KEEPER_KEY: 'hunter two' }, more).running, false);
  assert.ok(heard.length === 1 && !heard[0].includes('hunter'));
  assert.equal(feeVault({ FEE_PROGRAM_ID: id, TOKEN_CA: id, KEEPER_KEY: key }, more).keeper.quote, ZEC, 'ZEC unless told otherwise');
  assert.equal(feeVault({ FEE_PROGRAM_ID: id, TOKEN_CA: id, KEEPER_KEY: key, QUOTE_MINT: WRAPPED.mint.toBase58() }, more).keeper.quote, WRAPPED);
  assert.equal(feeVault({ FEE_PROGRAM_ID: id, TOKEN_CA: id, KEEPER_KEY: key, QUOTE_MINT: id }, more).running, false);
  assert.throws(() => quoteFrom(id), /not one of ZEC/);
  assert.deepEqual([readable(5n, 8), readable(123_450_000_000n, 8), readable(0n, 8), readable(100_000_000n, 8)], ['0.00000005', '1,234.5', '0', '1']);
});

test('the platform data equals what the SDK of Raydium writes', chain, () => {
  const n = (v) => new BN(v), any = PublicKey.unique();
  const theirs = raydium.createPlatformConfig(LAUNCHLAB, any, any, any, any, any, POOL_SETTINGS, any, { platformScale: n(1_000_000), creatorScale: n(0), burnScale: n(0) }, n(PLATFORM.feeRate), n(0), PLATFORM.name, PLATFORM.site, PLATFORM.image, n(0));
  assert.deepEqual(platformData(PLATFORM), Buffer.from(theirs.data));
});

for (const first of [true, false]) test(`the 2.31 percent goes where we say it goes, coin ${first ? 'first' : 'second'}`, chain, () => {
  const r = follow({ each: 1, times: 50, first });
  for (const [name, want] of Object.entries({ creator: 2, lockedQuote: 0.084, burned: 0.085, raydium: 0.1375 })) assert.ok(Math.abs(r[name] - want) < 0.003, `${name} is ${r[name]}`);
});
