// Follows the 2.31 percent after bonding: trades back and forth, collects everything, says who got what per 100 of the quote.
import { pathToFileURL } from 'node:url';
import { scene } from './sim.js';
import { quoteFrom } from '../src/quotes.js';
import { amountIn, openAccount } from '../src/vault.js';

export function follow({ each, times, ...options }) {
  const { sim, vault, trader, coin } = scene('bonded', options), me = trader.publicKey;
  each = sim.q(each);
  sim.do(trader, vault.collectCurve(), openAccount(me, vault.address, coin.mint)); // out of the way first
  const before = sim.ledger(vault).income, box = (s) => amountIn(sim.read(sim.market(coin)[s].vault));
  const inPool = () => box('quote') - sim.market(coin).quote.creatorFee; // creator fees wait in the same box
  let traded = 0n;
  for (let i = 0; i < times; i++) {
    sim.trade(trader, coin, { buy: each });
    const had = box('quote') - sim.market(coin).quote.creatorFee;
    sim.trade(trader, coin, { sell: (box('coin') * each) / (box('quote') - each) });
    traded += each + had - inPool();
    sim.wait(5n);
  }
  const p = sim.market(coin), raw = sim.read(coin.id).data, quoteFirst = p.first === p.quote;
  // Raydium's own share waits in the pool account: protocol at 341 and 349, fund at 357 and 365
  const [a, b] = [0, 8].map((shift) => raw.readBigUInt64LE(341 + shift) + raw.readBigUInt64LE(357 + shift)), [rayQuote, rayCoin] = quoteFirst ? [a, b] : [b, a];
  const price = [box('quote'), box('coin')], worth = (coins) => (coins * price[0]) / price[1];

  sim.do(trader, vault.collectPool(p));
  const creator = sim.ledger(vault).income - before;
  sim.do(trader, vault.collectLocked(p, coin.position));
  const lockedQuote = sim.ledger(vault).income - before - creator, lockedCoins = sim.coins(vault.address, coin);
  const per100 = (n) => (Number(n) / Number(traded)) * 100;
  return { traded, creator: per100(creator), lockedQuote: per100(lockedQuote), burned: per100(worth(lockedCoins)), raydium: per100(p.quote.creatorFee - creator + rayQuote + worth(rayCoin)) };
}
if (import.meta.url === pathToFileURL(process.argv[1]).href) {
  const quote = quoteFrom(process.env.QUOTE_MINT), { symbol, decimals } = quote;
  for (const [each, times] of [[0.1, 500], [1, 50], [10, 5]]) for (const first of [true, false]) {
    const r = follow({ each, times, quote, first }), f = (n) => n.toFixed(4);
    console.log(`${(Number(r.traded) / 10 ** decimals).toFixed(3)} ${symbol} in ${times * 2} trades, coin ${first ? 'first' : 'second'}. Of every 100 ${symbol}: creator fee ${f(r.creator)}, locked liquidity ${f(r.lockedQuote)} in ${symbol} and ${f(r.burned)} in coins to burn, Raydium ${f(r.raydium)}, together ${f(r.creator + r.lockedQuote + r.burned + r.raydium)}`);
  }
}
