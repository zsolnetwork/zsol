// What a coin can be traded against, with the figures that depend on it. QUOTE_MINT picks one, ZEC unless set.
import { PublicKey } from '@solana/web3.js';

const quotes = [
  { symbol: 'ZEC', mint: 'A7bdiYdS5GjqGFtxf17ppRHtDKPkkRqbKtR27dxvQXaS', decimals: 8, curve: 'E2fd24QycuwszEK8WyU8CgtCfp5bUkTMenUthzgShJxA', fullAt: 700_000_000n, minCollect: 200_000n, minBurn: 20_000n },
  { symbol: 'SOL', mint: 'So11111111111111111111111111111111111111112', decimals: 9, curve: '6s1xP3hpbAfFoNtUNF8mfHsjr2Bd97JxFJRWLbL6aHuX', fullAt: 85_000_000_000n, minCollect: 25_000_000n, minBurn: 2_500_000n },
].map((q) => ({ ...q, mint: new PublicKey(q.mint), curve: new PublicKey(q.curve) }));
// curve       Raydium's settings account for launches against this mint
// fullAt      how much of it fills the launch curve, unless LAUNCH_TARGET says otherwise
// minCollect  what has to be waiting before it is worth a transaction, minBurn what waiting coins have to be worth

export const [ZEC, WRAPPED] = quotes;
export function quoteFrom(mint) {
  if (!mint) return ZEC;
  const q = quotes.find((x) => x.mint.toBase58() === String(mint));
  if (!q) throw new Error(`QUOTE_MINT ${mint} is not one of ${quotes.map((x) => `${x.symbol} ${x.mint.toBase58()}`).join(', ')}`);
  return q;
}
/** 12.3456 for people. Never rounds up. */
export function readable(amount, decimals) {
  const s = String(amount).padStart(decimals + 1, '0'), whole = s.slice(0, -decimals), rest = s.slice(-decimals).replace(/0+$/, '');
  return `${BigInt(whole).toLocaleString('en-US')}${rest && `.${rest}`}`;
}
/** The other way round: "0.5" into the smallest unit, without ever passing through a float. */
export function units(text, decimals) {
  const m = String(text).trim().match(/^(\d{0,12})(?:\.(\d+))?$/);
  if (!m || (!m[1] && !m[2]) || (m[2] ?? '').length > decimals) throw new Error(`"${text}" is not an amount with at most ${decimals} decimals`);
  return BigInt(m[1] || 0) * 10n ** BigInt(decimals) + BigInt((m[2] ?? '').padEnd(decimals, '0'));
}
