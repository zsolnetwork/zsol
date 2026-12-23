// Rewards. Locks on Solana, one for each halving period, release tokens to the reward wallet. A day's release is split over that day's accepted tests, and people claim.
// Every record is written once: a day is closed in one document, a claim has a running number per wallet, a transfer goes through the outbox.
import { Outbox, STREAMFLOW, decodeLock, mintInfo, payout, released, tokenAccount } from './chain.js';
import { ed25519Key } from './keys.js';
import { Refusal, dayOf } from './miner.js';

const DAY = 86_400_000;
const start = (day) => Date.parse(`${day}T00:00:00Z`);
const min = (...v) => v.reduce((a, b) => (a < b ? a : b));

// Split a pot by accepted tests. No account gets more than its cap; what is left goes to the next day.
export function split(pot, tests, accountShare) {
  const by = new Map(); for (const t of tests) by.set(t.wallet, (by.get(t.wallet) || 0) + 1);
  const cap = (pot * BigInt(Math.round(accountShare * 10_000))) / 10_000n; const all = BigInt(tests.length);
  const parts = [...by].sort(([a], [b]) => (a < b ? -1 : 1)).map(([wallet, n]) => ({ wallet, tests: n, amount: min((pot * BigInt(n)) / all, cap) })).filter((p) => p.amount > 0n);
  return { parts, total: parts.reduce((s, p) => s + p.amount, 0n) };
}

// The plan: one lock for each period, back to back, in halving amounts, that nobody can cancel. Sorts the list by start.
const HOUR = 3600; const near = (a, b, part) => { const d = a > b ? a - b : b - a; return d * 10_000n <= b * BigInt(Math.round(part * 10_000)); };
export function checkPlan(list, { mint, recipient, budget, periods, days }) {
  const no = (l, what) => { throw new Error(`lock ${l.address} ${what}`); };
  if (!periods.length || periods.some((w) => !Number.isInteger(w) || w <= 0)) throw new Error('MINING_PERIODS must be whole numbers above zero');
  if (list.length !== periods.length) throw new Error(`the plan has ${periods.length} periods, and ${list.length} locks are set`);
  if (new Set(list.map((l) => l.address)).size !== list.length) throw new Error('a lock is listed twice');
  list.sort((a, b) => Number(a.start - b.start)); const all = BigInt(periods.reduce((s, w) => s + w, 0)); const length = (days * 86_400) / periods.length;
  list.forEach((l, i) => {
    if (l.mint !== mint) no(l, 'holds another token');
    if (l.recipient !== recipient) no(l, 'releases to another wallet');
    if (l.cancelable || l.canceledAt > 0n) no(l, 'can be cancelled');
    if (!near(l.deposited, (budget * BigInt(periods[i])) / all, 0.01)) no(l, `holds ${l.deposited}, and period ${i + 1} needs ${(budget * BigInt(periods[i])) / all}`);
    if (l.period === 0n || l.period > 86_400n || l.cliff > l.start + 86_400n || l.cliffAmount * 100n > l.deposited) no(l, 'does not release evenly');
    if (Math.abs(Number(l.end - l.start) - length) > length * 0.05) no(l, `lasts ${(Number(l.end - l.start) / 86_400).toFixed(1)} days, and the plan says ${(length / 86_400).toFixed(1)}`);
    const before = list[i - 1]; if (!before) return;
    if (l.start < before.end - BigInt(HOUR)) no(l, 'starts before the one before it has ended');
    if (l.start > before.end + BigInt(24 * HOUR)) no(l, 'starts more than a day after the one before it has ended');
  });
}

export class Rewards {
  constructor({ config, store, rpc, now = Date.now }) { Object.assign(this, { c: config, store, rpc, now }); this.cache = null; }
  get configured() { return Boolean(this.c.tokenCa && this.c.locks.length && this.c.rewardKey); }

  // Reads the locks from chain and checks that they are ours and follow the plan. Throws if anything disagrees.
  async lock(fresh = false) {
    if (!this.configured) throw new Error('rewards are not configured');
    if (!fresh && this.cache && this.cache.at > this.now() - 30_000) return this.cache;
    this.wallet ??= await ed25519Key(this.c.rewardKey, 'MINING_REWARD_KEY');
    const [mint, ...accounts] = await Promise.all([this.mint ?? mintInfo(this.rpc, this.c.tokenCa), ...this.c.locks.map((a) => this.rpc.account(a))]);
    const list = accounts.map((a, i) => { if (!a || a.owner !== STREAMFLOW) throw new Error(`lock ${this.c.locks[i]} is not a Streamflow contract`); return { address: this.c.locks[i], ...decodeLock(a.data) }; });
    const unit = 10n ** BigInt(mint.decimals); const budget = BigInt(Math.floor(this.c.supply * this.c.share)) * unit; const now = this.now() / 1000;
    checkPlan(list, { mint: this.c.tokenCa, recipient: this.wallet.address, budget, periods: this.c.periods, days: this.c.days });
    this.mint = mint;
    const sum = (f) => list.reduce((s, l) => s + f(l), 0n);
    this.cache = {
      at: this.now(), list, unit, budget, start: list[0].start, end: list.at(-1).end, deposited: sum((l) => l.deposited), withdrawn: sum((l) => l.withdrawn), released: sum((l) => released(l, now)),
      due: (t) => sum((l) => released(l, t)),
      limit: sum((l) => min(released(l, now), l.withdrawn)), // released and in the reward wallet's hands, lock by lock
    };
    return this.cache;
  }

  // Close every finished day, in order, from the day the first lock started. The pot of a day is what the locks released during that day,
  // plus what earlier days left over.
  async closeDays() {
    const l = await this.lock(true); const closes = await this.store.find('closes', {}, { sort: 'id', dir: 1 });
    let day; let last = closes.at(-1);
    if (last) day = dayOf(start(last.id) + DAY);
    else day = dayOf(Number(l.start) * 1000);
    let allocated = closes.reduce((s, c) => s + BigInt(c.total), 0n); let made = 0;
    // ten minutes of grace, so that a test which began before midnight is in
    for (; start(day) + DAY + 600_000 <= this.now(); day = dayOf(start(day) + DAY)) {
      const [from, to] = [start(day) / 1000, (start(day) + DAY) / 1000];
      const due = l.due(to);
      let pot = min(due - l.due(from) + BigInt(last?.left || 0), due - allocated, l.budget - allocated); if (pot < 0n) pot = 0n;
      const tests = await this.store.find('tests', { day });
      const { parts, total } = tests.length ? split(pot, tests, this.c.accountShare) : { parts: [], total: 0n };
      const doc = { id: day, tests: tests.length, pot: String(pot), total: String(total), left: String(pot - total), released: String(due), parts: parts.map((p) => ({ ...p, amount: String(p.amount) })), at: this.now() };
      if (await this.store.insert('closes', doc)) return made; // another instance closed it; read it next time
      last = doc; allocated += total; made++;
    }
    return made;
  }

  async owed(wallet) {
    const [closes, claims] = await Promise.all([this.store.find('closes'), this.store.find('claims', { wallet }, { sort: 'k', dir: 1 })]);
    const earned = closes.reduce((s, c) => s + BigInt(c.parts.find((p) => p.wallet === wallet)?.amount || 0), 0n);
    const claimed = claims.reduce((s, c) => s + BigInt(c.amount), 0n);
    return { earned, claimed, open: earned - claimed, claims };
  }
  // A claim takes everything that is open. Its number makes it unique: two clicks, or two instances, make one claim.
  async claim(wallet) {
    const l = await this.lock(); const o = await this.owed(wallet);
    const last = o.claims.at(-1); if (last && !(await this.store.get('done', `claim:${last.id}`))) return { ...last, waiting: true };
    if (o.open < BigInt(Math.floor(this.c.minClaim)) * l.unit || o.open <= 0n) throw new Refusal('There is nothing to claim yet.');
    const k = (last?.k || 0) + 1; const doc = { id: `${wallet}:${k}`, wallet, k, amount: String(o.open), at: this.now() };
    await this.store.insert('claims', doc);
    return this.store.get('claims', doc.id);
  }

  // Send what has been claimed. Never more than all locks together have released and handed to the reward wallet.
  async settle() {
    const claims = await this.store.find('claims', {}, { sort: 'at', dir: 1 }); if (!claims.length) return;
    let out = 0n; const open = [];
    for (const c of claims) { if (await this.store.get('done', `claim:${c.id}`)) out += BigInt(c.amount); else open.push(c); }
    if (!open.length) return;
    const l = await this.lock(true); const { limit } = l;
    this.outbox ??= new Outbox({ store: this.store, rpc: this.rpc, secret: this.wallet.secret, now: this.now });
    for (const c of open) {
      out += BigInt(c.amount);
      if (out > limit) { console.error(`mining: claim ${c.id} waits, the locks have not handed over enough yet`); break; }
      try {
        await this.outbox.step(`claim:${c.id}`, () => payout({ from: this.wallet.address, to: c.wallet, mint: this.c.tokenCa, program: this.mint.program, decimals: this.mint.decimals, amount: BigInt(c.amount) }));
      } catch (e) { console.error(`mining: claim ${c.id}: ${e.message}`); }
    }
  }

  // What the page may say. Null until the locks have been read and checked and the first one has started.
  async status() {
    if (!this.configured) return null;
    try {
      const l = await this.lock(); const now = this.now() / 1000; if (now < Number(l.start)) return null; this.said = ''; const closes = await this.store.find('closes'); const sum = (f) => closes.reduce((s, c) => s + BigInt(c[f]), 0n);
      let paid = 0n; for (const c of await this.store.find('claims')) if (await this.store.get('done', `claim:${c.id}`)) paid += BigInt(c.amount);
      // each period as it stands on chain; the rate is what it gives in one full day
      const schedule = l.list.map((p) => ({ lock: p.address, start: Number(p.start), end: Number(p.end), amount: p.deposited, daily: (p.deposited * 86_400n) / (p.end - p.start) }));
      const next = schedule.slice(1).find((p) => p.start > now)?.start || 0;
      return { schedule, next, wallet: this.wallet.address, token: this.c.tokenCa, symbol: this.c.symbol, unit: l.unit, deposited: l.deposited, released: l.released, withdrawn: l.withdrawn, shared: sum('total'), paid, start: Number(l.start), end: Number(l.end) };
    } catch (e) { if (this.said !== e.message) { this.said = e.message; console.error(`mining rewards are off: ${e.message}`); } return null; }
  }
  account(owner) { return tokenAccount(owner, this.c.tokenCa, this.mint.program); }
}
