// The mining rules: challenges, tests, duplicates, difficulty, daily caps, and what happens when a changed block is accepted.
import { createHash, randomBytes } from 'node:crypto';
import { epochAt } from './config.js';
import { appOf, clean } from './apps.js';
import { EngineBusy, EngineDied } from './engine.js';
import { RANKS, changeText, rule } from './rules.js';

export class Refusal extends Error {}
const no = (t) => { throw new Refusal(t); };
export const dayOf = (ms) => new Date(ms).toISOString().slice(0, 10);
const sha = (s) => createHash('sha256').update(s).digest('hex');

export class Miner {
  constructor({ config, store, blocks, now = Date.now }) { Object.assign(this, { c: config, store, blocks, now }); this.minute = new Map(); }

  // A finding stops the queue until a person has looked at it and set MINING_REVIEWED to its id.
  async open() {
    if (this.c.reviewed && await this.store.get('findings', this.c.reviewed)) await this.store.insert('reviews', { id: this.c.reviewed, at: this.now() });
    return !(await this.stopped());
  }
  async stopped() { for (const f of await this.store.find('findings', { stops: true })) if (!(await this.store.get('reviews', f.id))) return f; return null; }
  async #finding(kind, request, result, stops) {
    const id = sha(JSON.stringify([kind, request])).slice(0, 24);
    const f = { id, kind, stops, at: this.now(), chain: this.blocks.chain, source: this.blocks.source, request, result };
    if (await this.store.insert('findings', f)) return id;
    console.error(`MINING ALERT: ${kind}. Finding ${id}. Height ${request.height}.${stops ? ' The queue is stopped until a person sets MINING_REVIEWED to this id.' : ''}`);
    if (this.c.alertUrl) fetch(this.c.alertUrl, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ project: this.c.name, finding: id, kind, height: request.height }), signal: AbortSignal.timeout(8000) }).catch(() => console.error('mining: the alert address did not answer'));
    return id;
  }

  async account(wallet) { return this.store.get('accounts', wallet); }
  async #member(wallet) { return (await this.account(wallet)) || no(`This address has not signed in yet. Its owner can sign in at ${this.c.siteUrl || ''}/mine and then mine to it.`); }
  // Counted for an address and the caller together. Anyone can name any address, so one caller must not use up the tries of another.
  #rate(what, wallet, caller) {
    const m = Math.floor(this.now() / 60_000); if (this.m !== m || this.minute.size > 100_000) { this.m = m; this.minute.clear(); }
    const k = `${what}:${wallet}:${caller}`; const n = (this.minute.get(k) || 0) + 1; this.minute.set(k, n);
    if (n > this.c.attemptsPerMinute) no(`Up to ${this.c.attemptsPerMinute} tests a minute. Try again in a minute.`);
  }
  async epoch() { return epochAt(await this.store.count('tests')); }

  async challenge(wallet, caller = '') {
    const a = await this.#member(wallet); this.#rate('block', wallet, caller);
    if (!(await this.open())) no('Mining is paused while a result is reviewed. Nothing you have mined is affected.');
    const used = await this.store.count('tests', { account: a.owner, day: dayOf(this.now()) });
    if (used >= this.c.testsPerDay) no(`All ${this.c.testsPerDay} tests of today are done for this account. The next day starts at 00:00 UTC.`);
    const { heights, about, chain } = this.blocks;
    if (!heights?.length) no('There is no block to test right now. Try again in a minute.');
    // the block that has had the fewest tests
    const counts = await Promise.all(heights.map((h) => this.store.count('tests', { chain, height: h })));
    const height = heights[counts.indexOf(Math.min(...counts))];
    const id = randomBytes(12).toString('hex');
    await this.store.insert('challenges', { id, wallet, chain, height, until: this.now() + this.c.challengeMinutes * 60_000 });
    const done = await this.store.find('tests', { chain, height }, { sort: 'n', limit: 60 });
    return { id, height, block: about.get(height), source: this.blocks.source, others: heights.filter((h) => h !== height), epoch: await this.epoch(), left: this.c.testsPerDay - used, done: done.map((t) => `${t.what}${t.reseal ? ' (resealed)' : ''}: ${t.rule}`) };
  }

  // appName: what the AI app calls itself. Kept with the inscription and used for nothing else here.
  async submit(wallet, challengeId, changes, reseal, appName = '', caller = '') {
    const a = await this.#member(wallet); this.#rate('test', wallet, caller);
    if (!(await this.open())) no('Mining is paused while a result is reviewed. Nothing you have mined is affected.');
    const ch = await this.store.get('challenges', String(challengeId));
    if (!ch || ch.wallet !== wallet || ch.until < this.now()) no('That challenge is not open for this address. Get a new one.');
    if (ch.chain !== this.blocks.chain || !this.blocks.heights.includes(ch.height)) no('That block is no longer used for tests. Get a new challenge.');
    if (JSON.stringify(changes).length > 6000) no('The changes are too long.');
    const request = { cmd: 'test', height: ch.height, changes, reseal: Boolean(reseal) };
    const r = await this.#judge(request);
    if (r.error) no(r.error);
    if (r.accepted && r.lawful) no('The block stayed valid, and rightly so: leaving out or reordering whole payments and deposits is allowed. This is not a test of the proof.');
    if (r.accepted) { const id = await this.#finding('a changed block was accepted', request, r, true); return { finding: id }; }
    if (r.rule === 'panic') { await this.#finding('the engine caught a panic', request, r, false); no('The block was refused, but not by a named rule. It has been noted for review and does not count.'); }

    const { rank, text } = rule(r.rule); const epoch = await this.epoch();
    const seen = { rule: r.rule, meaning: text, reached: RANKS[rank] };
    if (changes.length > 1 && r.without.includes(r.rule)) return { ...seen, counted: false, why: 'One of the changes made no difference: without it the same rule answers. Send only the changes that matter.' };
    const need = epoch.combined && changes.length > 1 ? epoch.combined : epoch.rank;
    if (rank < need) return { ...seen, counted: false, why: `This epoch needs a test that reaches further. ${epoch.text}.${!reseal && rank === 1 ? ' With reseal set to true the header is rebuilt to match your change.' : ''}` };

    // the same change to the same field of the same block, refused by the same rule, is one test
    const full = `${ch.chain}:${ch.height}:${reseal ? 'resealed' : 'plain'}:${r.key}:${r.rule}`; const at = this.now(); const day = dayOf(at);
    for (let tries = 0; tries < 200; tries++) {
      const [n, used] = [await this.store.count('tests') + 1 + (tries > 20 ? tries - 20 : 0), await this.store.count('tests', { account: a.owner, day })];
      if (used >= this.c.testsPerDay) no(`All ${this.c.testsPerDay} tests of today are done for this account. The next day starts at 00:00 UTC.`);
      const doc = { id: `t${n}`, n, key: full, what: r.key, fields: r.fields, ops: changes.map((c) => c.op), hash: r.hash, rule: r.rule, rank, chain: ch.chain, source: this.blocks.source, height: ch.height, reseal: Boolean(reseal), changes, wallet, account: a.owner, day, slot: `${a.owner}:${day}:${used + 1}`, at, app: appOf(clean(appName)), appName: clean(appName) };
      const taken = await this.store.insert('tests', doc);
      if (!taken) { await this.store.take('challenges', ch.id); return { ...seen, counted: true, inscription: this.inscription(doc), left: this.c.testsPerDay - used - 1, epoch: epoch.index }; }
      if (taken === 'key' || taken === 'hash') return { ...seen, counted: false, why: 'Someone has already done this test on this block. Change another field, or change it in another way.' };
    }
    no('Too many tests at once. Send it again.');
  }
  async #judge(request) {
    for (let i = 0; ; i++) {
      try { return await this.blocks.engine.run(request); } catch (e) {
        if (e instanceof EngineBusy) no('Many tests are waiting. Try again in a minute.');
        if (!(e instanceof EngineDied) || e.why === 'start') throw e;
        // once may be this machine; twice on the same input is the input
        if (i) { await this.#finding(`the engine stopped (${e.why})`, request, { why: e.why }, true); no('This test stopped the engine. It has been noted for review, and mining is paused until then.'); }
      }
    }
  }

  // The record that goes on our chain as a memo.
  inscription(t) { return { p: this.c.tick, op: 'test', n: t.n, rule: t.rule, hash: t.hash }; }
  view(t) { return { n: t.n, wallet: t.wallet, height: t.height, source: t.source, rule: t.rule, meaning: rule(t.rule).text, rank: t.rank, changes: t.ops.map((op, i) => changeText(op, t.fields[i] || '')), at: t.at, inscription: this.inscription(t) }; }
  async board({ wallet, before, limit = 25 } = {}) {
    const list = await this.store.find('tests', wallet ? { wallet } : {}, { sort: 'n', limit, below: before });
    return Promise.all(list.map(async (t) => ({ ...this.view(t), memo: (await this.store.get('done', `memo:${t.n}`))?.signature })));
  }
  async mine(wallet) {
    const a = await this.#member(wallet); const day = dayOf(this.now());
    return { today: await this.store.count('tests', { account: a.owner, day }), perDay: this.c.testsPerDay, total: await this.store.count('tests', { wallet }), latest: await this.board({ wallet, limit: 5 }) };
  }
}
