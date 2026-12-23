import { PublicKey } from '@solana/web3.js';
import bs58 from 'bs58';
import {
  MIN_LAMPORTS, creditId, decodeRecord, parseDeposits, parseReturns, recordAddress, releaseTx,
  vaultAddress, withdrawalId,
} from './program.js';
import { assertDistinct, verifySignature } from './attestor.js';
import { assertCovered, readBooks, readBridge } from './books.js';

const FULL_RESCAN_MS = 60 * 60 * 1000;
const DAY_MS = 86_400_000;
// What a finished transfer leaves in the store: its id and the names of its two transactions. Who and how much are on the chains.
const FORGET = { from: null, dest: null, lamports: null, inflight: null };
const backoff = (n) => Math.min(60 * 60 * 1000, 2000 * 2 ** Math.min(n, 11));

/**
 * The relayer holds no power over the money. Both directions are the same instruction, Release, on
 * the program of the paying side, and both need M attestors who check for themselves. Paying twice
 * is impossible on chain: every payment creates a record account at an address derived from what
 * caused it. The store makes things resumable; signed bytes are saved before they are sent.
 */
export class Relayer {
  constructor({ store, mainnet, chain, program, reserveProgram, chainPayer, mainnetPayer, attestors, codename, userDailyPercent = 25, log = console.log, now = Date.now }) {
    assertDistinct(program, reserveProgram);
    if (!(userDailyPercent > 0 && userDailyPercent <= 100)) throw new Error('the daily share must be between 1 and 100 percent');
    Object.assign(this, { store, mainnet, chain, program, reserveProgram, chainPayer, mainnetPayer, attestors, codename, userDailyPercent, log, now });
    this.reserveAddress = vaultAddress(reserveProgram).toBase58();
    this.vault = vaultAddress(program).toBase58();
    this.sides = {
      deposits: { kind: 'credit', done: 'credited', rpc: chain, program: reserveProgram, payer: chainPayer },
      withdrawals: { kind: 'release', done: 'released', rpc: mainnet, program, payer: mainnetPayer },
    };
    this.errors = {};
    this.lastFull = 0;
  }

  books() { return readBooks({ rpc: this.mainnet, program: this.program }, { rpc: this.chain, program: this.reserveProgram }); }

  async cycle() {
    // Each step is independent: trouble on one chain must not stop work on the other.
    for (const [name, step] of [['deposits', () => this.scanDeposits()], ['credits', () => this.settle('deposits')],
      ['returns', () => this.scanReturns()], ['releases', () => this.settle('withdrawals')], ['forget', () => this.forget()]]) {
      try { await step(); delete this.errors[name]; }
      catch (e) { if (e.crash) throw e; this.errors[name] = e.message; this.log(`${name}: ${e.message}`); }
    }
    this.lastCycle = this.now();
  }

  // ------------------------------------------------------------------ watching

  async scanDeposits() {
    this.mainnetGenesis ??= await this.mainnet.genesisHash();
    const onTx = async (tx) => {
      for (const d of parseDeposits(tx, this.program)) {
        const id = creditId(this.mainnetGenesis, this.program, tx.signature, d.index).toString('hex');
        await this.#save('deposits', id, tx, d, 'pending');
      }
    };
    await this.#scan('mainnetCursor', this.mainnet, this.vault, onTx);
    // The program counts deposits itself, so a hole in an RPC node's history is noticed and refilled.
    const { deposits } = (await readBridge(this.mainnet, this.program)).config;
    if (BigInt(await this.store.count('deposits')) < deposits) {
      this.log('stored deposits are behind the on chain count, rescanning');
      await this.#scan('mainnetCursor', this.mainnet, this.vault, onTx, true);
    }
  }

  async scanReturns() {
    this.genesis ??= await this.chain.genesisHash();
    const full = this.now() - this.lastFull > FULL_RESCAN_MS;
    await this.#scan('chainCursor', this.chain, this.reserveAddress, async (tx) => {
      for (const r of parseReturns(tx, this.reserveProgram, this.codename)) {
        const id = withdrawalId(this.genesis, tx.signature, r.index).toString('hex');
        await this.#save('withdrawals', id, tx, r, !r.dest ? 'unrouted' : r.lamports < MIN_LAMPORTS ? 'too_small' : 'pending');
      }
    }, full);
    if (full) this.lastFull = this.now();
  }

  async #save(collection, id, tx, { index, from, dest, lamports }, status) {
    if (await this.store.insert(collection, id, { signature: tx.signature, index, from, dest, lamports: String(lamports), status, attempts: 0 })) {
      this.log(`${collection} ${id.slice(0, 16)} ${status}`);
    }
  }

  /**
   * One transaction that cannot be fetched or understood must never hold up the others: it is set
   * aside by signature, retried, and shown in the report. The cursor moves only after every
   * transaction before it is either processed or set aside.
   */
  async #scan(cursorId, chain, address, onTx, full = false) {
    const read = async (signature) => {
      const tx = await chain.tx(signature);
      if (!tx) throw new Error('not available from the node');
      await onTx(tx);
    };
    for (const u of await this.store.all('unread', { cursor: cursorId, done: false })) {
      if ( u.nextTry > this.now()) continue;
      try { await read(u.signature); await this.store.update('unread', u.id, { done: true, error: null }); }
      catch (e) {
        if (e.crash) throw e;
        await this.store.update('unread', u.id, { attempts: u.attempts + 1, nextTry: this.now() + backoff(u.attempts), error: e.message });
      }
    }
    const cursor = full ? null : (await this.store.get('meta', cursorId))?.signature;
    const list = await chain.signaturesFor(address, cursor);
    for (const s of list) {
      if (s.err) continue;
      try { await read(s.signature); }
      catch (e) {
        if (e.crash) throw e;
        if (await this.store.insert('unread', `${cursorId}:${s.signature}`, { cursor: cursorId, signature: s.signature, error: e.message, attempts: 0, nextTry: 0, done: false })) {
          this.log(`set aside ${s.signature}: ${e.message}`);
        }
      }
    }
    const signature = list.at(-1)?.signature;
    if (signature && !(await this.store.insert('meta', cursorId, { signature }))) await this.store.update('meta', cursorId, { signature });
  }

  // ------------------------------------------------------------------- sending

  async settle(collection) {
    const side = this.sides[collection];
    const open = await this.store.all(collection, { status: 'pending' });
    let height;
    for (const doc of open) {
      const patch = (p) => this.store.update(collection, doc.id, p);
      try {
        // 1. The chain decides whether it already happened, not our notes.
        if (await this.#paid(side, doc)) {
          // A release counts towards the share of its day, so it is forgotten when that day is over.
          await patch({ status: side.done, sent: doc.inflight?.signature ?? null, error: null, ...(this.#counts(collection, doc) ? { inflight: null } : FORGET) });
          this.log(`${side.done} ${doc.id.slice(0, 16)}`);
          continue;
        }
        // 2. Something already signed is either still alive (repeat it) or dead (sign again).
        if (doc.inflight) {
          const st = await side.rpc.status(doc.inflight.signature);
          if (st?.err) { await patch({ inflight: null, attempts: doc.attempts + 1, nextTry: this.now() + backoff(doc.attempts), error: `failed on chain: ${JSON.stringify(st.err)}` }); continue; }
          height ??= await side.rpc.blockHeight();
          if (st || height <= doc.inflight.lastValid) {
            if (!st) await side.rpc.send(Buffer.from(doc.inflight.raw, 'base64')).catch((e) => { if (e.crash) throw e; });
            continue;
          }
          await patch({ inflight: null });
        }
        if ((doc.nextTry ?? 0) > this.now()) continue;
        // 3. Sign, save, and only then send.
        const { tx, lastValid } = await this.#build(side, doc);
        const raw = tx.serialize();
        await patch({ day: Math.floor(this.now() / DAY_MS), inflight: { signature: bs58.encode(tx.signature), lastValid, raw: raw.toString('base64') } });
        try { await side.rpc.send(raw); }
        catch (e) {
          if (e.crash) throw e;
          // Keep inflight: a node may have accepted it although the call failed.
          if (e.message !== doc.error) this.log(`${doc.id}: ${e.message}`);
          await patch({ attempts: doc.attempts + 1, nextTry: this.now() + backoff(doc.attempts), error: e.message });
        }
      } catch (e) {
        if (e.crash) throw e;
        if (e.message !== doc.error) this.log(`${doc.id}: ${e.message}`);
        // Waiting for a limit, a pause or an attestor is not a failure: look again within a minute.
        const wait = e.message.startsWith('waiting:') ? Math.min(60_000, backoff(doc.attempts)) : backoff(doc.attempts);
        await patch({ error: e.message, nextTry: this.now() + wait, attempts: doc.attempts + 1 });
      }
    }
  }

  #counts(collection, doc) { return collection === 'withdrawals' && doc.day >= Math.floor(this.now() / DAY_MS); }

  /** Once a day: releases of earlier days no longer count for anything. */
  async forget() {
    const today = Math.floor(this.now() / DAY_MS);
    if (this.forgotten === today) return;
    for (const doc of await this.store.all('withdrawals', { status: 'released' })) if (doc.dest && !this.#counts('withdrawals', doc)) await this.store.update('withdrawals', doc.id, FORGET);
    this.forgotten = today;
  }

  async #paid(side, doc) {
    const a = await side.rpc.account(recordAddress(side.program, Buffer.from(doc.id, 'hex')));
    if (!a || a.owner !== String(side.program)) return false;
    const r = decodeRecord(a.data);
    if (r.dest !== doc.dest || r.lamports !== BigInt(doc.lamports)) throw new Error('on chain record does not match');
    return true;
  }

  /**
   * One person cannot take the whole daily allowance: per day, one sending account gets a
   * share. It is not counted by destination, or a stranger could use up yours by sending you dust. A
   * first release of the day always passes, or a large one never could.
   */
  async #share(doc, perDay) {
    const today = Math.floor(this.now() / DAY_MS);
    const mine = (await this.store.all('withdrawals', { day: today, from: doc.from })).filter((d) => d.id !== doc.id && (d.status === 'released' || d.inflight));
    const used = mine.reduce((n, d) => n + BigInt(d.lamports), 0n);
    if (used > 0n && used + BigInt(doc.lamports) > perDay * BigInt(this.userDailyPercent) / 100n) throw new Error("waiting: this account's share for today is used");
  }

  async #build(side, doc) {
    const w = { id: Buffer.from(doc.id, 'hex'), dest: doc.dest, lamports: BigInt(doc.lamports) };
    const books = await this.books();
    const c = side.kind === 'credit' ? books.reserve : books.mainnet;
    const today = BigInt(Math.floor(this.now() / DAY_MS));
    const usedToday = today > c.day ? 0n : c.dayReleased;
    if (c.pausedReleases) throw new Error('waiting: paused');
    if (w.lamports > c.limits.perTx) throw new Error('waiting: above the limit for one transfer');
    if (usedToday + w.lamports > c.limits.perDay) throw new Error('waiting: daily limit reached');
    assertCovered(books, side.kind, w.lamports);
    if (side.kind === 'release') await this.#share(doc, c.limits.perDay);

    const names = await Promise.all(this.attestors.map((a) => a.pubkey().catch(() => null)));
    let live = new Map(names.map((n, i) => [n, this.attestors[i]]).filter(([n]) => n && c.set.keys.includes(n)));
    const { blockhash, lastValidBlockHeight } = await side.rpc.blockhash();
    const payer = side.payer.publicKey.toBase58();
    while (live.size >= c.set.threshold) {
      const chosen = [...live.keys()].sort().slice(0, c.set.threshold);
      const tx = releaseTx(side.program, w, { payer, attestors: chosen, blockhash });
      const message = tx.serializeMessage();
      const results = await Promise.all(chosen.map(async (name) => {
        try {
          const r = await live.get(name).attest({ kind: side.kind, signature: doc.signature, index: doc.index, payer, attestors: chosen, blockhash });
          const sig = Buffer.from(bs58.decode(r.signature));
          return verifySignature(name, message, sig) ? sig : null;
        } catch (e) { this.log(`attestor ${name}: ${e.message}`); return null; }
      }));
      if (results.every(Boolean)) {
        chosen.forEach((name, i) => tx.addSignature(new PublicKey(name), results[i]));
        tx.partialSign(side.payer);
        return { tx, lastValid: lastValidBlockHeight };
      }
      live = new Map([...live].filter(([n]) => !chosen.includes(n) || results[chosen.indexOf(n)]));
    }
    throw new Error(`waiting: ${live.size} of ${c.set.threshold} attestors answered`);
  }

  // ----------------------------------------------------------------- reporting

  /** Every amount except `held` comes from the two chains, not from our database. */
  async report() {
    const b = await this.books();
    const [small, open, lost] = await Promise.all(['too_small', 'pending', 'unrouted'].map(async (status) => (await this.store.all('withdrawals', { status })).reduce((n, d) => n + BigInt(d.lamports), 0n)));
    const pendingCredits = b.deposited - b.credited, pendingReleases = b.returned - b.released;
    // Transfers that funded the reserve before it was started also look like coins without a
    // destination. The chain knows how much has really come back, so that is the ceiling.
    const least = (x, y) => (x < y ? x : y);
    const tooSmall = small, rest = pendingReleases - open - tooSmall;
    const unrouted = rest > 0n ? least(lost, rest) : 0n;
    const owed = b.wrapped + pendingCredits + pendingReleases;
    // Coins on our chain that never came over the bridge: validators, fees paid ahead, any faucet.
    const supply = await this.chain.supply().catch(() => null);
    const out = {
      source: 'finalized accounts on both chains', program: this.program, reserveProgram: this.reserveProgram,
      vault: this.vault, vaultBalance: b.vaultBalance, deposited: b.deposited, credited: b.credited, returned: b.returned, released: b.released,
      pending: { credits: pendingCredits, releases: pendingReleases },
      held: { tooSmall, unrouted },
      wrapped: b.wrapped, backed: b.problems.length === 0,
      // Stricter: also covers money that is on its way in either direction.
      fullyBacked: b.problems.length === 0 && owed <= b.vaultBalance, problems: b.problems,
      reserve: this.reserveAddress, reserveBalance: b.reserveBalance, reserveSupply: b.reserve.supply,
      coinsNotFromBridge: supply === null ? null : supply - b.reserveBalance - b.wrapped,
      unread: (await this.store.all('unread', { done: false })).map((u) => u.signature),
      limits: b.mainnet.limits, userDailyPercent: this.userDailyPercent, pausedDeposits: b.mainnet.pausedDeposits, pausedReleases: b.mainnet.pausedReleases,
      attestors: { threshold: b.mainnet.set.threshold, total: b.mainnet.set.keys.length }, at: this.now(),
    };
    return JSON.parse(JSON.stringify(out, (_, v) => (typeof v === 'bigint' ? String(v) : v)));
  }
}
