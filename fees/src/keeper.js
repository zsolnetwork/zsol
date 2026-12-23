// Moves waiting fees into the vault and burns the coin side. Every one of these transactions could be sent by anybody:
// the program decides where things go. The keeper's own key pays network fees and has no other use.
import { ComputeBudgetProgram, PublicKey, Transaction } from '@solana/web3.js';
import bs58 from 'bs58';
import {
  ASSOCIATED, LOCKER, OP, TOKEN, TOKEN_2022, Vault, amountIn, faultName, holding, lockOf, openAccount, poolOf, readLedger, readPool,
} from './vault.js';
import { ZEC, readable } from './quotes.js';

const MAY_SEND = [OP.collect, OP.burn];
const positive = (n) => (n > 0n ? n : 0n);

export class Keeper {
  /**
   * minCollect: how much of the quote must be waiting before it is worth a transaction.
   * minBurn: what the waiting coins must be worth in the quote. Anybody can send coins to the vault, and a burn for every
   * speck of dust would drain the gas. Both come with the quote unless given.
   */
  constructor({ rpc, vault, coin, gasKey, quote = ZEC, minCollect = quote.minCollect, minBurn = quote.minBurn, lockedEvery = 20 * 60_000, say = console.log, clock = Date.now, pause = 1000 }) {
    Object.assign(this, { rpc, vault: new Vault(vault, quote), quote, coin: new PublicKey(coin), gasKey, minCollect, minBurn, lockedEvery, say, clock, pause, positions: [], lockedAt: 0 });
  }

  #amount(n) { return `${readable(n, this.quote.decimals)} ${this.quote.symbol}`; }

  /** Everything there is to know before deciding. Null while the vault is not open. */
  async look() {
    const { vault, coin } = this, poolId = poolOf(coin, this.quote.mint);
    const kind = (await this.rpc.getAccountInfo(coin))?.owner.equals(TOKEN_2022) ? TOKEN_2022 : TOKEN;
    const [ledger, purse, coins, curve, poolAccount] = await this.rpc.getMultipleAccountsInfo([vault.ledger, vault.purse, holding(vault.address, coin, kind), vault.curveFees, poolId]);
    if (!ledger?.owner.equals(vault.program)) return null;
    const book = readLedger(ledger.data);
    if (!book.quote.equals(this.quote.mint)) throw new Error(`the vault was opened for the quote ${book.quote.toBase58()}, QUOTE_MINT says ${this.quote.symbol}`);
    const seen = { book, kind, curve: amountIn(curve), coins: amountIn(coins), held: amountIn(purse), pool: null, worthOf: () => 0n };
    if (poolAccount) {
      const pool = readPool(poolId, poolAccount.data, this.quote.mint);
      const [quote, token] = (await this.rpc.getMultipleAccountsInfo([pool.quote.vault, pool.coin.vault])).map(amountIn);
      Object.assign(seen, { pool, worthOf: (n) => (token ? (n * quote) / token : 0n) });
    }
    return seen;
  }

  /** The vault's positions in this pool's locked liquidity. Anybody can send the vault look-alikes, so each is checked. */
  async #findPositions(pool) {
    if (this.positions.length) return this.positions;
    const { value } = await this.rpc.getTokenAccountsByOwner(this.vault.address, { programId: TOKEN });
    const singles = value.filter((t) => amountIn(t.account) === 1n).map((t) => new PublicKey(t.account.data.subarray(0, 32)));
    while (singles.length) {
      const batch = singles.splice(0, 100);
      const locks = await this.rpc.getMultipleAccountsInfo(batch.map(lockOf));
      this.positions.push(...batch.filter((_, i) => locks[i]?.owner.equals(LOCKER) && locks[i].data.includes(pool.id.toBuffer())));
    }
    return this.positions;
  }

  async #prepare(instructions, units) {
    for (const ix of instructions) {
      const known = (ix.programId.equals(this.vault.program) && MAY_SEND.includes(ix.data[0])) || (ix.programId.equals(ASSOCIATED) && ix.data.equals(Buffer.from([1])));
      if (!known) throw new Error('refusing to send an instruction the keeper has no business with');
    }
    const { blockhash, lastValidBlockHeight } = await this.rpc.getLatestBlockhash();
    const tx = new Transaction({ feePayer: this.gasKey.publicKey, recentBlockhash: blockhash });
    tx.add(ComputeBudgetProgram.setComputeUnitLimit({ units }), ComputeBudgetProgram.setComputeUnitPrice({ microLamports: 30_000 }), ...instructions).sign(this.gasKey);
    return { tx, lastValidBlockHeight };
  }

  /**
   * Tries it, and sends it only if the trial worked. `decide` gets the watched accounts as they would be afterwards and
   * can still call it off. Returns the signature, or null when nothing was sent.
   */
  async #run(what, instructions, units, { watch, decide } = {}) {
    try {
      const { tx, lastValidBlockHeight } = await this.#prepare(instructions, units);
      const trial = (await this.rpc.simulateTransaction(tx, undefined, watch)).value;
      if (trial.err) throw new Error(`the trial failed, ${faultName(trial.err.InstructionError?.[1]?.Custom) ?? JSON.stringify(trial.err)}. ${(trial.logs ?? []).slice(-2).join(' ')}`);
      if (decide && !decide(trial.accounts.map((a) => (a ? { data: Buffer.from(a.data[0], 'base64') } : null)))) return null;
      const signature = bs58.encode(tx.signature), wire = tx.serialize();
      for (let round = 0; ; round++) {
        // Nodes drop transactions under load. Sending the same bytes again is harmless, they can only count once.
        if (round % 5 === 0) await this.rpc.sendRawTransaction(wire, { skipPreflight: true, maxRetries: 0 }).catch(() => {});
        const [status] = (await this.rpc.getSignatureStatuses([signature])).value;
        if (status?.err) throw new Error(`refused on chain, ${JSON.stringify(status.err)}, ${signature}`);
        if (status && status.confirmationStatus !== 'processed') { this.say(`fee vault  ${what}  ${signature}`); return signature; }
        if ((await this.rpc.getBlockHeight()) > lastValidBlockHeight) throw new Error(`expired before it landed, ${signature}`);
        await new Promise((r) => setTimeout(r, this.pause));
      }
    } catch (e) {
      this.say(`fee vault  could not: ${what}. ${e.message}`);
      return null;
    }
  }

  /** One round. Repeating it, or running two at once, does no harm: the second finds nothing left to do. */
  async round({ everything = false } = {}) {
    const { vault, coin } = this, sent = [], note = (s) => { if (s) sent.push(s); };
    let now = await this.look();
    if (!now) return sent;
    const least = everything ? 1n : this.minCollect;

    // Raydium opens the vault's purse the first time, paid from the vault's rent fund.
    if (now.curve >= least) note(await this.#run(`${this.#amount(now.curve)} in from the launch curve`, [vault.collectCurve()], 200_000));
    if (now.pool) {
      if (now.pool.quote.creatorFee >= least) note(await this.#run(`${this.#amount(now.pool.quote.creatorFee)} of creator fees in from the pool`, [vault.collectPool(now.pool)], 240_000));
      if (everything || this.clock() - this.lockedAt >= this.lockedEvery) {
        this.lockedAt = this.clock();
        await this.#collectLocked(now, least, note);
      }
      now = await this.look();
    }

    // Before bonding every fee is in the quote, and before Register no coin is ours. Both are ordinary, neither needs a word.
    if (now.coins === 0n || !now.book.coin) return sent;
    if (!now.book.coin.equals(coin)) this.say(`fee vault  TOKEN_CA differs from the registered coin ${now.book.coin.toBase58()}, so nothing is burned`);
    else if (everything || now.worthOf(now.coins) >= this.minBurn) note(await this.#run(`${Number(now.coins) / 1e6} coins burned`, [vault.burn(coin, now.kind)], 70_000));
    return sent;
  }

  /** What the lock would pay out is not written anywhere, so the trial run tells. */
  async #collectLocked(now, least, note) {
    const { vault, coin } = this, me = this.gasKey.publicKey;
    const accounts = [vault.purse, holding(vault.address, coin, now.kind)];
    const [quoteBefore, coinsBefore] = (await this.rpc.getMultipleAccountsInfo(accounts)).map(amountIn);
    const decide = ([purse, coins]) => positive(amountIn(purse) - quoteBefore) + now.worthOf(positive(amountIn(coins) - coinsBefore)) >= least;
    for (const position of await this.#findPositions(now.pool)) {
      note(await this.#run('fees of the locked liquidity in', [openAccount(me, vault.address, this.quote.mint), openAccount(me, vault.address, coin, now.kind), vault.collectLocked(now.pool, position)], 360_000, { watch: accounts, decide }));
    }
  }
}
