// What the public page may say about the vault. Read from finalized blocks, never from memory or a database.
import bs58 from 'bs58';
import { OP, Vault, amountIn, readLedger } from './vault.js';
import { ZEC } from './quotes.js';

/** Coins burned by the vault in one transaction, as the token program was told, or 0n. */
export function burnedIn(record, vault) {
  if (!record || record.meta?.err) return 0n;
  const { message } = record.transaction, loaded = record.meta.loadedAddresses ?? {};
  const names = [...message.accountKeys, ...(loaded.writable ?? []), ...(loaded.readonly ?? [])];
  let total = 0n;
  message.instructions.forEach((outer, i) => {
    const run = [outer, ...(record.meta.innerInstructions?.find((g) => g.index === i)?.instructions ?? [])];
    run.forEach((ix, n) => {
      const ours = names[ix.programIdIndex] === vault.program.toBase58() && Buffer.from(bs58.decode(ix.data)).equals(Buffer.from([OP.burn]));
      if (!ours || !run[n + 1]) return;
      const order = Buffer.from(bs58.decode(run[n + 1].data));
      if (order.length === 9 && order[0] === 8 && names[run[n + 1].accounts[0]] === names[ix.accounts[3]]) total += order.readBigUInt64LE(1);
    });
  });
  return total;
}

export class Burns {
  constructor({ rpc, vault, coin, quote = ZEC, show = 10, keepFor = 30_000, clock = Date.now }) {
    Object.assign(this, { rpc, vault: new Vault(vault, quote), coin: String(coin), show, keepFor, clock, opened: new Map() });
  }
  /** Shared by all visitors: one read at a time, kept for a while. */
  async read() {
    if (this.kept && this.clock() - this.kept.at < this.keepFor) return this.kept.summary;
    this.reading ??= this.#fetch().then((summary) => { this.kept = { at: this.clock(), summary }; return summary; }).finally(() => { this.reading = null; });
    return this.reading;
  }
  async #fetch() {
    const [account, purse] = await this.rpc.getMultipleAccountsInfo([this.vault.ledger, this.vault.purse], 'finalized');
    if (!account?.owner.equals(this.vault.program)) return null;
    const book = readLedger(account.data), held = amountIn(purse), { symbol, decimals } = this.vault.quote;
    return { vault: this.vault.address.toBase58(), program: this.vault.program.toBase58(), ours: book.coin?.toBase58() === this.coin,
      burned: String(book.burned), burns: Number(book.burns), quote: { symbol, decimals, income: String(book.withdrawn + held), held: String(held) }, latest: book.burns ? await this.#latest() : [] };
  }
  /** Every burn names the furnace, but so can anybody else's transaction, so each one is opened and checked. */
  async #latest() {
    const found = [];
    for (const { signature, err } of await this.rpc.getSignaturesForAddress(this.vault.furnace, { limit: 100 }, 'finalized')) {
      if (found.length === this.show) break;
      if (err) continue;
      if (!this.opened.has(signature)) {
        const { result } = await this.rpc._rpcRequest('getTransaction', [signature, { commitment: 'finalized', encoding: 'json', maxSupportedTransactionVersion: 1 }]);
        if (!result) continue; // the node does not have it yet
        if (this.opened.size > 2000) this.opened.clear();
        this.opened.set(signature, { signature, amount: burnedIn(result, this.vault), time: result.blockTime ?? null });
      }
      const entry = this.opened.get(signature);
      if (entry.amount) found.push({ ...entry, amount: String(entry.amount) });
    }
    return found;
  }
}
