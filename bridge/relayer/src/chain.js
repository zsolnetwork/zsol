// The small set of RPC calls the relayer needs. Everything is read at finalized commitment.
import bs58 from 'bs58';

/**
 * A node may answer to several spellings of one transaction's name, and ids of payments are derived
 * from the name, so exactly one spelling may pass: the first signature for the older formats, and
 * for format 2 (our chain) the message hash in lower case hex. Otherwise one return could be
 * released once per spelling.
 */
export function assertCanonical(name, raw) {
  const ok = raw.version === 2 ? /^[0-9a-f]{64}$/.test(name)
    : ['legacy', 0, 1, undefined].includes(raw.version) && name === raw.transaction.signatures[0];
  if (!ok) throw new Error('not the canonical name of this transaction');
}

/** Raw getTransaction JSON -> flat list of instructions; index is "3" or "3.1" for inner ones. */
export function flatten(signature, raw) {
  assertCanonical(signature, raw);
  const m = raw.transaction.message;
  const keys = [...m.accountKeys, ...(raw.meta.loadedAddresses?.writable ?? []), ...(raw.meta.loadedAddresses?.readonly ?? [])];
  const inner = new Map((raw.meta.innerInstructions ?? []).map((g) => [g.index, g.instructions]));
  const conv = (i, index) => ({
    index, program: keys[i.programIdIndex], accounts: i.accounts.map((a) => keys[a]), data: Buffer.from(bs58.decode(i.data)),
  });
  const ixs = [];
  m.instructions.forEach((i, n) => {
    ixs.push(conv(i, String(n)));
    (inner.get(n) ?? []).forEach((j, k) => ixs.push(conv(j, `${n}.${k}`)));
  });
  return { signature, slot: raw.slot, err: raw.meta.err, ixs };
}

// Never let a node refuse a transaction for being newer than we expected. If the shape turns out to
// be one we cannot read, the caller sets that one transaction aside.
const ANY_VERSION = 255;

export class Chain {
  #id = 0;
  constructor(url, { timeoutMs = 20_000 } = {}) { this.url = url; this.timeoutMs = timeoutMs; }

  async call(method, params = []) {
    // Errors name the method only: RPC urls often carry an access key.
    let res;
    try {
      res = await fetch(this.url, {
        method: 'POST', headers: { 'content-type': 'application/json' },
        body: JSON.stringify({ jsonrpc: '2.0', id: ++this.#id, method, params }),
        signal: AbortSignal.timeout(this.timeoutMs),
      });
    } catch (e) { throw new Error(`${method}: ${e.name === 'TimeoutError' ? 'timed out' : 'connection failed'}`); }
    const body = await res.json().catch(() => null);
    if (!body) throw new Error(`${method}: http ${res.status}`);
    if (body.error) {
      const logs = body.error.data?.logs?.slice(-3).join(' | ');
      throw new Error(`${method}: ${body.error.message}${logs ? ` (${logs})` : ''}`);
    }
    return body.result;
  }

  genesisHash() { return this.call('getGenesisHash'); }
  rentMin(size) { return this.call('getMinimumBalanceForRentExemption', [size]).then(BigInt); }
  blockHeight() { return this.call('getBlockHeight', [{ commitment: 'finalized' }]); }
  async blockhash() { return (await this.call('getLatestBlockhash', [{ commitment: 'finalized' }])).value; }
  async account(address) {
    const { value } = await this.call('getAccountInfo', [String(address), { commitment: 'finalized', encoding: 'base64' }]);
    return value && { lamports: BigInt(value.lamports), owner: value.owner, data: Buffer.from(value.data[0], 'base64') };
  }
  /** Finalized signatures newer than `until`, oldest first. */
  async signaturesFor(address, until) {
    const all = [];
    let before;
    for (;;) {
      let page;
      try {
        page = await this.call('getSignaturesForAddress', [String(address), {
          commitment: 'finalized', limit: 1000, ...(until && { until }), ...(before && { before }) }]);
      } catch (e) {
        // The node no longer has the transaction we stopped at: it drops old history, or was restored from a
        // backup. Read all it has; every record is stored by its signature, so nothing is done twice.
        if (!until || before || !/not found/i.test(e.message)) throw e;
        console.log(`the last seen transaction ${until} is gone from the node, reading all it has`);
        until = undefined;
        continue;
      }
      all.push(...page);
      if (page.length < 1000) break;
      before = page.at(-1).signature;
    }
    return all.reverse().map((s) => ({ signature: s.signature, err: s.err }));
  }
  async tx(signature) {
    const raw = await this.call('getTransaction', [signature, { commitment: 'finalized', encoding: 'json', maxSupportedTransactionVersion: ANY_VERSION }]);
    return raw && flatten(signature, raw);
  }
  async status(signature) {
    const { value } = await this.call('getSignatureStatuses', [[signature], { searchTransactionHistory: true }]);
    return value[0] && { err: value[0].err, finalized: value[0].confirmationStatus === 'finalized' };
  }
  /** Every lamport that exists on this chain. */
  async supply() { return BigInt((await this.call('getSupply', [{ commitment: 'finalized', excludeNonCirculatingAccountsList: true }])).value.total); }
  send(raw) {
    return this.call('sendTransaction', [Buffer.from(raw).toString('base64'), { encoding: 'base64', preflightCommitment: 'confirmed', maxRetries: 3 }]);
  }
}
