// A Solana chain inside the test process, running Raydium's programs exactly as they are on mainnet.
import fs from 'node:fs';
import { createRequire } from 'node:module';
import { fileURLToPath } from 'node:url';
import { FailedTransactionMetadata, LiteSVM } from 'litesvm';
import { AddressLookupTableAccount, ComputeBudgetProgram, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, TransactionMessage, VersionedTransaction } from '@solana/web3.js';
import * as spl from '@solana/spl-token';
import BN from 'bn.js';
import bs58 from 'bs58';
import { ZEC } from '../src/quotes.js';
import { ASSOCIATED, LAUNCHLAB, LOADER, LOCKER, POOLS, POOL_SETTINGS, TOKEN, TOKEN_2022, Vault, WRAPPED_SOL, amountIn, faultName, holding, launchOf, le64, lockOf, metas, poolOf, readLedger, readPool } from '../src/vault.js';

export const raydium = createRequire(import.meta.url)('@raydium-io/raydium-sdk-v2');
export const CHAIN = fileURLToPath(new URL('./chain/', import.meta.url));
export const VAULT_CODE = fileURLToPath(new URL('../program/deploy/fee_vault.so', import.meta.url));
export const ready = fs.existsSync(CHAIN);
export const SOL = 1_000_000_000n;
export const PLATFORM = { name: 'ZSOL', site: 'https://zsol.network', image: 'https://zsol.network/token.png', feeRate: 27_500 };
const MOVER = new PublicKey('RAYpQbFNq9i3mu6cKpTKKRwwHFDeK5AuZz8xvxUrCgw');
const NAMES = new PublicKey('metaqbxxUerdq28cj1RbAWkYQm3ybzjb6a8bt518x1s');
const LOCK_SIGNER = new PublicKey('3f7GcQFG397GAaEnv51zR6tsTVihYRydnydDD1cXekxH');
const big = (n) => new BN(String(n));
const pda = (program, ...seeds) => PublicKey.findProgramAddressSync(seeds.map((s) => (typeof s === 'string' ? Buffer.from(s) : s.toBuffer())), program)[0];
const launchSigner = raydium.getPdaLaunchpadAuth(LAUNCHLAB).publicKey;
const poolSigner = pda(POOLS, 'vault_and_lp_mint_auth_seed');

export const programFiles = () => fs.readdirSync(CHAIN).filter((f) => f.endsWith('.so')).map((f) => [f.slice(0, -3), CHAIN + f]);

export class Sim {
  constructor({ rentPerByte, quote = ZEC } = {}) {
    this.quote = quote;
    this.vm = new LiteSVM();
    if (rentPerByte) { const r = this.vm.getRent(); r.lamportsPerByteYear = BigInt(rentPerByte); this.vm.setRent(r); }
    this.seen = new Set(); // every address that took part, to look accounts up by owner and to export them
    for (const [id, file] of programFiles()) this.vm.addProgramFromFile(id, file);
    for (const f of fs.readdirSync(CHAIN).filter((x) => x.endsWith('.json'))) {
      const a = JSON.parse(fs.readFileSync(CHAIN + f));
      this.put(f.slice(0, -5), a.owner, a.lamports, Buffer.from(a.data, 'base64'));
    }
  }
  put(id, owner, lamports, data = Buffer.alloc(0)) {
    this.seen.add(String(id));
    this.vm.setAccount({ address: String(id), programAddress: String(owner), lamports: BigInt(lamports), data: new Uint8Array(data), space: BigInt(data.length), executable: false });
  }
  read(id) {
    const a = this.vm.getAccount(String(id));
    return a.exists ? { owner: new PublicKey(a.programAddress), lamports: Number(a.lamports), data: Buffer.from(a.data), executable: a.executable } : null;
  }
  lamports(id) { return BigInt(this.read(id)?.lamports ?? 0); }
  /** As much of the quote as `n` SOL are on a curve that takes 85 SOL. Lets the same story run against any quote. */
  q(n) { return (BigInt(Math.round(n * 1000)) * this.quote.fullAt) / 85_000n; }
  held(owner, mint = this.quote.mint) { return amountIn(this.read(holding(owner, mint))); }
  /** Puts ZEC in somebody's account out of thin air, since nobody here can mint it. */
  fund(owner, amount) {
    const data = Buffer.alloc(165); ZEC.mint.toBuffer().copy(data, 0); owner.toBuffer().copy(data, 32); data.writeBigUInt64LE(amount, 64); data[108] = 1;
    this.put(holding(owner, ZEC.mint), TOKEN, this.vm.minimumBalanceForRentExemption(165n), data);
  }
  coins(owner, coin) { return amountIn(this.read(holding(owner, coin.mint, coin.kind))); }
  supply(coin) { return this.read(coin.mint).data.readBigUInt64LE(36); }
  person(sol = 10n, zec = 0n) { const p = Keypair.generate(); this.seen.add(p.publicKey.toBase58()); this.vm.airdrop(p.publicKey.toBase58(), sol * SOL); if (zec) this.fund(p.publicKey, zec * 100_000_000n); return p; }
  wait(seconds) { const c = this.vm.getClock(); c.unixTimestamp += seconds; this.vm.setClock(c); }

  submit(bytes) {
    const tx = VersionedTransaction.deserialize(bytes);
    tx.message.staticAccountKeys.forEach((id) => this.seen.add(id.toBase58()));
    const answer = tx.version === 'legacy' ? this.vm.inner.sendLegacyTransaction(new Uint8Array(bytes)) : this.vm.inner.sendVersionedTransaction(new Uint8Array(bytes));
    if (!(answer instanceof FailedTransactionMetadata)) return { done: true, units: Number(answer.computeUnitsConsumed()), bytes: bytes.length };
    const logs = answer.meta().logs(), code = Number(logs.join(' ').match(/custom program error: (0x[0-9a-f]+)/)?.[1] ?? NaN);
    return { done: false, code, fault: faultName(code) ?? (code || String(answer.err())), logs };
  }
  /** The first person pays. */
  attempt(people, ...instructions) {
    people = [people].flat();
    this.vm.expireBlockhash();
    const tx = new Transaction({ feePayer: people[0].publicKey, recentBlockhash: this.vm.latestBlockhash() }).add(ComputeBudgetProgram.setComputeUnitLimit({ units: 900_000 }), ...instructions.flat());
    tx.sign(...people);
    return this.submit(tx.serialize());
  }
  do(people, ...instructions) {
    const r = this.attempt(people, ...instructions);
    if (!r.done) throw new Error(`${r.fault}\n${r.logs.join('\n')}`);
    return r;
  }

  install(deployer) {
    const vault = new Vault(Keypair.generate().publicKey, this.quote);
    this.vm.addProgramFromFile(vault.program.toBase58(), VAULT_CODE);
    const before = this.read(vault.programData), head = Buffer.alloc(45);
    head[0] = 3; head[12] = 1; deployer.toBuffer().copy(head, 13);
    this.put(vault.programData, LOADER, before?.lamports ?? SOL, Buffer.concat([head, before?.data.subarray(45) ?? fs.readFileSync(VAULT_CODE)]));
    return vault;
  }
  ledger(vault) { const b = readLedger(this.read(vault.ledger).data), held = this.held(vault.address); return { ...b, held, income: held + b.withdrawn }; }

  /** `first` decides on which side of the later pool the coin ends up. */
  launch(by, { creator, platform, extended = false, first, quote = this.quote }) {
    const Q = quote.mint; let key;
    do key = Keypair.generate(); while (first !== undefined && first !== Buffer.compare(key.publicKey.toBuffer(), Q.toBuffer()) < 0);
    const mint = key.publicKey, pool = launchOf(mint, Q), box = (m) => pda(LAUNCHLAB, 'pool_vault', pool, m);
    const shape = { type: 'ConstantCurve', migrateType: 'cpmm', supply: big(10n ** 15n), totalSellA: big(793_100_000_000_000n), totalFundRaisingB: big(quote.fullAt) };
    const head = [LAUNCHLAB, by.publicKey, creator, quote.curve, platform, launchSigner, pool, mint, Q, box(mint), box(Q)], tail = [6, 'ZSOL', 'ZSOL', 'https://zsol.network/token.json', shape, big(0), big(0), big(0), 0];
    this.do([by, key], extended ? raydium.initializeWithToken2022(...head, TOKEN, ...tail) : raydium.initializeV2(...head, raydium.getPdaMetadataKey(mint).publicKey, TOKEN, ...tail));
    return { mint, kind: extended ? TOKEN_2022 : TOKEN, pool, box, creator, platform, quote };
  }
  /** What has to happen before `who` can pay with the quote: nothing for ZEC, which sits in an account already. */
  pay(who, amount) { return this.quote.mint.equals(WRAPPED_SOL) ? this.wrap(who, amount) : []; }
  wrap(who, lamports) {
    const me = who.publicKey, w = holding(me, WRAPPED_SOL);
    return [spl.createAssociatedTokenAccountIdempotentInstruction(me, w, me, WRAPPED_SOL), SystemProgram.transfer({ fromPubkey: me, toPubkey: w, lamports }), spl.createSyncNativeInstruction(w)];
  }
  open(payer, owner, coin) { return spl.createAssociatedTokenAccountIdempotentInstruction(payer.publicKey, holding(owner, coin.mint, coin.kind), owner, coin.mint, coin.kind); }
  give(from, to, coin, amount) {
    return [this.open(from, to, coin), spl.createTransferInstruction(holding(from.publicKey, coin.mint, coin.kind), holding(to, coin.mint, coin.kind), from.publicKey, amount, [], coin.kind)];
  }
  /** On the launch curve. `buy` takes an amount of the quote, `sell` coins. */
  curve(who, coin, { buy, sell }) {
    const me = who.publicKey, Q = coin.quote.mint, call = buy ? raydium.buyExactInInstruction : raydium.sellExactInInstruction;
    return this.do(who, Q.equals(WRAPPED_SOL) ? this.wrap(who, buy ?? 0n) : [], this.open(who, me, coin), call(LAUNCHLAB, me, launchSigner, coin.quote.curve, coin.platform, coin.pool, holding(me, coin.mint, coin.kind), holding(me, Q),
      coin.box(coin.mint), coin.box(Q), coin.mint, Q, coin.kind, TOKEN, raydium.getPdaPlatformVault(LAUNCHLAB, coin.platform, Q).publicKey, raydium.getPdaCreatorVault(LAUNCHLAB, coin.creator, Q).publicKey,
      big(buy ?? sell), big(1), big(0)));
  }

  /** Once the curve is full, a wallet of Raydium's moves the coin to a pool. We lack that signature, so the check rests here. */
  graduate(coin) {
    const { mint } = coin, Q = coin.quote.mint, id = poolOf(mint, Q), shares = pda(POOLS, 'pool_lp_mint', id), slip = Keypair.generate().publicKey, position = Keypair.generate().publicKey;
    const holder = raydium.PlatformConfig.decode(this.read(coin.platform).data).platformLockNftWallet;
    const pair = [mint, Q].sort((a, b) => Buffer.compare(a.toBuffer(), b.toBuffer())), at = (s) => new PublicKey(s);
    const keys = metas([['+!', MOVER], ['+', mint], ['', Q], ['', coin.platform], ['', POOLS], ['+', id], ['', poolSigner], ['+', shares], ['+', pda(POOLS, 'pool_vault', id, mint)], ['+', pda(POOLS, 'pool_vault', id, Q)],
      ['', POOL_SETTINGS], ['+', at('DNXgeM9EiiaAbaWvwjHj9fQQLAX5ZsfHyvmYUNRAdNC8')], ['+', pda(POOLS, 'observation', id)], ['', LOCKER], ['', LOCK_SIGNER], ['+', holding(LOCK_SIGNER, shares)], ['+', launchSigner], ['+', coin.pool], ['+', coin.quote.curve],
      ['+', coin.box(mint)], ['+', coin.box(Q)], ['+', holding(launchSigner, shares)], ['', TOKEN], ['', TOKEN_2022], ['', ASSOCIATED], ['', SystemProgram.programId], ['', at('SysvarRent111111111111111111111111111111111')], ['', NAMES],
      ['+', holder], ['+!', position], ['+', holding(holder, position)], ['+', lockOf(position)], ['+', raydium.getPdaMetadataKey(position).publicKey], ['+', coin.creator], ['', pda(POOLS, 'permission', launchSigner)], ['+', coin.creator],
      ...pair.map((m) => ['', pda(POOLS, 'support_mint', m)])]);
    keys.forEach((k) => this.seen.add(k.pubkey.toBase58()));
    // More accounts than a plain transaction can name, hence the lookup table.
    const listed = keys.filter((k) => !k.isSigner).map((k) => k.pubkey), table = Buffer.concat([Buffer.alloc(56), ...listed.map((x) => x.toBuffer())]);
    table[0] = 1; table.fill(0xff, 4, 12);
    this.put(slip, 'AddressLookupTab1e1111111111111111111111111', SOL, table);
    this.vm.warpToSlot(this.vm.getClock().slot + 400n); this.vm.expireBlockhash();
    const instructions = [ComputeBudgetProgram.setComputeUnitLimit({ units: 700_000 }), new TransactionInstruction({ programId: LAUNCHLAB, keys, data: Buffer.from('885cc8671cda908c', 'hex') })];
    const message = new TransactionMessage({ payerKey: MOVER, recentBlockhash: this.vm.latestBlockhash(), instructions }).compileToV0Message([new AddressLookupTableAccount({ key: slip, state: AddressLookupTableAccount.deserialize(table) })]);
    this.vm.withSigverify(false);
    const r = this.submit(new VersionedTransaction(message).serialize());
    this.vm.withSigverify(true);
    if (!r.done) throw new Error(`${r.fault}\n${r.logs.join('\n')}`);
    this.wait(60n);
    return { ...coin, id, position, positionAccount: holding(holder, position), locked: holding(LOCK_SIGNER, shares) };
  }
  market(coin) { return readPool(coin.id, this.read(coin.id).data, coin.quote.mint); }
  /** In the pool after bonding. */
  trade(who, coin, { buy, sell }) {
    const me = who.publicKey, p = this.market(coin), [give, take] = buy ? [p.quote, p.coin] : [p.coin, p.quote];
    const keys = metas([['+!', me], ['', poolSigner], ['', POOL_SETTINGS], ['+', coin.id], ['+', holding(me, give.mint, give.program)], ['+', holding(me, take.mint, take.program)], ['+', give.vault], ['+', take.vault],
      ['', give.program], ['', take.program], ['', give.mint], ['', take.mint], ['+', pda(POOLS, 'observation', coin.id)]]);
    return this.do(who, this.pay(who, buy ?? 0n), this.open(who, me, coin), new TransactionInstruction({ programId: POOLS, keys, data: Buffer.concat([Buffer.from('8fbe5adac41e33de', 'hex'), le64(buy ?? sell), le64(0)]) }));
  }

  /** As much of web3.js's Connection as our code uses. */
  rpc() {
    const sim = this, landed = new Map(), history = [];
    const purses = (names) => names.map((id, accountIndex) => ({ accountIndex, a: sim.read(id) })).filter(({ a }) => a?.owner.equals(TOKEN) && a.data.length === 165).map(({ accountIndex, a }) => ({ accountIndex, uiTokenAmount: { amount: String(amountIn(a)) } }));
    return {
      getAccountInfo: async (id) => sim.read(id), getMultipleAccountsInfo: async (ids) => ids.map((id) => sim.read(id)), getBalance: async (id) => Number(sim.lamports(id)), getBlockHeight: async () => 0,
      getMinimumBalanceForRentExemption: async (n) => Number(sim.vm.minimumBalanceForRentExemption(BigInt(n))),
      // The VM knows one blockhash at a time, too few for senders that work side by side, so any will do here.
      getLatestBlockhash: async () => { sim.vm.withBlockhashCheck(false); return { blockhash: Keypair.generate().publicKey.toBase58(), lastValidBlockHeight: 100 }; },
      getTokenAccountsByOwner: async (owner) => ({ value: [...sim.seen].map((id) => ({ pubkey: new PublicKey(id), account: sim.read(id) })).filter(({ account: a }) => a?.owner.equals(TOKEN) && a.data.length === 165 && a.data.subarray(32, 64).equals(owner.toBuffer())) }),
      async simulateTransaction(tx, _signers, watch = []) {
        // Like a node without sigVerify: whoever has not signed counts as if they had.
        sim.vm.withSigverify(false);
        const r = sim.vm.inner.simulateLegacyTransaction(new Uint8Array(tx.serialize({ requireAllSignatures: false, verifySignatures: false })));
        sim.vm.withSigverify(true);
        if (r instanceof FailedTransactionMetadata) {
          const logs = r.meta().logs(), code = logs.join(' ').match(/custom program error: (0x[0-9a-f]+)/)?.[1];
          return { value: { err: code ? { InstructionError: [0, { Custom: Number(code) }] } : String(r.err()), logs } };
        }
        const after = new Map(r.postAccounts().map((x) => [bs58.encode(Buffer.from(x.address)), x.account()]));
        return { value: { err: null, logs: [], accounts: watch.map((id) => {
          const x = after.get(id.toBase58()), a = x ? { lamports: Number(x.lamports()), data: Buffer.from(x.data()) } : sim.read(id);
          return a && { lamports: a.lamports, data: [a.data.toString('base64'), 'base64'] };
        }) } };
      },
      getSignaturesForAddress: async (id) => history.filter((x) => x.tx.transaction.message.accountKeys.some((k) => k.equals(id))).map(({ signature }) => ({ signature, err: null })).reverse(),
      getTransaction: async (id) => history.find((x) => x.signature === id)?.tx ?? null,
      async sendRawTransaction(bytes) {
        const tx = Transaction.from(bytes), id = bs58.encode(tx.signature), accountKeys = tx.compileMessage().accountKeys, look = () => [accountKeys.map((k) => Number(sim.lamports(k))), purses(accountKeys)];
        const [preBalances, preTokenBalances] = look(), r = sim.submit(bytes), [postBalances, postTokenBalances] = look();
        const budget = tx.instructions.filter((ix) => ix.programId.equals(ComputeBudgetProgram.programId)).map((ix) => ix.data), units = budget.find((d) => d[0] === 2)?.readUInt32LE(1) ?? 0, price = Number(budget.find((d) => d[0] === 3)?.readBigUInt64LE(1) ?? 0n);
        if (r.done) history.push({ signature: id, tx: { transaction: { message: { accountKeys } }, meta: { fee: 5000 * tx.signatures.length + Math.ceil((units * price) / 1e6), preBalances, postBalances, preTokenBalances, postTokenBalances } } });
        if (!landed.has(id) || r.done) landed.set(id, r.done ? null : { InstructionError: [0, { Custom: r.code }] }); return id; },
      getSignatureStatuses: async (ids) => ({ value: ids.map((id) => (landed.has(id) ? { err: landed.get(id), confirmationStatus: 'finalized' } : null)) }),
    };
  }
}

/** People, an open vault, and as much of the coin's life as asked for: 'open', 'launched', 'registered' or 'bonded'. */
export function scene(until = 'registered', { first, ...options } = {}) {
  const sim = new Sim(options), s = { sim, launcher: sim.person(40n), custodian: sim.person(1n), stranger: sim.person(200n, 200n), trader: sim.person(20_000n, 20_000n), gas: sim.person(1n) };
  s.vault = sim.install(s.launcher.publicKey);
  sim.do(s.launcher, s.vault.open({ launcher: s.launcher.publicKey, custodian: s.custodian.publicKey, platform: PLATFORM }));
  if (until === 'open') return s;
  s.coin = sim.launch(s.launcher, { creator: s.vault.address, platform: s.vault.platform, first });
  if (until === 'launched') return s;
  sim.do(s.launcher, s.vault.register(s.launcher.publicKey, s.coin.mint));
  if (until === 'bonded') { sim.curve(s.trader, s.coin, { buy: sim.q(100) }); s.coin = sim.graduate(s.coin); }
  return s;
}
export { spl };
