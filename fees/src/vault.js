// The fee vault as seen from JavaScript: where its accounts are, what they say, how to call it.
import { PublicKey, SystemProgram, TransactionInstruction } from '@solana/web3.js';
import { ZEC } from './quotes.js';

const address = (s) => new PublicKey(s);
const find = (program, ...seeds) => PublicKey.findProgramAddressSync(seeds.map((s) => (typeof s === 'string' ? Buffer.from(s) : s.toBuffer())), program)[0];
export const le64 = (n) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(n)); return b; };
export const lenText = (s) => { const t = Buffer.from(s, 'utf8'), n = Buffer.alloc(4); n.writeUInt32LE(t.length); return Buffer.concat([n, t]); };
/** Accounts in the order a program expects them: + for one that is written to, ! for a signer. */
export const metas = (pairs) => pairs.map(([how, pubkey]) => ({ pubkey, isWritable: how.includes('+'), isSigner: how.includes('!') }));

export const LAUNCHLAB = address('LanMV9sAd7wArD4vJFi2qDdfnVhFxYSUg6eADduJ3uj');
export const POOLS = address('CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C');
export const LOCKER = address('LockrWmn6K5twhz3y9w1dQERbmgSaRkfnTeTKbpofwE');
export const WRAPPED_SOL = address('So11111111111111111111111111111111111111112');
export const TOKEN = address('TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA');
export const TOKEN_2022 = address('TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb');
export const ASSOCIATED = address('ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL');
export const LOADER = address('BPFLoaderUpgradeab1e11111111111111111111111');
/** Raydium's 2.31 percent tier for the pool after the launch curve. */
export const POOL_SETTINGS = address('2LUhdN19zFJU7fUjWyRB5CfHmGSsA32NhL7qHmNj2rnB');
const MEMO = address('MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr');
const NONE = SystemProgram.programId;
const POOL_SIGNER = find(POOLS, 'vault_and_lp_mint_auth_seed');
const LOCK_SIGNER = find(LOCKER, 'lock_cp_authority_seed');
const PLATFORM_FEE_SIGNER = find(LAUNCHLAB, 'platform_fee_vault_auth_seed');

export const OP = { open: 10, register: 11, collect: 12, burn: 14, withdraw: 15 };
/** SOL in the vault for the rent of its accounts. It stays there. */
export const RENT_FUND = 15_000_000n;
const FAULTS = ['UnknownOp', 'Malformed', 'MissingSignature', 'WrongAccount', 'AlreadyOpen', 'NotDeployer', 'BadCustodian', 'CallNotListed', 'PaysSomeoneElse',
  'VaultTouched', 'CoinAlreadyRegistered', 'NoCoinYet', 'NotOurCoin', 'BurnMismatch', 'NotCustodian', 'MoreThanHeld', 'NotWithdrawable', 'NumberTooLarge'];
export const faultName = (code) => FAULTS[code - 6100] ?? null;

export const holding = (owner, mint, program = TOKEN) => find(ASSOCIATED, owner, program, mint);
export const launchOf = (coin, quote = ZEC.mint) => find(LAUNCHLAB, 'pool', coin, quote);
export const lockOf = (position) => find(LOCKER, 'locked_liquidity', position);
export function poolOf(coin, quote = ZEC.mint) {
  const pair = Buffer.compare(coin.toBuffer(), quote.toBuffer()) < 0 ? [coin, quote] : [quote, coin];
  return find(POOLS, 'pool', POOL_SETTINGS, ...pair);
}
export function openAccount(payer, owner, mint, program = TOKEN) {
  return new TransactionInstruction({ programId: ASSOCIATED, data: Buffer.from([1]), keys: metas([['+!', payer], ['+', holding(owner, mint, program)], ['', owner], ['', mint], ['', NONE], ['', program]]) });
}

const keyAt = (data, at) => new PublicKey(data.subarray(at, at + 32));
export const amountIn = (account) => (account?.data.length >= 165 ? account.data.readBigUInt64LE(64) : 0n);

/** The vault's ledger, 160 bytes. */
export function readLedger(data) {
  if (data.length !== 160 || data[0] !== 1) throw new Error('this account is not a fee vault ledger');
  const [withdrawn, burned, burns] = [8, 16, 24].map((at) => data.readBigUInt64LE(at));
  const coin = keyAt(data, 32);
  return { withdrawn, burned, burns, coin: coin.equals(PublicKey.default) ? null : coin, quote: keyAt(data, 64), custodian: keyAt(data, 96), launcher: keyAt(data, 128) };
}
/** A Raydium pool, turned so that we know which side is the quote. Raydium sorts the two by address. */
export function readPool(id, data, quoteMint = ZEC.mint) {
  const side = (vault, mint, program, fee) => ({ vault: keyAt(data, vault), mint: keyAt(data, mint), program: keyAt(data, program), creatorFee: data.readBigUInt64LE(fee) });
  const first = side(72, 168, 232, 397), second = side(104, 200, 264, 405);
  const [quote, coin] = first.mint.equals(quoteMint) ? [first, second] : [second, first];
  return { id, settings: keyAt(data, 8), creator: keyAt(data, 40), shares: keyAt(data, 136), first, second, quote, coin };
}
export const readAuthority = (programData) => (programData?.data.readUInt32LE(0) === 3 && programData.data[12] === 1 ? keyAt(programData.data, 13) : null);

/** Data of Raydium's create platform call: all liquidity is locked, nothing for a creator, nothing burned by Raydium. */
export const platformData = ({ name, site, image, feeRate }) =>
  Buffer.concat([Buffer.from('b05ac4affd71dc14', 'hex'), le64(1_000_000), le64(0), le64(0), le64(feeRate), lenText(name), lenText(site), lenText(image), le64(0), le64(0)]);

export class Vault {
  constructor(program, quote = ZEC) {
    this.program = address(program);
    this.quote = quote;
    this.ledger = find(this.program, 'ledger');
    this.address = find(this.program, 'vault');
    this.furnace = find(this.program, 'furnace');
    this.programData = find(LOADER, this.program);
    this.platform = find(LAUNCHLAB, 'platform_config', this.address);
    this.curveFees = find(LAUNCHLAB, 'platform_fee_vault_seed', this.platform, quote.mint);
    this.purse = holding(this.address, quote.mint);
  }
  #call(op, accounts, body = Buffer.alloc(0)) { return new TransactionInstruction({ programId: this.program, keys: metas(accounts), data: Buffer.concat([Buffer.from([op]), body]) }); }

  open({ launcher, custodian, platform }) {
    return this.#call(OP.open, [['+!', launcher], ['+', this.ledger], ['+', this.address], ['', this.quote.mint], ['', this.programData], ['+', this.platform], ['', POOL_SETTINGS], ['', LAUNCHLAB], ['', NONE]], Buffer.concat([custodian.toBuffer(), platformData(platform)]));
  }
  register(signer, coin) { return this.#call(OP.register, [['!', signer], ['+', this.ledger], ['', coin], ['', launchOf(coin, this.quote.mint)]]); }
  #collect(raydium, accounts, body) { return this.#call(OP.collect, [['', this.ledger], ['+', this.address], ['+', this.purse], ['', raydium], ...accounts], Buffer.from(body, 'hex')); }
  /** Our part of the fees on the launch curve. Strangers can launch on our platform against another mint, hence the choice. */
  collectCurve(mint = this.quote.mint) {
    return this.#collect(LAUNCHLAB, [['+', this.address], ['', PLATFORM_FEE_SIGNER], ['', this.platform], ['+', find(LAUNCHLAB, 'platform_fee_vault_seed', this.platform, mint)], ['+', holding(this.address, mint)], ['', mint], ['', TOKEN], ['', NONE], ['', ASSOCIATED]], '75f1c6a8f8da501d');
  }
  /** The creator fee of the pool. */
  collectPool({ id, settings, first, second }) {
    return this.#collect(POOLS, [['+', this.address], ['', POOL_SIGNER], ['+', id], ['', settings], ['+', first.vault], ['+', second.vault], ['', first.mint], ['', second.mint],
      ['+', holding(this.address, first.mint, first.program)], ['+', holding(this.address, second.mint, second.program)], ['', first.program], ['', second.program], ['', ASSOCIATED], ['', NONE],
      ['', find(POOLS, 'creator_fee_share', this.address, settings)]], '1416567bc61cdb84');
  }
  /** What the locked liquidity has earned. The liquidity itself cannot be taken out. */
  collectLocked({ id, shares, first, second }, position) {
    return this.#collect(LOCKER, [['', LOCK_SIGNER], ['', this.address], ['+', holding(this.address, position)], ['+', lockOf(position)], ['', POOLS], ['', POOL_SIGNER], ['+', id], ['+', shares],
      ['+', holding(this.address, first.mint, first.program)], ['+', holding(this.address, second.mint, second.program)], ['+', first.vault], ['+', second.vault], ['', first.mint], ['', second.mint],
      ['+', holding(LOCK_SIGNER, shares)], ['', TOKEN], ['', TOKEN_2022], ['', MEMO]], '081e33c7d1b8f785ffffffffffffffff');
  }
  burn(coin, program = TOKEN, from = holding(this.address, coin, program)) {
    return this.#call(OP.burn, [['+', this.ledger], ['', this.address], ['+', coin], ['+', from], ['', program], ['', this.furnace]]);
  }
  /** Into the custodian's own account for the mint, which has to exist. Leave the amount out to withdraw everything. */
  withdraw(custodian, amount, mint = this.quote.mint, to = holding(custodian, mint)) {
    return this.#call(OP.withdraw, [['!', custodian], ['+', this.ledger], ['', this.address], ['', mint], ['+', holding(this.address, mint)], ['+', to], ['', TOKEN]], amount === undefined ? undefined : le64(amount));
  }
  /** The loader's "set authority": whoever holds it can replace the program. */
  passAuthority(from, to) { return new TransactionInstruction({ programId: LOADER, data: Buffer.from([4, 0, 0, 0]), keys: metas([['+', this.programData], ['!', from], ['', to]]) }); }
}
