// Client side of the escrow program: addresses, instruction builders, account decoders.
import { createHash } from 'node:crypto';
import { PublicKey, SystemProgram, Transaction, TransactionInstruction } from '@solana/web3.js';
import bs58 from 'bs58';

export const LOADER_V3 = new PublicKey('BPFLoaderUpgradeab1e11111111111111111111111');
export const MEMO_PROGRAMS = new Set([
  'MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr',
  'Memo1UhkJRfHyvLMcVucJwxXeuD728EqVDDwQDxFMNo',
]);
export const SYSTEM = SystemProgram.programId.toBase58();
/** Matches MIN_DEPOSIT in the program; below it an empty destination could not be rent exempt. */
export const MIN_LAMPORTS = 1_000_000n;
export const ERRORS = [null, 'BadData', 'MissingSignature', 'BadAccount', 'AlreadyInitialized',
  'NotUpgradeAuthority', 'BadAttestorSet', 'BadLimits', 'BadTimelock', 'Paused', 'BelowMinimum',
  'OverDepositCap', 'NotAnAttestor', 'BelowThreshold', 'OverTxLimit', 'OverDayLimit',
  'AlreadyReleased', 'ExceedsDeposits', 'VaultShort', 'NotAdmin', 'NothingPending',
  'TimelockActive', 'Overflow'];

export const u64 = (v) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(v)); return b; };
export const i64 = (v) => { const b = Buffer.alloc(8); b.writeBigInt64LE(BigInt(v)); return b; };
const key = (k) => new PublicKey(k);
const meta = (k, isWritable = false, isSigner = false) => ({ pubkey: key(k), isWritable, isSigner });
const ix = (programId, tag, data, keys) =>
  new TransactionInstruction({ programId: key(programId), keys, data: Buffer.concat([Buffer.from([tag]), ...data]) });

const pda = (seeds, program) => PublicKey.findProgramAddressSync(seeds, key(program))[0];
export const configAddress = (program) => pda([Buffer.from('config')], program);
export const vaultAddress = (program) => pda([Buffer.from('vault')], program);
export const recordAddress = (program, id) => pda([Buffer.from('w'), id], program);
export const programDataAddress = (program) => pda([key(program).toBuffer()], LOADER_V3);

const setBytes = (m, keys) => [Buffer.from([m, keys.length]), ...keys.map((k) => key(k).toBuffer())];
const limitBytes = (l) => [u64(l.perTx), u64(l.perDay), u64(l.cap)];

export const initIx = (p, { authority, admin, timelock, limits, supply = 0n, threshold, attestors }) =>
  ix(p, 0, [key(admin).toBuffer(), i64(timelock), ...limitBytes(limits), u64(supply), ...setBytes(threshold, attestors)], [
    meta(authority, true, true), meta(configAddress(p), true), meta(vaultAddress(p), true),
    meta(programDataAddress(p)), meta(SYSTEM)]);
export const depositIx = (p, { depositor, lamports, dest }) =>
  ix(p, 1, [u64(lamports), key(dest).toBuffer()], [
    meta(depositor, true, true), meta(configAddress(p), true), meta(vaultAddress(p), true), meta(SYSTEM)]);
export const releaseIx = (p, { payer, id, dest, lamports, attestors }) =>
  ix(p, 2, [id, u64(lamports)], [
    meta(payer, true, true), meta(configAddress(p), true), meta(vaultAddress(p), true),
    meta(recordAddress(p, id), true), meta(dest, true), meta(SYSTEM),
    ...attestors.map((a) => meta(a, false, true))]);
const adminIx = (tag) => (p, admin, data) =>
  ix(p, tag, data, [meta(admin, false, true), meta(configAddress(p), true)]);
export const pauseIx = (p, admin, flags) => adminIx(3)(p, admin, [Buffer.from([flags])]);
export const proposeAttestorsIx = (p, admin, threshold, keys) => adminIx(4)(p, admin, setBytes(threshold, keys));
export const applyAttestorsIx = (p) => ix(p, 5, [], [meta(configAddress(p), true)]);
export const setLimitsIx = (p, admin, limits) => adminIx(6)(p, admin, limitBytes(limits));
export const applyLimitsIx = (p) => ix(p, 7, [], [meta(configAddress(p), true)]);
export const cancelIx = (p, admin, flags) => adminIx(8)(p, admin, [Buffer.from([flags])]);

export function decodeConfig(data) {
  const b = Buffer.from(data);
  if (b.length !== 726 || b[0] !== 1) throw new Error('not a bridge config account');
  const u = (o) => b.readBigUInt64LE(o), i = (o) => b.readBigInt64LE(o);
  const k = (o) => bs58.encode(b.subarray(o, o + 32));
  const limits = (o) => ({ perTx: u(o), perDay: u(o + 8), cap: u(o + 16) });
  const set = (o) => ({ threshold: b[o], keys: Array.from({ length: b[o + 1] }, (_, n) => k(o + 2 + 32 * n)) });
  return {
    pausedDeposits: !!(b[1] & 1), pausedReleases: !!(b[1] & 2), admin: k(2), vault: k(34), timelock: i(66),
    limits: limits(74), pendingLimits: i(122) ? { ...limits(98), eta: i(122) } : null,
    deposited: u(130), released: u(138), deposits: u(146), releases: u(154),
    day: i(162), dayReleased: u(170), setVersion: u(178), set: set(186), supply: u(710), base: u(718),
    pendingSet: i(444) ? { ...set(452), eta: i(444) } : null,
  };
}
export function decodeRecord(data) {
  const b = Buffer.from(data);
  if (b.length !== 49 || b[0] !== 2) throw new Error('not a withdrawal record');
  return { dest: bs58.encode(b.subarray(1, 33)), lamports: b.readBigUInt64LE(33), slot: b.readBigUInt64LE(41) };
}

const sha = (...parts) => { const h = createHash('sha256'); for (const p of parts) h.update(p); return h.digest(); };

/** 32 bytes for a format 2 transaction, 64 for all others. Names are checked in chain.js. */
export function nameBytes(name) {
  if (/^[0-9a-f]{64}$/.test(name)) return Buffer.from(name, 'hex');
  const b = bs58.decode(name);
  if (b.length !== 64 || bs58.encode(b) !== name) throw new Error('not a transaction name');
  return b;
}

/** 32 byte id of one return: our chain's genesis, the transaction and the instruction inside it. */
export const withdrawalId = (genesis, signature, index) =>
  sha('bridge-withdrawal-v1', bs58.decode(genesis), nameBytes(signature), String(index));

/** 32 byte id of one credit on our chain; its record account exists if and only if it was paid. */
export const creditId = (genesis, program, signature, index) =>
  sha('bridge-credit-v2', bs58.decode(genesis), key(program).toBuffer(), nameBytes(signature), String(index));

/** Deposits in one successful transaction, including ones made through another program. */
export function parseDeposits(tx, program) {
  if (tx.err) return [];
  const vault = vaultAddress(program).toBase58();
  return tx.ixs.filter((i) => i.program === String(program) && i.data[0] === 1 && i.data.length === 41 && i.accounts[2] === vault && i.accounts[0] !== vault)
    .map((i) => ({ index: i.index, from: i.accounts[0], lamports: i.data.readBigUInt64LE(1), dest: bs58.encode(i.data.subarray(9, 41)) }));
}

export const returnMemo = (codename, dest) => `${codename}:unwrap:${dest}`;

function memoDest(text, codename) {
  const prefix = `${codename}:unwrap:`;
  if (!text.startsWith(prefix)) return null;
  try {
    const raw = text.slice(prefix.length);
    const k = new PublicKey(raw);
    return k.toBase58() === raw && !k.equals(PublicKey.default) ? raw : null;
  } catch { return null; }
}

/**
 * Coins arriving in the reserve. Two forms can be routed home: the program's own Deposit
 * instruction, which carries the destination, or a top level system transfer whose very next top
 * level instruction is a memo with the destination. Any other transfer is reported with dest null,
 * so it can be held and shown but never paid to a guess.
 */
export function parseReturns(tx, program, codename) {
  if (tx.err) return [];
  const reserve = vaultAddress(program).toBase58();
  const out = parseDeposits(tx, program);
  const top = new Map(tx.ixs.filter((i) => !i.index.includes('.')).map((i) => [Number(i.index), i]));
  tx.ixs.forEach((i, n) => {
    if (i.program !== SYSTEM || i.data.length < 12) return;
    const kind = i.data.readUInt32LE(0);
    // 2 = Transfer [from, to], 11 = TransferWithSeed [from, base, to]
    const to = kind === 2 ? i.accounts[1] : kind === 11 ? i.accounts[2] : null;
    // Instructions are in execution order, so a Deposit is followed at once by its own transfer.
    if (to !== reserve || out.some((d) => d.index === tx.ixs[n - 1]?.index)) return;
    const lamports = i.data.readBigUInt64LE(4);
    if (lamports === 0n) return;
    const next = i.index.includes('.') ? null : top.get(Number(i.index) + 1);
    const dest = next && MEMO_PROGRAMS.has(next.program) ? memoDest(next.data.toString('utf8'), codename) : null;
    out.push({ index: i.index, from: i.accounts[0], lamports, dest });
  });
  return out;
}

/** The one transaction that pays a withdrawal on mainnet or a credit on our chain. Relayer and attestors each build it themselves. */
export function releaseTx(program, w, { payer, attestors, blockhash }) {
  const tx = new Transaction({ feePayer: key(payer), recentBlockhash: blockhash });
  return tx.add(releaseIx(program, { ...w, payer, attestors: [...attestors].sort() }));
}
