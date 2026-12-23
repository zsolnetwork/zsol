// Shared by the tests. Stand-ins live here only; nothing in src imports this file.
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { randomBytes } from 'node:crypto';
import * as T from '../../web/client/tx.js';
import { config } from '../src/config.js';

export const tmp = () => fs.mkdtempSync(path.join(os.tmpdir(), 'mining-'));
export const person = async () => { const secret = new Uint8Array(randomBytes(32)); return { secret, address: await T.publicKey(secret), key: T.b58encode(T.concat(secret, T.key32(await T.publicKey(secret)))) }; };
export const conf = (over = {}) => ({ ...config, data: tmp(), mongoUri: '', siteUrl: '', attemptsPerMinute: 1000, walletsPerIpPerDay: 1000, ...over });
export const STREAMFLOW = 'strmRqUCoQUgGUan5YhzUZa6KqdzwX5L6FpUxfmKg5m';
export const TOKEN = 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA';
// A Streamflow account with the fields that we read.
export function lockBytes({ recipient, mint, withdrawn = 0n, start, period = 1n, perPeriod, deposited, cliffAmount = 0n, canceledAt = 0n, pausedAt = 0n, end = 0, cancelable = false }) {
  const b = Buffer.alloc(1104); const u = (o, v) => b.writeBigUInt64LE(BigInt(v), o);
  u(17, withdrawn); u(25, canceledAt); u(33, end); b[457] = cancelable ? 1 : 0; Buffer.from(T.key32(recipient)).copy(b, 113); Buffer.from(T.key32(mint)).copy(b, 177); u(409, start); u(417, deposited); u(425, period); u(433, perPeriod); u(441, start); u(449, cliffAmount); u(672, pausedAt); return b;
}
export const mintBytes = (supply, decimals) => { const b = Buffer.alloc(82); b.writeBigUInt64LE(BigInt(supply), 36); b[44] = decimals; b[45] = 1; return b; };
export const holding = (mint, owner, amount) => { const b = Buffer.alloc(165); Buffer.from(T.key32(mint)).copy(b, 0); Buffer.from(T.key32(owner)).copy(b, 32); b.writeBigUInt64LE(BigInt(amount), 64); b[108] = 1; return b; };
// The plan of the default settings as three accounts: 200 million over 182 days, 4/7, 2/7 and 1/7. `at` is the start of the first one.
export const LENGTH = (182 * 86_400) / 3; export const UNIT = 1_000_000n; export const PART = [4n, 2n, 1n].map((w) => (200_000_000n * UNIT * w) / 7n);
export const plan = ({ recipient, mint, at, withdrawn = [0n, 0n, 0n], change = {} }) => PART.map((deposited, i) => lockBytes({ recipient, mint, start: at + i * LENGTH, end: at + (i + 1) * LENGTH, period: 1n, perPeriod: deposited / BigInt(LENGTH) + 1n, deposited, withdrawn: withdrawn[i], ...change[i] }));
// A chain in memory: it keeps what was sent and says what it is told to say.
export class FakeRpc {
  constructor() { this.accounts = new Map(); this.sent = []; this.status = new Map(); this.height = 1000; this.lost = false; }
  async account(a) { return this.accounts.get(a) || null; }
  async call(m, p) {
    if (m === 'getLatestBlockhash') return { value: { blockhash: T.b58encode(randomBytes(32)), lastValidBlockHeight: this.height + 150 } };
    if (m === 'getBlockHeight') return this.height;
    if (m === 'getSignatureStatuses') return { value: [this.status.get(p[0][0]) || null] };
    if (m === 'getTransaction') return null;
    if (m === 'sendTransaction') { const sig = T.b58encode(Buffer.from(p[0], 'base64').subarray(1, 65)); this.sent.push(sig); if (!this.lost) this.status.set(sig, { confirmationStatus: 'finalized', err: null }); return sig; }
    throw new Error(m);
  }
}
