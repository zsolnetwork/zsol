// An in-process Solana VM running the real compiled program, for tests only.
import { fileURLToPath } from 'node:url';
import { LiteSVM, FailedTransactionMetadata } from 'litesvm';
import { Keypair, PublicKey, SystemProgram, Transaction, LAMPORTS_PER_SOL } from '@solana/web3.js';
import bs58 from 'bs58';
import * as P from '../src/program.js';

export const SO = fileURLToPath(new URL('../../program/deploy/bridge.so', import.meta.url));
export const SOL = BigInt(LAMPORTS_PER_SOL);
export const DAY = 86_400n;
export const START = 1_800_000_000n;

export class Vm {
  constructor() {
    this.svm = new LiteSVM();
    this.history = [];
    this.setTime(START);
  }
  setTime(t) { const c = this.svm.getClock(); c.unixTimestamp = t; this.svm.setClock(c); }
  time() { return this.svm.getClock().unixTimestamp; }
  fund(k, lamports = 1000n * SOL) { this.svm.airdrop(String(k.publicKey ?? k), lamports); return k; }
  wallet(lamports) { return this.fund(Keypair.generate(), lamports); }
  account(a) {
    const x = this.svm.getAccount(String(a));
    return x.exists ? { lamports: BigInt(x.lamports), owner: String(x.programAddress), data: Buffer.from(x.data) } : null;
  }
  balance(a) { return this.account(String(a.publicKey ?? a))?.lamports ?? 0n; }
  set(address, { lamports, owner, data, executable = false }) {
    this.svm.setAccount({ address: String(address), lamports, programAddress: String(owner), data: new Uint8Array(data), executable, space: BigInt(data.length) });
  }
  /** Returns { ok, error, logs }. */
  raw(bytes) {
    const tx = Transaction.from(bytes);
    const r = this.svm.inner.sendLegacyTransaction(new Uint8Array(bytes));
    const failed = r instanceof FailedTransactionMetadata;
    const m = failed ? r.meta() : r;
    const logs = m.logs();
    const code = logs.join('\n').match(/custom program error: 0x([0-9a-f]+)/);
    if (!failed) this.history.push({ signature: bs58.encode(tx.signature), slot: Number(this.svm.getClock().slot), raw: this.#json(tx, m) });
    return { ok: !failed, error: failed ? (code ? P.ERRORS[parseInt(code[1], 16)] ?? code[0] : String(r)) : null, logs, cu: m.computeUnitsConsumed(), signature: bs58.encode(tx.signature) };
  }
  #json(tx, m) {
    const msg = tx.compileMessage();
    const inner = m.innerInstructions().map((list, index) => ({ index, instructions: list.map((i) => {
      const c = i.instruction();
      return { programIdIndex: c.programIdIndex(), accounts: [...c.accounts()], data: bs58.encode(c.data()) };
    }) }));
    return { slot: 1, version: 'legacy', transaction: { signatures: [bs58.encode(tx.signature)], message: { accountKeys: msg.accountKeys.map(String), instructions: msg.instructions } }, meta: { err: null, innerInstructions: inner } };
  }
  send(ixs, signers, payer = signers[0]) {
    this.svm.expireBlockhash();
    const tx = new Transaction({ feePayer: payer.publicKey, recentBlockhash: this.svm.latestBlockhash() }).add(...[ixs].flat());
    tx.sign(...new Map([payer, ...signers].map((s) => [s.publicKey.toBase58(), s])).values());
    return this.raw(tx.serialize());
  }
  /** Installs the program as an upgradeable one whose authority is `authority`. */
  deploy(program, authority) {
    this.svm.addProgramFromFile(program, SO);
    const pd = P.programDataAddress(program);
    const a = this.account(pd);
    const head = Buffer.alloc(45);
    head.writeUInt32LE(3, 0);
    if (authority) { head[12] = 1; authority.toBuffer().copy(head, 13); }
    const data = Buffer.concat([head, a.data.subarray(45)]);
    this.set(pd, { lamports: a.lamports, owner: P.LOADER_V3, data });
  }
}

export const LIMITS = { perTx: 10n * SOL, perDay: 25n * SOL, cap: 100n * SOL };

export function bridge({ threshold = 2, total = 3, limits = LIMITS, init = true, supply = 0n, attestors = Array.from({ length: total }, () => Keypair.generate()) } = {}) {
  const vm = new Vm();
  const program = Keypair.generate().publicKey.toBase58();
  const authority = vm.wallet(), admin = vm.wallet(), payer = vm.wallet(), user = vm.wallet();
  vm.deploy(program, authority.publicKey);
  // Coins set aside at genesis: a plain balance at the reserve address before the program is started.
  if (supply) vm.set(P.vaultAddress(program), { lamports: supply + 890_880n, owner: SystemProgram.programId, data: Buffer.alloc(0) });
  const b = { vm, program, authority, admin, payer, user, attestors, vault: P.vaultAddress(program) };
  b.initIx = (o = {}) => P.initIx(program, { authority: authority.publicKey, admin: admin.publicKey, timelock: DAY, limits, supply, threshold, attestors: attestors.map((a) => a.publicKey), ...o });
  b.config = () => P.decodeConfig(vm.account(P.configAddress(program)).data);
  b.deposit = (lamports, dest = Keypair.generate().publicKey, from = user) => vm.send(P.depositIx(program, { depositor: from.publicKey, lamports, dest }), [from]);
  b.release = ({ id = Buffer.from(Keypair.generate().publicKey.toBuffer()), dest = Keypair.generate().publicKey, lamports = SOL, by = attestors.slice(0, threshold), edit } = {}) => {
    const ix = P.releaseIx(program, { payer: payer.publicKey, id, dest, lamports, attestors: by.map((a) => a.publicKey) });
    edit?.(ix);
    const signers = [payer, ...by].filter((s) => ix.keys.some((k) => k.isSigner && k.pubkey.equals(s.publicKey)));
    return { ...vm.send(ix, signers), id, dest };
  };
  if (init) { const r = vm.send(b.initIx(), [authority]); if (!r.ok) throw new Error(`init: ${r.error}\n${r.logs.join('\n')}`); }
  return b;
}
export { P, Keypair, PublicKey, SystemProgram };
