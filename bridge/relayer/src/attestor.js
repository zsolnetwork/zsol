// An attestor signs a credit or a release only for a transaction it has read itself, from its own
// RPC nodes, at finalized commitment, and only while the books of both chains cover it. It is told
// where to look, never what to sign.
import { createPublicKey, verify as edVerify } from 'node:crypto';
import bs58 from 'bs58';
import nacl from 'tweetnacl';
import { creditId, parseDeposits, parseReturns, releaseTx, withdrawalId } from './program.js';
import { assertCovered, readBooks } from './books.js';

const SPKI = Buffer.from('302a300506032b6570032100', 'hex');
export function verifySignature(address, message, signature) {
  try {
    const key = createPublicKey({ key: Buffer.concat([SPKI, bs58.decode(address)]), format: 'der', type: 'spki' });
    return edVerify(null, message, key, signature);
  } catch { return false; }
}
const isAddress = (s) => { try { return typeof s === 'string' && s.length <= 44 && bs58.decode(s).length === 32; } catch { return false; } };

/** With one id on both chains, a credit signed over a mainnet blockhash would empty the vault. */
export function assertDistinct(program, reserveProgram) {
  if (String(program) === String(reserveProgram)) throw new Error('the mainnet program and the reserve program need different ids');
}

export class Attestor {
  constructor({ keypair, mainnet, chain, program, reserveProgram, codename }) {
    assertDistinct(program, reserveProgram);
    Object.assign(this, { keypair, mainnet, chain, program, reserveProgram, codename });
    this.address = keypair.publicKey.toBase58();
  }
  async pubkey() { return this.address; }

  /** req: { kind, signature, index, payer, attestors, blockhash } -> { attestor, signature } */
  async attest(req) {
    const { kind, signature, index, payer, attestors, blockhash } = req ?? {};
    if (!['credit', 'release'].includes(kind) || typeof signature !== 'string' || typeof index !== 'string' || !/^\d+(\.\d+)?$/.test(index)
      || !isAddress(payer) || !isAddress(blockhash)
      || !Array.isArray(attestors) || attestors.length > 8 || !attestors.every(isAddress)) throw new Error('malformed request');
    if (!attestors.includes(this.address)) throw new Error('this attestor is not in the requested set');
    if (payer === this.address) throw new Error('an attestor never pays for a transaction');

    this.genesis ??= await this.chain.genesisHash();
    this.mainnetGenesis ??= await this.mainnet.genesisHash();
    if (this.genesis === this.mainnetGenesis) throw new Error('refused: both nodes follow the same chain');
    const credit = kind === 'credit';
    const tx = await (credit ? this.mainnet : this.chain).tx(signature);
    if (!tx) throw new Error('transaction is not finalized');
    const found = (credit ? parseDeposits(tx, this.program) : parseReturns(tx, this.reserveProgram, this.codename)).find((r) => r.index === index);
    if (!found?.dest) throw new Error(`no valid ${credit ? 'deposit' : 'return'} at that instruction`);
    assertCovered(await readBooks({ rpc: this.mainnet, program: this.program }, { rpc: this.chain, program: this.reserveProgram }), kind, found.lamports);

    const w = { id: credit ? creditId(this.mainnetGenesis, this.program, signature, index) : withdrawalId(this.genesis, signature, index), dest: found.dest, lamports: found.lamports };
    const message = releaseTx(credit ? this.reserveProgram : this.program, w, { payer, attestors, blockhash }).serializeMessage();
    return { attestor: this.address, signature: bs58.encode(nacl.sign.detached(message, this.keypair.secretKey)) };
  }
}

/** Same two methods, over HTTP, for an attestor run by somebody else. */
export class RemoteAttestor {
  constructor(url) { this.url = url.replace(/\/$/, ''); }
  async #req(path, body) {
    const r = await fetch(this.url + path, {
      ...(body && { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify(body) }),
      signal: AbortSignal.timeout(15_000),
    });
    const j = await r.json();
    if (!r.ok) throw new Error(j.error ?? `http ${r.status}`);
    return j;
  }
  async pubkey() { return (await this.#req('/pubkey')).attestor; }
  attest(req) { return this.#req('/attest', req); }
}
