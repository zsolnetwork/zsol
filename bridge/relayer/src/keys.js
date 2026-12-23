import fs from 'node:fs';
import { Keypair } from '@solana/web3.js';
import bs58 from 'bs58';

/** Accepts a base58 secret key or a JSON byte array. Never puts the value in an error. */
export function parseKey(value, name) {
  try {
    const v = value.trim();
    return Keypair.fromSecretKey(v.startsWith('[') ? Uint8Array.from(JSON.parse(v)) : bs58.decode(v));
  } catch { throw new Error(`${name} is not a valid secret key`); }
}

/** Creates a key file that did not exist before. An existing file is never opened for writing. */
export function createKeyFile(file) {
  const k = Keypair.generate(); // OS randomness
  const fd = fs.openSync(file, 'wx', 0o600);
  try { fs.writeSync(fd, JSON.stringify([...k.secretKey])); fs.fsyncSync(fd); } finally { fs.closeSync(fd); }
  return k.publicKey.toBase58();
}
