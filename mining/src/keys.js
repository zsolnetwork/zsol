// Keys. Read from the environment or made once and stored by insert only. Never printed.
import { randomBytes } from 'node:crypto';
import * as T from '../../web/client/tx.js';

export async function ed25519Key(text, name) {
  let b; try { b = text.startsWith('[') ? Uint8Array.from(JSON.parse(text)) : T.b58decode(text); } catch { throw new Error(`${name} cannot be read`); }
  if (b.length !== 64 && b.length !== 32) throw new Error(`${name} must hold 64 or 32 bytes`);
  const secret = b.slice(0, 32); const address = await T.publicKey(secret);
  if (b.length === 64 && T.b58encode(b.slice(32)) !== address) throw new Error(`${name} is damaged`);
  return { secret, address };
}
// 32 bytes from the operating system under a name. The first stored value stays for good.
export async function stored(store, name) {
  const have = await store.get('keys', name); if (have) return Buffer.from(have.secret, 'hex');
  await store.insert('keys', { id: name, secret: randomBytes(32).toString('hex'), at: Date.now() });
  return Buffer.from((await store.get('keys', name)).secret, 'hex');
}
