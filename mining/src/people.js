// Who mines. A wallet signs a text once, and with X switched on an X account comes first. One wallet per X account, a few per connection a day.
// Connections are counted in memory for the running day. Nothing about them is stored.
import { createHash, randomBytes } from 'node:crypto';
import * as ed from '@noble/ed25519';
import * as T from '../../web/client/tx.js';
import { Refusal, dayOf } from './miner.js';

const sha = (s) => createHash('sha256').update(s).digest('hex');
const token = () => randomBytes(32).toString('base64url');
const no = (t) => { throw new Refusal(t); };
export const isWallet = (w) => { try { return typeof w === 'string' && T.b58encode(T.key32(w)) === w; } catch { return false; } };
// Must be able to sign, so a program address cannot sign in.
const canSign = (w) => { try { ed.Point.fromBytes(T.key32(w)); return true; } catch { return false; } };

export class People {
  constructor({ config, store, now = Date.now }) { Object.assign(this, { c: config, store, now }); this.day = ''; this.fresh = new Map(); }
  get x() { return Boolean(this.c.xClientId); }

  // Only a hash of a session's token is stored.
  async #session(data) { const t = token(); await this.store.insert('sessions', { id: sha(t), until: this.now() + this.c.sessionDays * 86_400_000, ...data }); return t; }
  async session(t) { if (!t) return null; const s = await this.store.get('sessions', sha(t)); return s && s.until > this.now() ? s : null; }
  async leave(t) { if (t) await this.store.take('sessions', sha(t)); }

  async nonce(wallet, host) {
    if (!isWallet(wallet) || !canSign(wallet)) no('That Solana address is not valid.');
    const id = randomBytes(16).toString('hex'); const at = this.now();
    const message = `Sign in to mine on ${this.c.name}.\n\nThis proves that the address is yours. It sends nothing and costs nothing.\n\nAddress: ${wallet}\nSite: ${host}\nCode: ${id}\nTime: ${new Date(at).toISOString()}`;
    await this.store.insert('nonces', { id, wallet, message, until: at + 10 * 60_000 });
    return { nonce: id, message };
  }
  // Counted before anything is awaited, so that requests at the same moment cannot pass together.
  #newcomer(from) {
    const day = dayOf(this.now()); if (day !== this.day) { this.day = day; this.fresh.clear(); }
    const n = this.fresh.get(from) || 0;
    if (n >= this.c.walletsPerIpPerDay || (!n && this.fresh.size >= 200_000)) no('Too many new addresses from this connection today. Try again tomorrow.');
    this.fresh.set(from, n + 1);
  }
  async signIn({ wallet, nonce, signature, session, from }) {
    const n = await this.store.take('nonces', String(nonce)); // one use, whatever happens next
    if (!n || n.wallet !== wallet || n.until < this.now()) no('That request has expired. Sign in again.');
    const sig = Buffer.from(String(signature), 'base64'); let ok = false;
    try { ok = sig.length === 64 && await ed.verifyAsync(sig, new TextEncoder().encode(n.message), T.key32(wallet), { zip215: false }); } catch { ok = false; }
    if (!ok) no('The signature does not match this address.');
    const xid = session?.x; let a = await this.store.get('accounts', wallet);
    if (!a) {
      if (this.x && !xid) no('Sign in with X first.');
      this.#newcomer(String(from));
      const taken = await this.store.insert('accounts', { id: wallet, owner: xid ? `x:${xid}` : `w:${wallet}`, at: this.now() });
      if (taken === 'owner') no('This X account already mines to another address.');
      a = await this.store.get('accounts', wallet);
    }
    return this.#session({ wallet, ...(xid ? { x: xid } : {}) });
  }

  // OAuth 2.0 with PKCE. We ask for the account id only and drop the access token at once.
  async xStart(origin) {
    const verifier = token(); const state = token();
    await this.store.insert('nonces', { id: `x:${sha(state)}`, verifier, until: this.now() + 10 * 60_000 });
    const q = new URLSearchParams({ response_type: 'code', client_id: this.c.xClientId, redirect_uri: `${origin}/mine/x/callback`, scope: 'users.read tweet.read', state, code_challenge: createHash('sha256').update(verifier).digest('base64url'), code_challenge_method: 'S256' });
    return { state, url: `${this.c.xAuthorizeUrl}?${q}` };
  }
  async xFinish({ origin, code, state, cookieState }) {
    if (!state || state !== cookieState) no('That request has expired. Sign in again.');
    const n = await this.store.take('nonces', `x:${sha(state)}`);
    if (!n || n.until < this.now()) no('That request has expired. Sign in again.');
    const body = new URLSearchParams({ grant_type: 'authorization_code', code: String(code), redirect_uri: `${origin}/mine/x/callback`, code_verifier: n.verifier, client_id: this.c.xClientId });
    const headers = { 'content-type': 'application/x-www-form-urlencoded' };
    if (this.c.xClientSecret) headers.authorization = `Basic ${Buffer.from(`${this.c.xClientId}:${this.c.xClientSecret}`).toString('base64')}`;
    const t = await fetch(`${this.c.xApiUrl}/2/oauth2/token`, { method: 'POST', headers, body, signal: AbortSignal.timeout(10_000) }).then((r) => (r.ok ? r.json() : null)).catch(() => null);
    const me = t?.access_token && await fetch(`${this.c.xApiUrl}/2/users/me`, { headers: { authorization: `Bearer ${t.access_token}` }, signal: AbortSignal.timeout(10_000) }).then((r) => (r.ok ? r.json() : null)).catch(() => null);
    if (!/^\d{1,24}$/.test(me?.data?.id || '')) no('X did not confirm the sign in. Try again.');
    return this.#session({ x: me.data.id });
  }
}
