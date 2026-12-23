import './site.js';
import { toBase64, utf8 } from './tx.js';
import { cancelled, connected, onWallet, useWallet } from './connect.js';
import { h, rows, short, show } from './dom.js';

const host = document.querySelector('#signin');
const say = document.querySelector('#say');
const { x: needsX } = JSON.parse(document.querySelector('#mine-info').textContent);
let view = '';

async function call(path, body) {
  let r;
  try { r = await fetch(`/api/mining${path}`, body ? { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify(body) } : {}); } catch { throw new Error('You seem to be offline. Check your connection and try again.'); }
  const out = await r.json().catch(() => null);
  if (!r.ok || !out || out.error) throw new Error(out?.error || 'This did not work right now. Try again in a minute.');
  return out;
}
const problem = (e) => e && h('p', { class: 'error', role: 'alert' }, e.message);
const button = (text, onclick, primary) => h('button', { type: 'button', class: primary ? 'button primary' : 'button', onclick }, text);

function choose(error) {
  view = 'choose';
  const now = connected();
  show(host, h('p', {}, 'Sign a message to prove the wallet is yours. It costs nothing.'),
    now && rows([['Mining to', h('span', { class: 'mono' }, short(now.account.address))]]),
    h('div', { class: 'actions' }, button(now ? `Sign in with ${now.wallet.name}` : 'Choose a wallet', signIn, true)), problem(error));
}
async function signIn() {
  try {
    const { wallet: w, account } = await useWallet('solana:signMessage');
    view = 'busy';
    show(host, h('p', { class: 'working', role: 'status' }, `Waiting for ${w.name}.`));
    const { nonce, message } = await call('/nonce', { wallet: account.address });
    const [{ signature }] = await w.features['solana:signMessage'].signMessage({ account, message: utf8(message) });
    await call('/signin', { wallet: account.address, nonce, signature: toBase64(signature) });
    await start();
  } catch (e) { choose(cancelled(e) ? new Error('Signing in was cancelled.') : e); }
}
function signedIn(me, note) {
  view = 'in';
  const text = `mine to ${me.wallet}`;
  show(say, h('div', { class: 'copybox' }, h('span', { class: 'copybox-label' }, 'Message'), h('span', { class: 'mono' }, text), h('button', { type: 'button', class: 'button small', 'data-copy': text }, 'Copy')));
  const has = (v) => v !== undefined && Number(v) > 0;
  const amount = (v) => `${v.replace(/^\d+/, (n) => n.replace(/\B(?=(\d{3})+$)/g, ','))}${me.symbol ? ` ${me.symbol}` : ''}`;
  show(host, rows([['Mining to', h('a', { class: 'mono', href: `/mine?wallet=${me.wallet}#board` }, short(me.wallet))], me.today > 0 && ['Today', `${me.today} of ${me.perDay}`], me.total > 0 && ['Inscriptions', String(me.total)],
    has(me.open) && ['Ready to claim', amount(me.open)], has(me.claimed) && ['Claimed', amount(me.claimed)]]),
    me.sending && h('p', { class: 'fine' }, 'Your claim is on its way to your wallet.'),
    h('div', { class: 'actions' }, me.claimable && !me.sending && button('Claim', claim, true), button('Sign out', async () => { await call('/signout', {}).catch(() => {}); location.reload(); })), note);
}
async function claim(e) {
  e.target.disabled = true;
  try { await call('/claim', {}); await start(); } catch (x) { signedIn(await call('/me'), problem(x)); }
}
async function start() {
  const me = await call('/me');
  if (me.signedIn) return signedIn(me);
  if (needsX && !me.xDone) { view = 'x'; return show(host, h('div', { class: 'actions' }, h('a', { class: 'button primary', href: '/mine/x/start' }, 'Sign in with X')), host.dataset.retry && problem(new Error('Signing in with X did not finish. Try again.'))); }
  choose();
}
onWallet(() => { if (view === 'choose') choose(); });
start().catch((e) => choose(e));
