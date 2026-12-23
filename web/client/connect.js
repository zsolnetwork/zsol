// The Solana wallet of the visitor. Nothing connects by itself: the visitor picks a wallet from a list,
// and the button then opens a small menu for it. A choice lasts for this tab.
import { h, short, show } from './dom.js';

const SLOT = 'zsol.picked';
const GET = [['Phantom', 'https://phantom.com/download'], ['Solflare', 'https://solflare.com/download'], ['Backpack', 'https://backpack.app/download']];
const found = [];
const listeners = new Set();
let current = null;
let redraw = null;

const store = {
  get: () => { try { return sessionStorage.getItem(SLOT); } catch { return null; } },
  set: (v) => { try { if (v) sessionStorage.setItem(SLOT, v); else sessionStorage.removeItem(SLOT); } catch { /* the choice lasts for this page only */ } },
};
const solana = (w) => w.features['standard:connect'] && (w.features['solana:signTransaction'] || w.features['solana:signMessage']) && (w.chains || []).some((c) => c.startsWith('solana:'));
const register = (...list) => {
  for (const w of list) if (solana(w) && !found.some((f) => f.name === w.name)) found.push(w);
  redraw?.();
  restore();
  return () => {};
};

const change = (next) => { current = next; draw(); listeners.forEach((f) => f(current)); };
export const connected = () => current;
export const onWallet = (f) => { listeners.add(f); return () => listeners.delete(f); };
export const cancelled = (e) => e?.code === 4001 || /reject|denied|declin|cancel/i.test(e?.message || '');

async function use(wallet, silent) {
  const { accounts } = await wallet.features['standard:connect'].connect(silent ? { silent: true } : undefined);
  const account = accounts[0] || wallet.accounts?.[0];
  if (!account) throw new Error('The wallet did not connect.');
  wallet.features['standard:events']?.on('change', ({ accounts: list }) => {
    if (current?.wallet !== wallet || !list) return;
    if (list[0]) change({ wallet, account: list[0] }); else forget();
  });
  store.set(wallet.name);
  change({ wallet, account });
  return current;
}
// After a page change in the same tab, take up the wallet that was picked before, without asking again.
let tried = false;
function restore() {
  const name = store.get();
  const w = name && !current && !tried && found.find((f) => f.name === name);
  if (!w) return;
  tried = true;
  use(w, true).catch(() => store.set(null));
}
function forget() { store.set(null); change(null); }
export async function disconnect() {
  const w = current?.wallet;
  forget();
  try { await w?.features['standard:disconnect']?.disconnect(); } catch { /* it is forgotten here either way */ }
}

// The list of wallets. Resolves with the one that was picked and connected.
export function pickWallet({ needs } = {}) {
  return new Promise((resolve, reject) => {
    const list = h('div', { class: 'picks' });
    const note = h('div');
    const close = h('button', { type: 'button', class: 'button small', onclick: () => box.close() }, 'Close');
    const box = h('dialog', { class: 'picker', 'aria-label': 'Choose a wallet' }, h('div', { class: 'picker-head' }, h('h2', {}, 'Choose a wallet'), close), list, note);
    let done = false;
    redraw = () => {
      const usable = found.filter((w) => !needs || w.features[needs]);
      show(list, usable.length
        ? usable.map((w) => h('button', { type: 'button', class: 'pick', onclick: () => choose(w) }, w.icon && h('img', { src: w.icon, alt: '', width: 32, height: 32 }), h('span', {}, w.name), current?.wallet === w && h('span', { class: 'soft' }, short(current.account.address, 4, 4))))
        : [h('p', { class: 'soft' }, 'No Solana wallet found. Get one here.'), ...GET.map(([n, u]) => h('a', { class: 'pick', href: u, target: '_blank', rel: 'noopener' }, h('span', {}, n)))]);
    };
    const choose = async (w) => {
      show(note, h('p', { class: 'working', role: 'status' }, `Waiting for ${w.name}.`));
      try { const c = await use(w); done = true; box.close(); resolve(c); } catch (e) { show(note, h('p', { class: 'error', role: 'alert' }, cancelled(e) ? `${w.name} did not connect. Pick a wallet to try again.` : e.message)); }
    };
    box.addEventListener('close', () => { redraw = null; box.remove(); if (!done) reject(Object.assign(new Error('No wallet was chosen.'), { code: 4001 })); });
    box.addEventListener('click', (e) => { if (e.target === box) box.close(); });
    redraw();
    document.body.append(box);
    box.showModal();
  });
}
// The wallet in use when it can do what is asked, or the list.
export const useWallet = async (needs) => (current && (!needs || current.wallet.features[needs]) ? current : pickWallet({ needs }));

// The button at the top and its menu.
const host = document.querySelector('#connect');
let menu = null;
const shut = () => { menu?.remove(); menu = null; host?.querySelector('button')?.setAttribute('aria-expanded', 'false'); };
function draw() {
  if (!host) return;
  shut();
  if (!current) return show(host, h('button', { type: 'button', class: 'button small', onclick: () => pickWallet().catch(() => {}) }, 'Connect wallet'));
  const { wallet, account } = current;
  const main = h('button', { type: 'button', class: 'button small wallet-button', 'aria-haspopup': 'menu', 'aria-expanded': 'false', onclick: (e) => { e.stopPropagation(); if (menu) shut(); else open(); } },
    wallet.icon && h('img', { src: wallet.icon, alt: '', width: 18, height: 18 }), short(account.address, 4, 4));
  const open = () => {
    const copy = h('button', { type: 'button', role: 'menuitem', onclick: async () => { try { await navigator.clipboard.writeText(account.address); copy.textContent = 'Copied'; } catch { copy.textContent = account.address; } } }, 'Copy address');
    menu = h('div', { class: 'wallet-menu', role: 'menu', onclick: (e) => e.stopPropagation() },
      h('p', { class: 'soft' }, `Connected with ${wallet.name}`),
      copy,
      h('a', { role: 'menuitem', href: `https://solscan.io/account/${account.address}`, target: '_blank', rel: 'noopener' }, 'View on Solscan'),
      host.dataset.mine && h('a', { role: 'menuitem', href: `/mine?wallet=${account.address}#board` }, 'My mining'),
      h('button', { type: 'button', role: 'menuitem', onclick: () => { shut(); pickWallet().catch(() => {}); } }, 'Change wallet'),
      h('button', { type: 'button', role: 'menuitem', onclick: () => { shut(); disconnect(); } }, 'Disconnect'));
    host.append(menu);
    main.setAttribute('aria-expanded', 'true');
    menu.querySelector('button').focus();
  };
  show(host, main);
}
document.addEventListener('click', shut);
addEventListener('keydown', (e) => { if (e.key === 'Escape' && menu) { shut(); host.querySelector('button')?.focus(); } });
draw();
addEventListener('wallet-standard:register-wallet', (e) => e.detail({ register }));
dispatchEvent(new CustomEvent('wallet-standard:app-ready', { detail: { register } }));
