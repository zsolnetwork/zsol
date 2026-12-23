import './site.js';
import * as W from './wallet-core.js';
import { b58decode, b58encode, concat, isAddress, toBase64 } from './tx.js';
import { amountField, openWalletStep, problem } from './flows.js';
import { cancelled, connected, onWallet, useWallet } from './connect.js';
import { h, rows, short, show } from './dom.js';

const root = document.querySelector('#bridge');
const info = JSON.parse(document.querySelector('#bridge-info').textContent);
const card = h('div', { class: 'card' });
const tabs = h('div', { class: 'tabs', role: 'tablist' });
const body = h('div');
card.append(tabs, body);
show(root, card);

const views = { Deposit: wrap, Withdraw: () => withdraw() };
const open = (name) => {
  for (const b of tabs.children) b.setAttribute('aria-selected', String(b.textContent === name));
  views[name]();
};
tabs.append(...Object.keys(views).map((n) => h('button', { type: 'button', role: 'tab', onclick: () => open(n) }, n)));

const title = (t) => h('h2', {}, t);
const check = (l) => {
  if (!l) return 'Enter an amount.';
  if (l < BigInt(info.minLamports || 0)) return `The smallest amount is ${W.fmt(info.minLamports)} SOL.`;
  if (info.perTx && l > BigInt(info.perTx)) return `Up to ${W.fmt(info.perTx)} SOL at a time.`;
  return null;
};

function form({ heading, text, extra, onSubmit, error }) {
  const [amount, input] = amountField();
  const err = h('div', {}, error && problem(error));
  show(body, h('form', { novalidate: true, onsubmit: (e) => {
    e.preventDefault();
    const l = W.parseSol(input.value);
    const bad = check(l);
    if (bad) return show(err, problem(new Error(bad)));
    const go = () => { try { onSubmit(l); } catch (x) { show(err, problem(x)); } };
    go();
  } }, title(heading), h('p', { class: 'fine' }, text), amount, extra, err, h('div', { class: 'actions' }, h('button', { class: 'button primary' }, 'Continue'))));
}
const needWallet = (then) => (W.hasWallet() ? then() : openWalletStep(body, { back: wrap, done: then }));

function wrap(error) {
  form({
    heading: 'Deposit SOL', error: error instanceof Error ? error : null,
    text: 'Send SOL from your Solana wallet.',
    onSubmit: (l) => needWallet(() => reviewWrap(l)),
  });
}
async function reviewWrap(l) {
  const me = await W.publicAccount();
  const now = connected();
  show(body, title('Check your deposit'),
    rows([['Amount', `${W.fmt(l)} SOL`], now && ['From', h('span', { class: 'mono' }, short(now.account.address))], ['To', h('span', { class: 'mono' }, short(me.address))]]),
    h('div', { class: 'actions' }, h('button', { type: 'button', class: 'button', onclick: () => wrap() }, 'Edit'),
      h('button', { type: 'button', class: 'button primary', onclick: async () => {
        try { await doWrap(await useWallet('solana:signTransaction'), l, me.address); } catch (e) { if (!cancelled(e)) wrap(e); }
      } }, now ? `Confirm in ${now.wallet.name}` : 'Choose a wallet')));
}
const sent = (heading, text, l, id) => show(body, title(heading), h('p', { class: 'fine' }, text),
  rows([['Amount', `${W.fmt(l)} SOL`], ['Transaction', h('a', { class: 'mono', href: `${info.explorer}/tx/${id}`, target: '_blank', rel: 'noopener' }, short(id))]]),
  h('div', { class: 'actions' }, h('a', { class: 'button primary', href: '/wallet' }, 'Open wallet')));
async function doWrap({ wallet, account }, l, dest) {
  const status = h('p', { class: 'working', role: 'status' }, `Waiting for ${wallet.name}.`);
  show(body, title('Depositing'), status);
  try {
    const message = await W.wrapMessage(info.program, account.address, l, dest);
    const transaction = concat(Uint8Array.of(1), new Uint8Array(64), message);
    const sends = wallet.features['solana:signAndSendTransaction'];
    if (sends) {
      // The wallet sends it by its own way, so the deposit does not pass through this site.
      const [{ signature }] = await sends.signAndSendTransaction({ account, transaction, chain: 'solana:mainnet' });
      return sent('Deposit sent', 'It lands in your wallet in about a minute. Then shield it to make it private.', l, b58encode(signature));
    }
    const [{ signedTransaction: raw }] = await wallet.features['solana:signTransaction'].signTransaction({ account, transaction, chain: 'solana:mainnet' });
    const id = b58encode(raw.slice(1, 65));
    status.textContent = 'Sending.';
    await W.rpc('sendTransaction', [toBase64(raw), { encoding: 'base64', preflightCommitment: 'confirmed' }], 'solana');
    status.textContent = 'Waiting for Solana.';
    await W.confirm(id, 'solana', 'finalized');
    sent('Deposit received', 'It lands in your wallet in a moment. Then shield it to make it private.', l, id);
  } catch (e) { wrap(cancelled(e) ? new Error('You cancelled it in your wallet.') : e); }
}

// SOL can sit in the wallet of this site, or here under the address of a connected Solana wallet. Both can go home.
// A Solana wallet may add a fee of its own, and an account that is not emptied has to keep a little to stay open.
const OTHERS_KEEP = 1_000_000n;
async function sources() {
  const list = [];
  const now = connected();
  if (W.hasWallet()) { const me = await W.publicAccount(); list.push({ keep: W.SIGNATURE_FEE, name: 'Your private wallet', address: me.address, send: (to, l) => W.unwrap(info, to, l) }); }
  if (now?.wallet.features['solana:signTransaction']) list.push({ keep: OTHERS_KEEP, name: now.wallet.name, address: now.account.address, own: true, send: (to, l) => W.unwrapWith(info, now, to, l) });
  await Promise.all(list.map(async (x) => { x.lamports = await W.publicBalance(x.address).catch(() => 0n); }));
  return list;
}
async function withdraw(error, picked) {
  show(body, title('Withdraw to Solana'), h('p', { class: 'working', role: 'status' }, 'Checking your balance.'));
  const all = await sources();
  if (tabs.querySelector('[aria-selected=true]')?.textContent !== 'Withdraw') return;
  const full = all.filter((x) => x.lamports > x.keep);
  if (!full.length) {
    return show(body, title('Withdraw to Solana'),
      h('p', { class: 'fine' }, all.length ? 'Nothing to withdraw here yet. To take out private SOL, use Withdraw in your wallet.' : 'Connect the wallet that holds your SOL.'),
      h('div', { class: 'actions' }, h('button', { type: 'button', class: 'button primary', onclick: async () => { try { await useWallet('solana:signTransaction'); withdraw(); } catch { /* nothing was picked */ } } }, 'Connect a wallet'), h('a', { class: 'button', href: '/wallet' }, 'Open my wallet')));
  }
  let from = full.find((x) => x.address === picked) || full.find((x) => x.own) || full[0];
  const most = () => { const l = from.lamports - from.keep; return info.perTx && l > BigInt(info.perTx) ? BigInt(info.perTx) : l; };
  const to = h('input', { class: 'input mono', autocomplete: 'off', spellcheck: false, placeholder: 'Your Solana address', value: from.own ? from.address : connected()?.account.address || '' });
  const [amount, input] = amountField(W.fmt(most()).replace(/,/g, ''));
  const err = h('div', {}, error instanceof Error && problem(error));
  const pick = full.length > 1 && h('label', { class: 'field' }, h('span', {}, 'From'), h('select', { class: 'input', onchange: (e) => { from = full[e.target.value]; input.value = W.fmt(most()).replace(/,/g, ''); if (from.own) to.value = from.address; } },
    full.map((x, i) => h('option', { value: i, selected: x === from }, `${x.name}, ${W.fmt(x.lamports)} SOL`))));
  show(body, h('form', { novalidate: true, onsubmit: (e) => {
    e.preventDefault();
    const l = W.parseSol(input.value);
    const dest = to.value.trim();
    const bad = check(l) || (l > from.lamports - from.keep ? `You can withdraw up to ${W.fmt(most())} SOL.` : !isAddress(dest) || b58encode(b58decode(dest)) !== dest ? 'That Solana address is not valid.' : null);
    if (bad) return show(err, problem(new Error(bad)));
    review(from, l, dest);
  } }, title('Withdraw to Solana'), pick || h('p', { class: 'fine' }, `You have ${W.fmt(from.lamports)} SOL in ${from.name}.`), amount, h('label', { class: 'field' }, h('span', {}, 'To'), to), err,
  h('div', { class: 'actions' }, h('button', { class: 'button primary' }, 'Continue'))));
}
function review(from, l, dest) {
  show(body, title('Check your withdrawal'),
    rows([['Amount', `${W.fmt(l)} SOL`], ['From', from.name], ['To', h('span', { class: 'mono' }, short(dest))], ['Network fee', `${W.fmt(W.SIGNATURE_FEE)} SOL`]]),
    h('div', { class: 'actions' }, h('button', { type: 'button', class: 'button', onclick: () => withdraw(null, from.address) }, 'Edit'),
      h('button', { type: 'button', class: 'button primary', onclick: () => go(from, l, dest) }, from.own ? `Confirm in ${from.name}` : 'Confirm')));
}
async function go(from, l, dest) {
  const line = h('p', { class: 'working', role: 'status' }, from.own ? `Confirm in ${from.name}.` : 'Sending.');
  const note = h('p', { class: 'fine' }, from.own ? `${from.name} cannot preview this one, because it happens on ZSOL. That is normal.`.replace('ZSOL', info.name || 'our chain') : '');
  show(body, title('Withdrawing'), line, note);
  try {
    const id = await from.send(dest, l);
    line.textContent = 'Waiting for Solana. This takes about a minute.'; note.remove();
    const done = await W.released(id);
    show(body, title(done === null ? 'Almost there' : 'Done'), h('p', { class: 'fine' }, done === null ? 'Your SOL is on its way to your Solana wallet.' : 'Your SOL is in your Solana wallet.'),
      rows([['Amount', `${W.fmt(l)} SOL`], done && ['On Solana', h('a', { class: 'mono', href: `${info.explorer}/tx/${done}`, target: '_blank', rel: 'noopener' }, short(done))]]),
      h('div', { class: 'actions' }, h('button', { type: 'button', class: 'button', onclick: () => withdraw() }, 'Withdraw more')));
  } catch (e) { withdraw(cancelled(e) ? new Error('You cancelled it in your wallet.') : e, from.address); }
}
onWallet(() => { if (tabs.querySelector('[aria-selected=true]')?.textContent === 'Withdraw' && !body.querySelector('.working, dl')) withdraw(); });
open('Deposit');
