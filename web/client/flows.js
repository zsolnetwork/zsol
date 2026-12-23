// The steps a person walks through: open a wallet, then form, review, proof, receipt.
import * as W from './wallet-core.js';
import { isAddress, utf8 } from './tx.js';
import { cancelled, connected, useWallet } from './connect.js';
import { clock, h, rows, secs, short, show, size } from './dom.js';

const problem = (e) => h('p', { class: 'error', role: 'alert' }, e.message || String(e));
const focusIn = (host) => host.querySelector('input:not([type=checkbox]), textarea, .primary')?.focus({ preventScroll: true });

// For a browser that cannot make payments by itself. The key is sent only after this button.
export function choiceStep(host, { again, back }) {
  show(host,
    h('h2', {}, 'This browser can’t do this alone'),
    h('p', { class: 'fine' }, 'Try again, or use a computer. Your key stays with you there.'),
    h('p', { class: 'fine' }, 'Or let us do it. We would get your wallet key, so we could see your payments and move your SOL.'),
    h('div', { class: 'actions' },
      h('button', { type: 'button', class: 'button primary', onclick: () => { W.tryHere(); again(); } }, 'Try again'),
      h('button', { type: 'button', class: 'button', onclick: () => { W.useOurs(); again(); } }, 'Send my key')),
    h('p', { class: 'fine' }, h('button', { type: 'button', class: 'link', onclick: back }, 'Back')));
}

export function openWalletStep(host, { done, back }) {
  const start = (error) => show(host,
    h('h2', {}, 'Open your wallet'),
    h('p', { class: 'fine' }, 'Sign once with your Solana wallet. Come back anytime with the same one.'),
    error instanceof Error && problem(error),
    h('div', { class: 'actions' },
      h('button', { type: 'button', class: 'button primary', onclick: linked }, connected() ? `Continue with ${connected().wallet.name}` : 'Use my Solana wallet')),
    h('p', { class: 'fine' }, h('button', { type: 'button', class: 'link', onclick: create }, 'Create one with a key'), '  ', h('button', { type: 'button', class: 'link', onclick: restore }, 'I have a key')),
    back && h('p', { class: 'fine' }, h('button', { type: 'button', class: 'link', onclick: back }, 'Back')));
  // The first time, the wallet signs twice: one that signs differently each time could never open this wallet again.
  const linked = async () => {
    try {
      const { wallet, account } = await useWallet('solana:signMessage');
      const text = W.linkText(location.host.replace(/^www\./, ''), account.address);
      const ask = async (line) => {
        show(host, h('h2', {}, 'Open your wallet'), h('p', { class: 'working', role: 'status' }, line));
        const [out] = await wallet.features['solana:signMessage'].signMessage({ account, message: utf8(text) });
        return W.keyFrom(text, account.address, out);
      };
      const slot = `opened.${account.address}`;
      const before = (() => { try { return localStorage.getItem(slot); } catch { return null; } })();
      const key = await ask(`Sign in ${wallet.name}.`);
      if (!before && (await ask(`Sign once more in ${wallet.name} to finish.`)) !== key) throw new Error('This wallet cannot be used here. Create a wallet with a key instead.');
      try { localStorage.setItem(slot, '1'); } catch { /* it asks twice again next time */ }
      W.openWallet(key);
      done();
    } catch (e) { start(cancelled(e) ? null : e); }
  };
  const create = () => {
    const key = W.newKey();
    const go = h('button', { type: 'button', class: 'button primary', disabled: true, onclick: () => { W.openWallet(key); done(); } }, 'Open wallet');
    const link = h('a', { class: 'button', download: 'wallet-key.txt', href: URL.createObjectURL(new Blob([`${key}\n`], { type: 'text/plain' })) }, 'Download');
    const copy = h('button', { type: 'button', class: 'button', 'data-copy': key }, 'Copy');
    copy.setAttribute('data-copy', key);
    show(host,
      h('h2', {}, 'Save your key'),
      h('p', { class: 'fine' }, 'Anyone with this key can spend your SOL. Keep it safe.'),
      h('p', { class: 'key mono' }, key),
      h('div', { class: 'actions' }, copy, link),
      h('label', { class: 'check' }, h('input', { type: 'checkbox', onchange: (e) => { go.disabled = !e.target.checked; } }), h('span', {}, 'I have saved the key')),
      h('div', { class: 'actions' }, go),
      h('p', { class: 'fine' }, h('button', { type: 'button', class: 'link', onclick: () => start() }, 'Back')));
  };
  const restore = () => {
    const input = h('input', { class: 'input mono', type: 'password', autocomplete: 'off', spellcheck: false, 'aria-label': 'Wallet key', placeholder: '64 characters' });
    const err = h('div');
    show(host, h('form', { onsubmit: (e) => {
      e.preventDefault();
      if (!W.validKey(input.value)) return show(err, problem(new Error('That key is not right. It should be 64 characters.')));
      W.openWallet(input.value);
      done();
    } },
    h('h2', {}, 'Open with your key'),
    h('label', { class: 'field' }, h('span', {}, 'Wallet key'), input), err,
    h('div', { class: 'actions' }, h('button', { class: 'button primary' }, 'Open wallet')),
    h('p', { class: 'fine' }, h('button', { type: 'button', class: 'link', onclick: () => start() }, 'Back'))));
    focusIn(host);
  };
  start();
}

const amountField = (value = '') => {
  const input = h('input', { class: 'input', name: 'amount', inputMode: 'decimal', autocomplete: 'off', placeholder: '0.00', value });
  return [h('label', { class: 'field' }, h('span', {}, 'Amount'), h('span', { class: 'amount', style: 'display:block;margin:0' }, input, h('b', {}, 'SOL'))), input];
};

// kind: 'send' keeps everything private, 'withdraw' goes to a Solana address through the bridge.
export function payFlow(host, { kind, bridge, onProof = {}, after }) {
  const isSend = kind === 'send';
  const verb = isSend ? 'Send privately' : 'Withdraw to Solana';
  const draft = { to: '', amount: '', memo: '' };

  const form = (error) => {
    const [amount, input] = amountField(draft.amount);
    const to = h('textarea', { class: 'input', name: 'to', rows: isSend ? 2 : 1, spellcheck: false, autocomplete: 'off', placeholder: isSend ? 'Paste a private address' : 'Your Solana address', value: draft.to });
    const memo = isSend && h('input', { class: 'input', name: 'memo', autocomplete: 'off', maxLength: 200, placeholder: 'Only they can read it', value: draft.memo });
    const err = h('div', {}, error && problem(error));
    show(host, h('form', { novalidate: true, onsubmit: (e) => {
      e.preventDefault();
      Object.assign(draft, { to: to.value.replace(/\s+/g, ''), amount: input.value, memo: memo ? memo.value.trim() : '' });
      const lamports = W.parseSol(draft.amount);
      if (!lamports) return show(err, problem(new Error('Enter an amount.')));
      if (!isSend && lamports < BigInt(bridge.minLamports || 0)) return show(err, problem(new Error(`The smallest amount is ${W.fmt(bridge.minLamports)} SOL.`)));
      if (!isSend && bridge.perTx && lamports > BigInt(bridge.perTx)) return show(err, problem(new Error(`You can withdraw up to ${W.fmt(bridge.perTx)} SOL at a time.`)));
      if (isSend ? draft.to.length < 100 : !isAddress(draft.to)) return show(err, problem(new Error(isSend ? 'Paste the full private address.' : 'That Solana address is not valid.')));
      if (!W.hasWallet()) return openWalletStep(host, { back: () => form(), done: () => { after?.(); review(lamports); } });
      review(lamports);
    } },
    h('h2', {}, verb), amount,
    h('label', { class: 'field' }, h('span', {}, 'To'), to),
    memo && h('label', { class: 'field' }, h('span', {}, 'Note (optional)'), memo),
    err,
    h('div', { class: 'actions' }, h('button', { class: 'button primary' }, isSend ? 'Send privately' : 'Continue'))));
  };

  const review = async (lamports) => {
    W.prepare().catch(() => {}); // a problem shows when the payment is confirmed
    const stats = await W.call('/v1/stats').catch(() => null);
    const flat = BigInt((isSend ? stats?.fee : stats?.unshieldFee) || 0);
    const fee = flat > 0n ? flat + (isSend ? 0n : W.SIGNATURE_FEE) : null;
    show(host,
      h('h2', {}, isSend ? 'Check your payment' : 'Check your withdrawal'),
      rows([
        ['Amount', `${W.fmt(lamports)} SOL`],
        ['To', h('span', { class: 'mono' }, short(draft.to, 14, 10))],
        draft.memo && ['Note', draft.memo],
        fee && ['Network fee', `${W.fmt(fee)} SOL`],
      ]),
      h('div', { class: 'actions' },
        h('button', { type: 'button', class: 'button', onclick: () => form() }, 'Edit'),
        h('button', { type: 'button', class: 'button primary', onclick: () => go(lamports) }, isSend ? 'Confirm and send' : 'Confirm')));
    host.querySelector('.primary').focus({ preventScroll: true });
  };

  const go = async (lamports) => {
    const line = h('p', { class: 'working', role: 'status' });
    show(host, h('h2', {}, isSend ? 'Sending' : 'Withdrawing'), line,
      h('p', { class: 'fine' }, 'Keep this page open.'));
    const first = isSend ? 'Making it private' : 'Starting';
    let stop = clock(line, W.isReady() ? first : 'Getting ready');
    const step = (text) => { stop(); stop = clock(line, text); };
    onProof.start?.();
    try {
      if (!W.isReady()) { await W.prepare(); step(first); }
      const out = isSend ? await W.send(draft.to, lamports, draft.memo) : await W.withdraw(bridge, draft.to, lamports, step);
      if (!isSend) { step('Waiting for Solana'); out.sent = await W.released(out.signature); }
      receipt(lamports, out);
      after?.();
    } catch (e) {
      if (e.cannot) choiceStep(host, { again: () => review(lamports), back: () => form() }); else form(e);
    } finally {
      stop();
      onProof.end?.();
    }
  };

  const receipt = (lamports, out) => {
    show(host,
      h('h2', {}, isSend ? 'Sent' : out.sent !== null ? 'Done' : 'Almost there'),
      !isSend && h('p', { class: 'fine' }, out.sent !== null ? 'Your SOL is in your Solana wallet.' : 'Your SOL is on its way to your Solana wallet.'),
      rows([
        ['Amount', `${W.fmt(lamports)} SOL`],
        out.proofMs > 0 && ['Proof made in', secs(out.proofMs)],
        out.proofBytes > 0 && ['Proof size', size(out.proofBytes)],
        !isSend && out.sent && ['On Solana', h('a', { class: 'mono', href: `${bridge.explorer}/tx/${out.sent}`, target: '_blank', rel: 'noopener' }, short(out.sent))],
        out.id && ['Payment', h('a', { class: 'mono', href: `/tx/${encodeURIComponent(out.id)}` }, short(out.id))],
      ]),
      h('div', { class: 'actions' },
        h('button', { type: 'button', class: 'button', onclick: () => { Object.assign(draft, { to: '', amount: '', memo: '' }); form(); } }, isSend ? 'Send another' : 'Withdraw more'),
        location.pathname !== '/wallet' && h('a', { class: 'button', href: '/wallet' }, 'Open wallet')));
  };
  form();
}

export { amountField, problem, focusIn };
