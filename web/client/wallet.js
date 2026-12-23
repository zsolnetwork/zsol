import './site.js';
import * as W from './wallet-core.js';
import { isAddress } from './tx.js';
import { amountField, choiceStep, openWalletStep, payFlow, problem } from './flows.js';
import { h, rows, short, show } from './dom.js';

const root = document.querySelector('#wallet');
const program = JSON.parse(document.querySelector('#program')?.textContent || 'null');
const bridge = JSON.parse(document.querySelector('#bridge-info')?.textContent || 'null');

if (W.hasWallet()) dashboard(); else welcome();

function welcome() {
  const card = h('div', { class: 'card narrow' });
  show(root, card);
  openWalletStep(card, { done: dashboard });
}

function dashboard() {
  const head = h('div');
  const action = h('div');
  const side = h('div', { class: 'stack' });
  const past = h('div');
  const tabs = h('div', { class: 'tabs', role: 'tablist' });
  const card = h('div', { class: 'card' }, tabs, action);
  show(root, h('div', { class: 'cols' }, h('div', { class: 'stack' }, head, card, past), side));
  let me = null;
  let view = null;
  let gone = false;
  const choose = () => {
    if (gone) return;
    gone = true;
    const box = h('div', { class: 'card narrow' });
    show(root, box);
    choiceStep(box, { again: dashboard, back: () => { W.closeWallet(); welcome(); } });
  };

  const views = {
    Send: () => payFlow(action, { kind: 'send', after: refresh }),
    Receive: receive,
    Shield: shieldView,
    ...(bridge && { Withdraw: () => payFlow(action, { kind: 'withdraw', bridge, after: refresh }) }),
  };
  const open = (name) => {
    view = name;
    for (const b of tabs.children) b.setAttribute('aria-selected', String(b.textContent === name));
    views[name]();
  };
  tabs.append(...Object.keys(views).map((n) => h('button', { type: 'button', role: 'tab', onclick: () => open(n) }, n)));

  let priv = null;
  const getAddress = async () => (priv ??= (await W.address()).address);

  async function receive() {
    show(action, h('h2', {}, 'Your private address'), h('p', { class: 'fine' }, 'One second.'));
    try {
      const a = await getAddress();
      if (view !== 'Receive') return;
      const copy = h('button', { type: 'button', class: 'button primary' }, 'Copy address');
      copy.setAttribute('data-copy', a);
      show(action, h('h2', {}, 'Your private address'),
        h('p', { class: 'fine' }, 'Share this to get paid privately.'),
        h('textarea', { class: 'input mono', readOnly: true, rows: 5, style: 'margin-top:14px', value: a, 'aria-label': 'Private address', onfocus: (e) => e.target.select() }),
        h('div', { class: 'actions' }, copy));
    } catch (e) { if (e.cannot) choose(); else show(action, problem(e)); }
  }

  async function shieldView(error) {
    const [amount, input] = amountField();
    const err = h('div', {}, error instanceof Error && problem(error));
    show(action, h('form', { novalidate: true, onsubmit: (e) => {
      e.preventDefault();
      const l = W.parseSol(input.value);
      if (!l) return show(err, problem(new Error('Enter an amount.')));
      if (!program?.programId) return show(err, problem(new Error('The network cannot be reached right now.')));
      show(action, h('h2', {}, 'Check the amount'),
        rows([['Amount', `${W.fmt(l)} SOL`], ['From', 'Your public balance'], ['Network fee', `${W.fmt(W.SIGNATURE_FEE)} SOL`]]),
        h('div', { class: 'actions' }, h('button', { type: 'button', class: 'button', onclick: () => shieldView() }, 'Edit'),
          h('button', { type: 'button', class: 'button primary', onclick: () => run(l) }, 'Confirm')));
    } },
    h('h2', {}, 'Make it private'),
    h('p', { class: 'fine' }, 'Moves SOL into your private balance.'),
    amount, err, h('div', { class: 'actions' }, h('button', { class: 'button primary' }, 'Continue'))));
  }
  async function run(l) {
    show(action, h('h2', {}, 'Shielding'), h('p', { class: 'working', role: 'status' }, 'One moment.'));
    try {
      const id = await W.shield({ program: program.programId, pool: program.pool, mints: program.mints }, await W.depositBytes(), l);
      show(action, h('h2', {}, 'Done'), h('p', { class: 'fine' }, 'It will show in your private balance in a moment.'),
        rows([['Amount', `${W.fmt(l)} SOL`], ['Transaction', h('span', { class: 'mono' }, short(id))]]),
        h('div', { class: 'actions' }, h('button', { type: 'button', class: 'button', onclick: () => shieldView() }, 'Shield more')));
      refresh();
    } catch (e) { if (e.cannot) choose(); else shieldView(e); }
  }

  async function refresh() {
    const [bal, pub] = await Promise.allSettled([W.balance(), (async () => { me ??= await W.publicAccount(); return W.publicBalance(me.address); })()]);
    if (gone) return;
    if (bal.reason?.cannot) return choose();
    if (bal.status === 'fulfilled') {
      const b = bal.value;
      show(head, h('p', { class: 'soft' }, 'Private balance'), h('p', { class: 'balance' }, W.fmt(b.spendable || 0), ' ', h('em', {}, 'SOL')),
        BigInt(b.pending || 0) > 0n && h('p', { class: 'soft' }, `${W.fmt(b.pending)} SOL arriving`));
      const list = b.history || [];
      show(past, list.length > 0 && [h('h2', { style: 'font-size:21px;margin:34px 0 12px' }, 'Activity'), h('table', { class: 'table' }, h('tbody', {}, list.slice(0, 50).map((x) => h('tr', {},
        h('td', {}, x.id ? h('a', { href: `/tx/${encodeURIComponent(x.id)}` }, label(x.kind)) : label(x.kind), x.memo && h('div', { class: 'soft' }, x.memo)),
        h('td', { class: 'soft' }, x.height ? `Block ${x.height}` : ''),
        h('td', {}, `${/out|unshield|send/.test(x.kind) ? '−' : '+'}${W.fmt(x.lamports)} SOL`)))))]);
    } else show(head, h('p', { class: 'soft' }, 'Private balance'), h('p', { class: 'fine' }, bal.reason.message));

    const secret = h('div');
    show(side,
      h('div', { class: 'card' }, h('h2', {}, 'Public balance'),
        me && rows([
          pub.status === 'fulfilled' && pub.value > 0n && ['Balance', `${W.fmt(pub.value)} SOL`],
          ['Address', h('span', { class: 'mono' }, short(me.address, 8, 8))],
        ]),
        h('p', { class: 'fine' }, 'Your deposits land here. Shield them to make them private.'),
        me && (() => { const b = h('button', { type: 'button', class: 'button small' }, 'Copy address'); b.setAttribute('data-copy', me.address); return h('div', { class: 'actions' }, b, h('a', { class: 'button small', href: '/bridge' }, 'Deposit SOL')); })()),
      h('div', { class: 'card' }, h('h2', {}, 'Key'),
        h('p', { class: 'fine' }, 'The backup for this wallet. Keep it safe.'),
        W.usesOurs() && h('p', { class: 'fine' }, 'In this tab, your key is sent to us to make your payments.'),
        secret,
        h('div', { class: 'actions' },
          h('button', { type: 'button', class: 'button small', onclick: (e) => { const on = secret.childElementCount === 0; show(secret, on && h('p', { class: 'key mono' }, W.revealKey())); e.target.textContent = on ? 'Hide key' : 'Show key'; } }, 'Show key'),
          h('button', { type: 'button', class: 'button small', onclick: () => {
            show(secret, h('p', { class: 'fine' }, 'Opened it with a key? Make sure you saved it.'), h('div', { class: 'actions' },
              h('button', { type: 'button', class: 'button small', onclick: () => { W.closeWallet(); welcome(); } }, 'Yes, close it'),
              h('button', { type: 'button', class: 'button small', onclick: () => show(secret) }, 'Keep it open')));
          } }, 'Close wallet'))));
  }
  // A withdrawal that a closed tab left half way.
  if (bridge) W.unfinished().then((left) => left[0] && resume(left[0])).catch(() => {});
  function resume({ account, lamports }) {
    const to = h('input', { class: 'input mono', autocomplete: 'off', spellcheck: false, placeholder: 'Your Solana address' });
    const err = h('div');
    const box = h('div', { class: 'card' }, h('form', { novalidate: true, onsubmit: async (e) => {
      e.preventDefault();
      const dest = to.value.trim();
      if (!isAddress(dest)) return show(err, problem(new Error('That Solana address is not valid.')));
      show(box, h('h2', {}, 'Withdrawing'), h('p', { class: 'working', role: 'status' }, 'Waiting for Solana.'));
      try {
        await W.released(await W.sendHome(bridge, account, dest, lamports));
        show(box, h('h2', {}, 'Done'), h('p', { class: 'fine' }, 'Your SOL is on its way to your Solana wallet.'));
      } catch (x) { show(box, problem(x)); }
    } }, h('h2', {}, 'Finish your withdrawal'), h('p', { class: 'fine' }, `${W.fmt(lamports)} SOL is ready to go to Solana.`), h('label', { class: 'field' }, h('span', {}, 'To'), to), err, h('div', { class: 'actions' }, h('button', { class: 'button primary' }, 'Finish'))));
    card.before(box);
  }
  open('Send');
  getAddress().catch(() => {}); // before the slow part, so that Receive opens at once
  refresh().then(() => gone || W.prepare()).catch(() => {});
  const timer = setInterval(() => { if (gone || !W.hasWallet()) return clearInterval(timer); if (!document.hidden) refresh(); }, 15_000);
}

const label = (k) => ({ in: 'Received', receive: 'Received', out: 'Sent', send: 'Sent', shield: 'Shielded', mint: 'Shielded', unshield: 'Withdrawn', change: 'Change' })[k] || 'Payment';
