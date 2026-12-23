// The mining page. Every number on it is read at request time, and a part without a value is left out.
import { config } from './config.js';
import { copyBox, lower, page, view } from './layout.js';
import { count, html, raw, short } from './html.js';

const link = (a, text) => html`<a class="mono" href="${config.solanaExplorer}/account/${a}" rel="noopener" target="_blank">${text || short(a, 8, 8)}</a>`;
const amount = (s) => String(s).replace(/^\d+/, (w) => w.replace(/\B(?=(\d{3})+$)/g, ','));

function board(list, wallet) {
  return html`<table class="table stackable board">
    <thead><tr><th>Number</th><th>Attack</th><th>Result</th><th>Block</th><th>Miner</th></tr></thead>
    <tbody>${list.map((t) => html`<tr>
      <td>${count(t.n)}</td>
      <td class="wide">${t.changes.map((c) => html`<div>${c}</div>`)}</td>
      <td class="wide">${t.meaning}<details><summary>Rule <span class="mono">${t.rule}</span></summary><pre><code>${JSON.stringify(t.inscription)}</code></pre>${t.memo ? html`<p class="fine">Written on chain in <span class="mono">${t.memo}</span></p>` : ''}</details></td>
      <td>${t.source === 'chain' ? html`<a href="/block/${t.height}">Block ${count(t.height)}</a>` : `Reference ${t.height}`}</td>
      <td>${wallet ? html`<span class="mono">${short(t.wallet, 5, 5)}</span>` : html`<a class="mono" href="/mine?wallet=${t.wallet}#board">${short(t.wallet, 5, 5)}</a>`}</td>
    </tr>`)}</tbody></table>`;
}

const day = (s) => new Date(s * 1000).toLocaleDateString('en-GB', { day: 'numeric', month: 'short', year: 'numeric', timeZone: 'UTC' });
const whole = (n, unit) => (n / unit).toLocaleString('en-US');

// The halving schedule, as the locks hold it on chain.
function schedule(r) {
  return html`<table class="table stackable schedule"><thead><tr><th>Period</th><th>Dates</th><th>Rewards</th><th>Per day</th><th>Locked in</th></tr></thead>
    <tbody>${r.schedule.map((p, i) => html`<tr><td>Period ${i + 1}</td><td>${day(p.start)} to ${day(p.end)}</td><td data-label="Rewards">${whole(p.amount, r.unit)}</td><td data-label="Per day">${whole(p.daily, r.unit)}</td><td data-label="Locked in">${link(p.lock)}</td></tr>`)}</tbody></table>`;
}
export const minePage = (mining) => async (req, res) => {
  const { miner, store, blocks, people, rewards, c, isWallet } = mining;
  const asked = String(req.query.wallet || '').trim(); const wallet = isWallet(asked) ? asked : undefined; const bad = asked && !wallet;
  const before = /^\d{1,9}$/.test(req.query.before || '') ? Number(req.query.before) : undefined;
  const [total, epoch, open, r, list, own] = await Promise.all([store.count('tests'), miner.epoch(), miner.open(), rewards.status(), bad ? [] : miner.board({ wallet, before }), wallet ? store.count('tests', { wallet }) : 0]);
  const site = config.siteUrl || `${req.protocol}://${req.get('host')}`;
  const goal = Number.isFinite(epoch.until) ? epoch.until : 0;
  const low = list.at(-1)?.n; const money = (v) => html`${amount(v)}${r.symbol ? ` ${r.symbol}` : ''}`;
  const ready = open && blocks.heights.length > 0;
  const body = html`${view({ title: 'Mine with your AI', shape: 'attack', intro: 'Your AI tries to break a real block. Every new attack that goes deep enough is yours.',
      extra: html`<div class="actions"><a class="button primary" href="#start">Start mining</a>${total ? html`<a class="button" href="#board">See the inscriptions</a>` : ''}</div>` })}
    ${lower(html`
    ${ready ? '' : html`<p class="empty block-gap">${open ? 'No block to attack right now. Refresh in a minute.' : 'Mining is paused for a moment. Everything mined so far is safe.'}</p>`}
    <ol class="steps" id="start">
      <li><div><h2>Sign in</h2><p>${people.x ? 'With X and your Solana wallet.' : 'With your Solana wallet.'}</p></div>
        <div id="signin" data-retry="${req.query.x === 'again' ? '1' : ''}"><noscript><p>Turn on JavaScript to sign in with a wallet.</p></noscript></div></li>
      <li><div><h2>Connect your AI</h2><p>Works with any AI app that takes a custom connector.</p></div>
        <div>${copyBox('Connector', `${site}/mcp`)}<p>Open your AI’s connector settings, add a custom connector and paste this link.</p></div></li>
      <li><div><h2>Tell it to mine</h2><p>Up to ${count(c.testsPerDay)} a day.</p></div>
        <div><div id="say">${copyBox('Message', 'mine to YOUR SOLANA ADDRESS')}</div><p>It runs on your own AI plan.${r ? '' : ' Rewards begin when the coin launches.'}</p></div></li>
    </ol>
    <section class="panel epoch rise"><div><h2>Epoch ${epoch.index} of ${c.epochs.length}</h2><p class="soft">The deeper an attack gets, the harder it is to find. Difficulty goes up each epoch.</p></div>
      <div><dl class="rows"><div><dt>To count now</dt><dd>${epoch.text}</dd></div>
        ${total ? html`<div><dt>Inscriptions</dt><dd>${count(total)}</dd></div>` : ''}
        ${goal ? html`<div><dt>Next epoch at</dt><dd>${count(goal)}</dd></div>` : ''}</dl>
        ${goal && total > epoch.from ? html`<div class="meter" role="img" aria-label="${count(total - epoch.from)} of ${count(goal - epoch.from)} in this epoch"><i style="width:${Math.max(0.4, ((total - epoch.from) / (goal - epoch.from)) * 100).toFixed(2)}%"></i></div>` : ''}</div></section>
    ${r ? html`<section class="panel epoch rise"><div><h2>Rewards</h2><p class="soft">Each day’s reward is split between everything mined that day. It halves twice.</p></div>
      <dl class="rows">${r.next ? html`<div><dt>Next halving</dt><dd>${day(r.next)}</dd></div>` : ''}
        ${r.released > 0n ? html`<div><dt>Released so far</dt><dd>${money(mining.units(r.released, r.unit))}</dd></div>` : ''}
        ${r.shared > 0n ? html`<div><dt>Allocated to miners</dt><dd>${money(mining.units(r.shared, r.unit))}</dd></div>` : ''}
        ${r.paid > 0n ? html`<div><dt>Claimed</dt><dd>${money(mining.units(r.paid, r.unit))}</dd></div>` : ''}
        <div><dt>Paid from</dt><dd>${link(r.wallet)}</dd></div></dl></section>
    <section class="block-gap">${schedule(r)}</section>` : ''}
    <section class="block-gap" id="board"><div class="board-head"><h2>${wallet ? 'Mined to this address' : 'Inscriptions'}</h2>
      ${total ? html`<form class="find" action="/mine#board" method="get" role="search"><input class="input" name="wallet" value="${asked}" aria-label="Solana address" placeholder="Solana address" autocomplete="off" spellcheck="false" required><button class="button">Find</button></form>` : ''}</div>
      ${wallet ? html`<p class="soft"><span class="mono">${wallet}</span>${own ? html` has ${count(own)} ${own === 1 ? 'inscription' : 'inscriptions'}.` : ''} <a href="/mine#board">Show all</a></p>` : ''}
      ${list.length ? html`${board(list, wallet)}<div class="pages"><span></span><span>${list.length === 25 && low > 1 ? html`<a class="button small" href="/mine?${wallet ? `wallet=${wallet}&` : ''}before=${low}#board">Older</a>` : ''}</span></div>`
        : html`<p class="empty">${bad ? 'That Solana address is not valid.' : wallet ? 'Nothing has been mined to this address.' : 'Nothing mined yet. Be number 1.'}</p>`}
      ${list.some((x) => x.source === 'reference') || (ready && blocks.source === 'reference') ? html`<p class="fine" style="max-width:72ch">Reference blocks are practice blocks with real proofs, made outside this chain.</p>` : ''}
    </section>`)}
    <script type="application/json" id="mine-info">${raw(JSON.stringify({ x: people.x }))}</script>`;
  res.type('html').send(page({ title: 'Mine with your AI', path: '/mine', description: `Mine on ${config.name} with your own AI.`, scripts: ['inner', 'mine'], body }));
};
