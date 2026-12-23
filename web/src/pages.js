import express from 'express';
import { config } from './config.js';
import { lower, page, tokenBox, view } from './layout.js';
import { count, html, ms, positive, raw, short, size, sol, when } from './html.js';
import { bridge, node, pool, program, repoHas } from './upstream.js';
import { SOURCES } from './research.js';
import { docsPage, nodePage } from './guides.js';
import { tokenomicsPage } from './tokenomics.js';

const N = config.name;
const send = (res, opts, status = 200) => res.status(status).type('html').send(page(opts));
// Data for the page's own script. "<" is escaped so it can never close the tag.
const data = (id, v) => html`<script type="application/json" id="${id}">${raw(JSON.stringify(v ?? null).replace(/</g, '\\u003c'))}</script>`;
const listOf = (b) => (Array.isArray(b) ? b : b?.blocks || []);

const paymentsText = (n) => (n === 1 ? '1 payment' : `${count(n)} payments`);

function blockTable(blocks) {
  return html`<table class="table stackable">
    <thead><tr><th>Block</th><th>Time</th><th>Private payments</th><th>Proof</th><th>Checked in</th></tr></thead>
    <tbody>${blocks.map((b) => html`<tr>
      <td data-label="Block"><a href="/block/${b.height}">${count(b.height)}</a></td>
      <td>${when(b.time) || html`<span class="mono">${short(b.hash || b.head || '')}</span>`}</td>
      <td>${b.payments > 0 ? paymentsText(b.payments) : b.shields > 0 ? 'Deposits only' : ''}</td>
      <td data-label="Proof">${b.proofBytes > 0 ? size(b.proofBytes) : ''}</td>
      <td data-label="Checked in">${b.verifyMs > 0 ? ms(b.verifyMs) : ''}</td>
    </tr>`)}</tbody></table>`;
}

// Each bar is a block: its height is the time the check took, and it is dark when payments are sealed inside.
function ribbon(blocks) {
  const timed = blocks.filter((b) => b.verifyMs > 0);
  if (timed.length < 3) return '';
  const most = Math.max(...timed.map((b) => b.verifyMs));
  return html`<div class="ribbon-wrap"><h2>Time to check each block</h2><div class="ribbon">${[...timed].reverse().map((b, i) => html`<a href="/block/${b.height}" class="${b.payments > 0 ? 'sealed' : ''}" style="--v:${Math.max(0.06, b.verifyMs / most).toFixed(3)};--i:${i}" aria-label="Block ${count(b.height)}, checked in ${ms(b.verifyMs)}"><i></i><span>${ms(b.verifyMs)}</span></a>`)}</div></div>`;
}

const facts = (pairs) => {
  const rows = pairs.filter(([, v]) => v);
  return rows.length ? html`<dl class="facts">${rows.map(([k, v]) => html`<div><dt>${k}</dt><dd>${v}</dd></div>`)}</dl>` : '';
};
const details = (pairs) => html`<dl class="rows">${pairs.filter(([, v]) => v).map(([k, v]) => html`<div><dt>${k}</dt><dd>${v}</dd></div>`)}</dl>`;

// Shown from the first burn on. Every figure and link comes from finalized blocks.
function burned(b) {
  if (!b?.ours || !positive(b.burned)) return '';
  const coins = (units) => (Number(units) / 1e6).toLocaleString('en-US', { maximumFractionDigits: units.length > 9 ? 0 : 2 });
  return html`${facts([['Burned', `${coins(b.burned)}${config.token.symbol ? ` ${config.token.symbol}` : ''}`], ['Share of supply', `${(Number(b.burned) / 1e13).toLocaleString('en-US', { maximumSignificantDigits: 3 })}%`], ['Burns', count(b.burns)]])}
    ${b.latest.length ? details(b.latest.slice(0, 5).map((x) => [when(x.time) || 'Burn', html`<a href="${config.solanaExplorer}/tx/${x.signature}" rel="noopener" target="_blank">${coins(x.amount)} burned</a>`])) : ''}`;
}

async function landing(req, res) {
  const fees = config.token ? config.fees?.burns().catch(() => null) : null;
  const [recent, slot, info, report, fire] = await Promise.all([pool.blocks(undefined, 6), node.slot(), bridge.info(), bridge.report(), fees]);
  const bridged = info?.program && info?.reserve;
  const blocks = listOf(recent);
  const full = blocks.find((b) => b.payments > 1 && b.proofBytes > 0);
  const body = html`
<div class="stage">
  <canvas id="scene" aria-hidden="true"></canvas>
  <section class="hero" data-step>
    <h1>The shielded SVM, <em>for the post quantum era.</em></h1>
    <p class="lede">Send SOL without showing who, to whom or how much. A fork of Solana, built on the cryptography Claude wrote and <a href="https://github.com/anthropics/crypto-notes" rel="noopener" target="_blank">Anthropic open sourced</a>.</p>
    <div class="card send" id="send"><h2>Send privately</h2><noscript><p class="fine">Turn on JavaScript to send.</p></noscript></div>
  </section>
  <section class="scene" data-step><div class="scene-in">
    <h2>Mined by AI</h2>
    <p>Give your AI one link and tell it to mine. It tries to break a real block, and every new attack that goes deep enough is yours.</p>
    <a class="button" href="/mine">Mine with your AI</a>
  </div></section>
  <section class="scene" data-step><div class="scene-in">
    <h2>Ready for quantum</h2>
    <p>A big enough quantum computer could break the math that hides payments on other chains. Private payments on ${N} do not use that math.</p>
  </div></section>
  <section class="scene" data-step><div class="scene-in">
    <h2>Private by design</h2>
    <p>Every payment proves it is valid without showing who sent it, who got it or how much it was.</p>
  </div></section>
  <section class="scene" data-step><div class="scene-in">
    <h2>One proof per block</h2>
    <p>Many payments, one small proof.${full ? html` In <a href="/block/${full.height}">block ${count(full.height)}</a> that is ${paymentsText(full.payments)} in ${size(full.proofBytes)}.` : ''}</p>
  </div></section>
  <section class="scene" data-step><div class="scene-in">
    <h2>Checked by the chain</h2>
    <p>Every node checks every private payment. A bad one never gets in.</p>
    <a class="button" href="/explorer">Open the explorer</a>
  </div></section>
  <section class="scene" data-step><div class="scene-in">
    ${bridged ? html`<h2>Backed one to one</h2>
    <p>Real SOL in, real SOL out.${positive(report?.vaultBalance) ? html` The bridge holds <a href="${config.solanaExplorer}/account/${report.vault}" rel="noopener" target="_blank">${sol(report.vaultBalance)} SOL on Solana</a>.` : ''}</p>
    <a class="button" href="/bridge">Open the bridge</a>` : html`<h2>SOL in, private inside, SOL out</h2>
    <p>Deposit SOL, send it privately, withdraw whenever you want.</p>
    <a class="button" href="/wallet">Open a wallet</a>`}
  </div></section>
  <div class="stage-end"></div>
</div>
<div class="sheet">
  ${config.token ? html`<section class="wrap token-row"><h2>${config.token.symbol ? `$${config.token.symbol}` : 'The token'}</h2>${tokenBox()}${burned(fire)}</section>` : ''}
  ${blocks.length ? html`<section class="wrap split">
    <div><h2>Latest blocks</h2><a class="button" href="/explorer">Open the explorer</a></div>
    <div>${blockTable(blocks)}</div></section>` : ''}
  <section class="wrap split">
    <div><h2>Built on Claude’s research</h2>
      <p>Claude wrote it. Anthropic open sourced it. ${N} runs it.</p>
      <a class="button" href="/research">Read the research</a></div>
    <ul class="sources">${SOURCES.slice(0, 4).map((s) => html`<li><h3><a href="${s.url}" rel="noopener" target="_blank">${s.title}</a></h3><p class="soft">${s.short}</p></li>`)}</ul>
  </section>
  <section class="wrap split">
    <div><h2>Run it yourself</h2><p>The whole chain can run on your own machine.</p><a class="button" href="/node">Run a node</a></div>
    <ul class="sources">
      <li><h3><a href="/node#build">Run a node</a></h3><p class="soft">Follow the chain and check every block.</p></li>
      <li><h3><a href="/node#prover">Pay from your own machine</a></h3><p class="soft">Your key never leaves it.</p></li>
      <li><h3><a href="/node#verify">Check any block</a></h3><p class="soft">Download it and test it yourself.</p></li>
    </ul>
  </section>
</div>`;
  send(res, { path: '/', body, scripts: ['landing'], cls: 'home' });
}

const bridgeData = (info, r) => ({ name: N, program: info.program, reserve: info.reserve, codename: config.codename, minLamports: info.minLamports, perTx: r?.limits?.perTx, explorer: config.solanaExplorer });
async function wallet(req, res) {
  const [r, info] = await Promise.all([bridge.report(), bridge.info()]);
  const ready = info?.program && info?.reserve && !r?.pausedReleases;
  send(res, {
    title: 'Wallet', path: '/wallet', description: `Send SOL privately on ${N}.`, scripts: ['inner', 'wallet'],
    body: html`${view({ title: 'Wallet', shape: 'key', cls: 'with-tool', intro: 'Send SOL privately. Withdraw to Solana anytime.',
      extra: html`<div id="wallet"><noscript><p class="empty">Turn on JavaScript to use the wallet.</p></noscript></div>` })}
      ${lower(html`<ol class="moves">
        <li class="rise"><h2>Shield</h2><p>Move SOL into your private balance.</p></li>
        <li class="rise"><h2>Send</h2><p>Nobody watching the chain sees who, to whom or how much.</p></li>
        <li class="rise"><h2>Withdraw</h2><p>Straight to your Solana wallet.</p></li></ol>
      <p class="fine"><a href="/docs#prover">How your key is handled</a></p>`)}
      ${data('program', program())}${ready ? data('bridge-info', bridgeData(info, r)) : ''}`,
  });
}

async function explorer(req, res) {
  const asked = /^\d{1,12}$/.test(req.query.from || '') ? Number(req.query.from) : undefined;
  const [stats, list, slot] = await Promise.all([pool.stats(), pool.blocks(asked, 25), node.slot()]);
  const blocks = listOf(list);
  const low = blocks.length ? Math.min(...blocks.map((b) => b.height)) : 0;
  const high = blocks.length ? Math.max(...blocks.map((b) => b.height)) : 0;
  const top = Math.max(high, stats?.height ?? high);
  const shown = blocks.slice(0, 5).map((b) => (b.payments > 0 ? 1 : 0));
  send(res, {
    title: 'Explorer', path: '/explorer', description: `Blocks and private payments on ${N}.`, scripts: ['explorer'],
    body: html`${view({ title: 'Explorer', shape: 'chain', options: { blocks: shown.length ? shown : [0] },
      intro: 'Every private block. The payments inside stay private.',
      extra: html`<form class="find" action="/find" method="get" role="search"><input class="input" name="q" aria-label="Block number or payment id" placeholder="Block number or payment id" autocomplete="off" required><button class="button primary">Find</button></form>
      ${facts([
        ['Slot', slot ? html`<span id="slot" data-value="${slot}">${count(slot)}</span>` : ''],
        ['Private blocks', positive(stats?.blocks) ? count(stats.blocks) : ''],
        ['Private payments', positive(stats?.payments) ? count(stats.payments) : ''],
        ['Shielded', positive(stats?.shielded) ? html`${sol(stats.shielded)} SOL` : ''],
      ])}` })}
      ${lower(blocks.length
        ? html`${asked === undefined ? ribbon(blocks) : ''}<div id="blocks" data-top="${top}"${asked === undefined ? html` data-live` : ''}>${blockTable(blocks)}</div><div class="pages"><span>${top > high && asked !== undefined ? html`<a class="button small" href="/explorer?from=${Math.min(top, high + 25)}">Newer</a>` : ''}</span><span>${low > 0 ? html`<a class="button small" href="/explorer?from=${low - 1}">Older</a>` : ''}</span></div>`
        : html`<p class="empty">${list ? html`No private blocks yet. The first one appears when someone <a href="/wallet">shields SOL</a>.` : 'Loading took too long. Refresh in a moment.'}</p>`)}`,
  });
}

function find(req, res) {
  const q = String(req.query.q || '').trim();
  if (/^[\d,]{1,15}$/.test(q)) return res.redirect(`/block/${q.replace(/,/g, '')}`);
  if (/^[0-9a-zA-Z]{16,128}$/.test(q)) return res.redirect(`/tx/${q}`);
  missing(res, req.path, 'Nothing matches that', 'Search by a block number or a full payment id.');
}

async function block(req, res, next) {
  if (!/^\d{1,12}$/.test(req.params.height)) return next();
  const b = await pool.block(req.params.height);
  if (!b || b.height === undefined) {
    const up = await pool.health();
    return missing(res, req.path, up ? `Block ${count(req.params.height)} was not found` : 'This block cannot be reached right now', up ? 'It may not have been made yet.' : 'Refresh in a moment.');
  }
  const txs = (b.txs || b.transactions || []).map((t) => (typeof t === 'string' ? { id: t } : t));
  const mints = b.mints || [];
  const outs = b.unshields || [];
  send(res, {
    title: `Block ${count(b.height)}`, path: `/block/${b.height}`, scripts: ['inner'],
    body: html`${view({ title: `Block ${count(b.height)}`, shape: 'block',
      intro: b.payments > 1 ? `${paymentsText(b.payments)}, one proof.` : b.payments === 1 ? 'One private payment.' : 'Deposits only.',
      extra: html`${facts([
        ['Private payments', b.payments > 0 ? count(b.payments) : ''],
        ['Proof', b.proofBytes > 0 ? size(b.proofBytes) : ''],
        ['Checked in', b.verifyMs > 0 ? ms(b.verifyMs) : ''],
        ['Fees', positive(b.fees) ? html`${sol(b.fees)} SOL` : ''],
      ])}<div class="actions">${b.hash ? html`<a class="button" href="/api/v1/raw/${b.height}">Download the block</a><a class="button" href="/node#verify">Check it yourself</a>` : ''}</div>` })}
      ${lower(html`<div class="panel">${details([
        ['Time', when(b.time)],
        ['Block hash', (b.hash || b.head) && html`<span class="mono">${b.hash || b.head}</span>`],
        ['Previous', b.prev && b.height > 0 ? html`<a class="mono" href="/block/${b.height - 1}">${b.prev}</a>` : ''],
        ['Transaction', b.signature && html`<span class="mono">${b.signature}</span>`],
        ['Deposits', mints.length ? html`${mints.map((m, i) => html`${i ? ', ' : ''}${sol(m.lamports)} SOL`)}` : ''],
        ...outs.map((o) => ['Paid out', html`${sol(o.lamports)} SOL to <span class="mono">${o.dest}</span>`]),
      ])}</div>
      ${txs.length ? html`<h2 class="block-gap" style="font-size:26px;margin-bottom:16px">Payments</h2><table class="table"><tbody>${txs.map((t) => html`<tr><td><a class="mono" href="/tx/${t.id}">${t.id}</a></td></tr>`)}</tbody></table>` : ''}`)}`,
  });
}

async function tx(req, res, next) {
  if (!/^[0-9a-zA-Z]{16,128}$/.test(req.params.id)) return next();
  const t = await pool.tx(req.params.id);
  if (!t || !t.id) {
    const up = await pool.health();
    return missing(res, req.path, up ? 'That payment was not found' : 'This payment cannot be reached right now', up ? 'Check the id, or wait for the next block if it was just sent.' : 'Refresh in a moment.');
  }
  const out = t.unshield || t.unshields?.[0];
  const marks = t.tachygrams || [];
  send(res, {
    title: 'Private payment', path: `/tx/${t.id}`, scripts: ['inner'],
    body: html`${view({ title: 'Private payment', shape: 'seal', split: out && positive(out.lamports) ? 0.35 : -2.3,
      intro: out && positive(out.lamports) ? 'A withdrawal. The sender stays private.' : 'Sender, receiver and amount are private.' })}
      ${lower(html`<div class="panel">${details([
        ['Payment', html`<span class="mono">${t.id}</span>`],
        ['Block', t.height !== undefined && t.height !== null ? html`<a href="/block/${t.height}">${count(t.height)}</a>` : ''],
        ['Time', when(t.time)],
        ['Paid out', out && positive(out.lamports) ? html`${sol(out.lamports)} SOL to <span class="mono">${out.dest}</span>` : ''],
        ['Fee', positive(t.fee) ? html`${sol(t.fee)} SOL` : ''],
        ['On chain', marks.length ? html`${marks.map((m) => html`<div class="mono">${m}</div>`)}` : ''],
      ])}</div>
`)}`,
  });
}

async function bridgePage(req, res) {
  const [r, info] = await Promise.all([bridge.report(), bridge.info()]);
  const open = info?.program && info?.reserve && !r?.pausedDeposits;
  const link = (a) => html`<a class="mono" href="${config.solanaExplorer}/account/${a}" rel="noopener" target="_blank">${short(a, 10, 10)}</a>`;
  send(res, {
    title: 'Bridge', path: '/bridge', description: `Move SOL between Solana and ${N}.`, scripts: open ? ['inner', 'bridge'] : ['inner'],
    body: html`${view({ title: 'Bridge', shape: 'bridge', cls: 'with-tool', intro: `Move SOL between Solana and ${N}.`,
      extra: html`<div>${open ? html`<div id="bridge"></div>${data('bridge-info', bridgeData(info, r))}` : html`<p class="empty">${r?.pausedDeposits ? 'Deposits are paused.' : 'The bridge cannot be reached right now.'}</p>`}</div>` })}
      ${lower(html`<div class="cols even">
          ${r && positive(r.vaultBalance) ? html`<div class="card"><h2>Backed one to one</h2>${details([
            ['SOL on Solana', html`${sol(r.vaultBalance)} SOL`],
            [`SOL on ${N}`, positive(r.wrapped) ? html`${sol(r.wrapped)} SOL` : ''],
            ['Vault', r.vault ? link(r.vault) : ''],
          ])}</div>` : ''}
          ${r?.attestors?.total ? html`<div class="card"><h2>Limits</h2>${details([
            ['Per transfer', positive(r.limits?.perTx) ? html`${sol(r.limits.perTx)} SOL` : ''],
            ['Withdrawals per day', positive(r.limits?.perDay) ? html`${sol(r.limits.perDay)} SOL` : ''],
            ['Bridge total', positive(r.limits?.cap) ? html`${sol(r.limits.cap)} SOL` : ''],
            ['Program', info?.program ? link(info.program) : ''],
          ])}</div>` : ''}
          </div><p class="fine"><a href="/docs#bridge">How the bridge works</a></p>`)}`,
  });
}

async function research(req, res) {
  const recent = listOf(await pool.blocks(undefined, 25));
  const paid = recent.find((b) => b.payments > 0);
  const live = paid ? await pool.block(paid.height) : null;
  const first = live?.txs?.[0];
  const example = first ? (typeof first === 'string' ? first : first.id) : null;
  const src = (p) => (config.repoUrl ? html`<a class="mono" href="${config.repoUrl}/blob/main/${p}" rel="noopener" target="_blank">${p}</a>` : html`<span class="mono">${p}</span>`);
  send(res, {
    title: 'Research', path: '/research', scripts: ['inner'], description: `The research ${N} is built on.`,
    body: html`<div class="inner follow">
      <div class="follow-text"><h1>Research</h1>
      <p class="intro">The papers behind ${N}.</p>
      <ul class="papers">${SOURCES.map((s) => {
        const files = s.files.filter(repoHas);
        return html`<li id="${s.id}" data-pick class="panel"><div><h3><a href="${s.url}" rel="noopener" target="_blank">${s.title}</a></h3><p class="by">${s.by}</p></div>
          <div><p>${s.text}</p>${s.also ? html`<p class="used"><a href="${s.also[1]}" rel="noopener" target="_blank">${s.also[0]}</a></p>` : ''}
          ${files.map((f) => html`<p class="used"><span class="soft">Used in</span> ${src(f)}</p>`)}
          ${s.live && example ? html`<p class="used"><span class="soft">Seen in</span> <a class="mono" href="/tx/${example}">${short(example, 12, 8)}</a></p>` : ''}</div></li>`;
      })}</ul>
      <p class="fine" style="max-width:72ch">${N} is an independent project. The authors are not involved.</p></div>
      <canvas class="follow-art" data-shape="papers" data-options="${JSON.stringify({ count: SOURCES.length })}" aria-hidden="true"></canvas></div>`,
  });
}

async function runNode(req, res) {
  const [version, genesis] = await Promise.all([node.version(), node.genesis()]);
  send(res, { title: 'Run a node', path: '/node', scripts: ['inner'], description: `Run ${N} on your own machine.`, body: nodePage({ version, genesis, details, site: config.siteUrl || `${req.protocol}://${req.get('host')}` }) });
}

const lost = (title, intro, href, label) => view({ title, intro, shape: 'curve', extra: href ? html`<div class="actions"><a class="button" href="${href}">${label}</a></div>` : '' });
function missing(res, here, heading, text) {
  send(res, { title: heading, path: here, scripts: ['inner'], body: lost(heading, text, '/explorer', 'Open the explorer') }, 404);
}
export const notFound = (here) => page({ title: 'Page not found', path: here, scripts: ['inner'], body: lost('Page not found', 'The address may have changed.', '/', 'Go to the front page') });
export const failure = () => page({ title: 'Something went wrong', path: '/', scripts: ['inner'], body: lost('Something went wrong', 'Refresh the page in a moment.') });

export function pages() {
  const app = express.Router();
  app.get('/', landing);
  app.get('/wallet', wallet);
  app.get('/explorer', explorer);
  app.get('/find', find);
  app.get('/block/:height', block);
  app.get('/tx/:id', tx);
  app.get('/bridge', bridgePage);
  app.get('/tokenomics', async (req, res) => {
    const fire = config.token ? await config.fees?.burns().catch(() => null) : null;
    send(res, { title: 'Tokenomics', path: '/tokenomics', scripts: ['inner'], description: `How the ${N} supply is split.`, body: tokenomicsPage({ facts, burned: burned(fire) }) });
  });
  app.get('/research', research);
  app.get('/node', runNode);
  app.get('/docs', (req, res) => send(res, { title: 'Docs', path: '/docs', scripts: ['inner'], body: docsPage() }));
  return app;
}
