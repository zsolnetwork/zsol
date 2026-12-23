import { asset } from './assets.js';
import { config } from './config.js';
import { html, short } from './html.js';

const NAV = [
  ['/wallet', 'Wallet'],
  ['/mine', 'Mine'],
  ['/explorer', 'Explorer'],
  ['/bridge', 'Bridge'],
  ['/tokenomics', 'Tokenomics'],
  ['/research', 'Research'],
  ['/node', 'Run a node'],
  ['/docs', 'Docs'],
];

// The mining page is linked only when mining runs beside the site.
const nav = () => NAV.filter(([href]) => href !== '/mine' || config.mining);

// The mark is the coin itself: clear on one side, sealed on the other.
export const mark = html`<svg class="mark" viewBox="0 0 32 32" aria-hidden="true"><circle cx="16" cy="16" r="13" fill="none" stroke="currentColor" stroke-width="2.4"/><path d="M17.2 3.1a13 13 0 0 1 0 25.8z" fill="currentColor"/><path d="M11.4 9.4v13.2" stroke="currentColor" stroke-width="2.4" stroke-linecap="round"/></svg>`;

export const buyLink = (cls = 'button') =>
  config.token && config.token.symbol
    ? html`<a class="${cls}" href="${config.token.buyUrl}" rel="noopener" target="_blank">Buy $${config.token.symbol}</a>`
    : config.token
      ? html`<a class="${cls}" href="${config.token.buyUrl}" rel="noopener" target="_blank">Buy the token</a>`
      : '';

export const copyBox = (label, value, link) => html`<div class="copybox">
  <span class="copybox-label">${label}</span>
  ${link ? html`<a class="mono" href="${link}" rel="noopener" target="_blank">${value}</a>` : html`<span class="mono">${value}</span>`}
  <button type="button" class="button small" data-copy="${value}">Copy</button>
</div>`;

export const tokenBox = () =>
  config.token
    ? html`<div class="token">
        ${copyBox(config.token.symbol ? `$${config.token.symbol} contract` : 'Token contract', config.token.ca, `${config.solanaExplorer}/token/${config.token.ca}`)}
        ${buyLink()}
      </div>`
    : '';

export function page({ title, description, path: here, body, scripts = ['site'], cls = '' }) {
  const full = title ? `${title} | ${config.name}` : `${config.name} | ${config.fullName}`;
  const desc = description || `Send SOL privately. ${config.name} is a fork of Solana with private payments built in.`;
  return html`<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<title>${full}</title>
<meta name="description" content="${desc}">
<meta name="theme-color" content="#eaeeec">
<meta property="og:title" content="${full}">
<meta property="og:description" content="${desc}">
<meta property="og:type" content="website">
${config.siteUrl ? html`<link rel="canonical" href="${config.siteUrl}${here}"><meta property="og:url" content="${config.siteUrl}${here}">` : ''}
<link rel="icon" href="/assets/mark.svg" type="image/svg+xml">
<link rel="preload" href="/assets/inter.woff2" as="font" type="font/woff2" crossorigin>
<link rel="stylesheet" href="${asset('site.css')}">
</head>
<body class="${cls}">
<a class="skip" href="#main">Skip to content</a>
<header class="top">
  <a class="brand" href="/">${mark}<span>${config.name}</span></a>
  <button type="button" class="menu" aria-expanded="false" aria-controls="nav">Menu</button>
  <nav id="nav" aria-label="Main">
    ${nav().map(([href, label]) => html`<a href="${href}"${here === href || (href === '/explorer' && /^\/(block|tx)\//.test(here)) ? html` aria-current="page"` : ''}>${label}</a>`)}
    ${buyLink('button small nav-buy')}
    <div id="connect"${config.mining ? html` data-mine="1"` : ''}></div>
  </nav>
</header>
<main id="main">${body}</main>
<footer class="foot">
  <div class="foot-in">
    <a class="brand" href="/">${mark}<span>${config.name}</span></a>
    <nav aria-label="Footer">
      ${nav().map(([href, label]) => html`<a href="${href}">${label}</a>`)}
      ${config.repoUrl ? html`<a href="${config.repoUrl}" rel="noopener" target="_blank">Source</a>` : ''}
      ${config.xUrl ? html`<a href="${config.xUrl}" rel="noopener" target="_blank">X</a>` : ''}
    </nav>
    ${config.token ? html`<p class="foot-token"><span class="mono" title="${config.token.ca}">${short(config.token.ca, 10, 8)}</span> <button type="button" class="link" data-copy="${config.token.ca}">Copy contract</button></p>` : ''}
    <p class="foot-note">A fork of Solana, built on <a href="https://github.com/anthropics/crypto-notes/tree/main/notes/000012-pq-zcash" rel="noopener" target="_blank">Claude’s open source cryptography</a>. ${config.name} is an independent project.</p>
  </div>
</footer>
${scripts.map((s) => html`<script type="module" src="${asset(`${s}.js`)}"></script>`)}
</body>
</html>`.toString();
}

// The head of an inner page: words on one side, the page's own scene on the other.
export const view = ({ title, intro, shape, split, options, extra, cls = '' }) => html`<div class="inner view ${cls}">
  <div class="view-text"><h1>${title}</h1>${intro ? html`<p class="intro">${intro}</p>` : ''}${extra || ''}</div>
  <canvas class="view-art" data-shape="${shape}"${split === undefined ? '' : html` data-split="${split}"`}${options ? html` data-options="${JSON.stringify(options)}"` : ''} aria-hidden="true"></canvas>
</div>`;
export const lower = (...kids) => html`<div class="sheet lower"><div class="inner">${kids}</div></div>`;
