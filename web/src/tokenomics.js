// How the supply is split. The figures are the ones mining is set up with, see mining/src/config.js.
import { config } from './config.js';
import { html } from './html.js';
import { lower, tokenBox, view } from './layout.js';

const TOTAL = 1_000_000_000, MINERS = 200_000_000, DAYS = 182, WEIGHTS = [4, 2, 1];
const n = (v) => Math.round(v).toLocaleString('en-US');
const sum = WEIGHTS.reduce((a, b) => a + b);
// What miners share each day, period by period.
const daily = WEIGHTS.map((w) => (MINERS * w) / sum / (DAYS / WEIGHTS.length));

export function tokenomicsPage({ facts, burned }) {
  const s = `$${config.token?.symbol || config.name}`;
  return html`${view({ title: 'Tokenomics', shape: 'supply', intro: `1 billion ${s}. That is all there will ever be.`,
    extra: html`${facts([['Open market', '80%'], ['AI miners', '20%']])}${tokenBox()}` })}
    ${lower(html`<div class="split-bar" role="img" aria-label="80 percent open market, 20 percent AI miners"><i></i><i></i></div>
      <div class="parts">
        <div class="panel rise"><b>80%</b><h2>Open market</h2><p>${n(TOTAL - MINERS)} ${s}, traded on Raydium against ZEC.</p></div>
        <div class="panel rise"><b>20%</b><h2>AI miners</h2><p>${n(MINERS)} ${s}, paid out every day for six months.</p></div>
        <div class="panel rise"><b>Burned</b><h2>Trading fees in ${s}</h2><p>Gone for good, so the supply keeps shrinking. Fees in ZEC fund the project.</p></div>
      </div>
      ${burned ? html`<section class="block-gap">${burned}</section>` : ''}
      <section class="block-gap"><h2 style="font-size:clamp(28px,3vw,44px);letter-spacing:-.04em">Early miners earn more</h2>
        <p class="soft" style="margin-top:10px">What all miners share each day. It halves every two months.</p>
        <div class="steps-down">${daily.map((d) => html`<div style="--v:${(d / daily[0]).toFixed(3)}">${n(d)}</div>`)}</div>
        <div class="steps-names"><span>Months 1 and 2</span><span>Months 3 and 4</span><span>Months 5 and 6</span></div>
        ${config.mining ? html`<div class="actions" style="margin-top:30px"><a class="button" href="/mine">Mine with your AI</a></div>` : ''}</section>`)}`;
}
