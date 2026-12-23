import { config } from './config.js';
import { html } from './html.js';
import { lower, view } from './layout.js';
import { repoHas } from './upstream.js';

const N = config.name;
const code = (t) => html`<pre><code>${t.trim()}</code></pre>`;
const clone = () => (config.repoUrl ? `git clone ${config.repoUrl}\ncd ${config.repoUrl.split('/').pop().replace(/\.git$/, '')}\n` : '');

export function nodePage({ version, genesis, details, site }) {
  return html`${view({ title: 'Run a node', shape: 'ring', intro: 'Follow the chain on your own machine.',
    extra: version || genesis ? html`<div class="panel">${details([
      ['Genesis hash', genesis && html`<span class="mono">${genesis}</span>`],
      ['Version', version?.['solana-core']],
    ])}</div>` : '' })}
    ${lower(html`<ol class="steps">
      <li id="requirements"><div><h2>What you need</h2></div><div><p>Linux on a recent x86 processor with AVX 512, GFNI, VBMI2 and VPCLMULQDQ. Most Intel servers since Ice Lake and AMD chips since Zen 4 have them. You also need Rust from rustup.</p>
        <p>This prints four lines when your processor is ready.</p>
        ${code("grep -oE -m1 'avx512f|gfni|avx512_vbmi2|vpclmulqdq' /proc/cpuinfo | sort -u")}</div></li>
      <li id="build"><div><h2>Build the node</h2><p>The first build takes a while. Grab a coffee.</p></div><div>${code(`${clone()}cd node\ncargo build --release -p agave-validator -p shield-ctl --features agave-validator/agave-unstable-api`)}</div></li>
      ${config.entrypoint && config.publicRpc && genesis ? html`<li id="join"><div><h2>Join the chain</h2><p>Your node starts from the latest state and checks each block after it.</p></div><div>${code(`JOIN=snapshot LEADER_RPC=${config.publicRpc} LEADER_GOSSIP=${config.entrypoint} \\
  EXPECTED_HASH=${genesis} sh run-follower.sh`)}</div></li>` : ''}
      <li id="prover"><div><h2>Pay from your own machine</h2><p>Your key never leaves it.</p></div><div>${code(`cd pool\nRUSTFLAGS="-C target-cpu=native" cargo build --release\ncd target/release\n./shield-cli keygen my.key\n./shield-cli --url ${site}/api --seed my.key balance\n./shield-cli --url ${site}/api --seed my.key send ADDRESS LAMPORTS`)}
        <p>The same key works in the web wallet.</p></div></li>
      <li id="verify"><div><h2>Check a block</h2><p>Download a block from its page and run the same check the nodes run.</p></div><div>${code('./shield-cli verify block-1.bin')}</div></li>
    </ol>`)}`;
}

const DOC_FILES = [['docs/ARCHITECTURE.md', 'Architecture'], ['docs/SECURITY.md', 'Security']];

export function docsPage() {
  return html`<div class="inner doc-page"><h1>Docs</h1>
  <p class="intro">How ${N} works.</p>
  <div class="docs block-gap">
  <nav aria-label="On this page"><a href="#payment">A private payment</a><a href="#wallet">Your wallet</a><a href="#prover">How your key is handled</a><a href="#blocks">Blocks and validators</a><a href="#bridge">The bridge</a><a href="#seen">What this site sees</a><a href="#trust">What you rely on</a><a href="#api">API</a></nav>
  <article class="prose">
    <section data-shape="seal">
    <h2 id="payment">A private payment</h2>
    <p>Shielded SOL is held as coins. Each coin is a hash that hides its owner and its amount. To pay, a wallet spends old coins and makes new ones, and proves that the coins were real, that the owner approved, and that the amounts balance.</p>
    <p>The chain stores the proof, marks for the coins spent and made, and an encrypted note for the receiver. The marks all look alike.</p>
    <table><thead><tr><th>Step</th><th>What the public sees</th></tr></thead><tbody>
      <tr><td>Shield</td><td>The amount and the public account it came from</td></tr>
      <tr><td>Send</td><td>That a valid payment happened, and its fee</td></tr>
      <tr><td>Withdraw</td><td>The amount and the address it went to</td></tr></tbody></table>
    <p>Use different amounts and different times for deposits and withdrawals, so they are harder to match up.</p>
    </section>
    <section data-shape="key">
    <h2 id="wallet">Your wallet</h2>
    <p>Open a wallet by signing a message with your Solana wallet. The same Solana wallet always opens the same private wallet. Only ever sign that message on this site, because the signature is what opens it. You can also create one with its own key and save the key yourself. Either way it closes with the tab. The same key controls a private address for private payments and a public account where SOL from the bridge arrives.</p>
    </section>
    <section data-shape="tree">
    <h2 id="prover">How your key is handled</h2>
    <p>Your key stays in your browser. Your payments are made there too, and we only get them finished. A private payment does not show us who paid, who got paid or how much. A withdrawal shows its amount and where it goes.</p>
    <p>Some browsers can’t do this. The wallet then asks if we should do it for you. If you say yes, your key is sent to us while you use that tab, so we can see your payments and could move your SOL. People who have your private address can then also recognise your deposits. If you say no, nothing is sent.</p>
    </section>
    <section data-shape="block">
    <h2 id="blocks">Blocks and validators</h2>
    <p>Private payments are gathered into a private block with one merged proof. The block is submitted to a program built into every node. Each validator checks the proof, checks that no coin is spent twice, and only then updates the pool. If the check fails, nothing changes.</p>
    <p>The pool’s own account shows how much SOL it holds. The program refuses any step that would leave it holding less than it owes.</p>
    </section>
    <section data-shape="bridge">
    <h2 id="bridge">The bridge</h2>
    <p>SOL is locked in a program on Solana and the same amount is credited here from a reserve set aside when the chain began. Going home, SOL is returned to the reserve with your Solana address attached, and a set of signers releases it on Solana. A release needs a minimum number of signers and stays within limits for each transfer and each day.</p>
    </section>
    <section data-shape="curve">
    <h2 id="seen">What this site sees</h2>
    <p>Pages, fonts and scripts all come from this site, and there are no trackers. A connected Solana wallet stays in your tab, and it sends bridge deposits by itself when it can.</p>
    <ul>
      <li>Your network address arrives with every request. We use it to limit requests and do not store it. Our hosting provider keeps an access log with the address, the page and the time.</li>
      <li>The wallet asks for the balance of your public account, so that account arrives from your connection. A finished payment does too.</li>
      <li>The bridge keeps names and amounts only while a transfer is open, and a withdrawal until its day is over. Both remain public on the two chains.</li>
      <li>Mining keeps your Solana address and your inscriptions, and your X account number if you signed in with X.</li>
    </ul>
    <p>A VPN keeps your own network address out of all of this. So does <a href="/node">your own node</a> for reading the chain.</p>
    </section>
    <section data-shape="ring">
    <h2 id="trust">What you rely on</h2>
    <ul>
      <li>The bridge signers. Enough of them acting together can release SOL from the vault, up to its limits. The project runs the first set.</li>
      <li>Us, for the web wallet. This site gives your browser the program that holds your key. If you chose to let us make your payments, we get the key too.</li>
      <li>Solana’s own signatures. Solana, the bridge and validator votes use curves today. The private payment is the part that uses no elliptic curves.</li>
      <li>One block producer today. Other nodes check its blocks as they follow the chain.</li>
      <li>The admin keys. One can pause the pool, and another can upgrade the bridge program.</li>
      <li>The proof system. Its merging step rests on an assumption that systems of this kind share, and the privacy of the whole is argued in outline in the research.</li>
      <li>Research code. Deposits are capped for that reason.</li>
    </ul>
    ${DOC_FILES.some(([f]) => config.repoUrl && repoHas(f)) ? html`<p>The full account is in ${DOC_FILES.filter(([f]) => repoHas(f)).map(([f, t], i) => html`${i ? ' and ' : ''}<a href="${config.repoUrl}/blob/main/${f}" rel="noopener" target="_blank">${t}</a>`)}.</p>` : ''}
    </section>
    <section data-shape="chain">
    <h2 id="api">API</h2>
    <p>Amounts are strings in lamports. One SOL is 1,000,000,000 lamports.</p>
    ${code(`GET  /api/v1/head
GET  /api/v1/stats
GET  /api/v1/blocks?from=100&limit=20
GET  /api/v1/block/:height
GET  /api/v1/tx/:id
GET  /api/v1/raw/:height
GET  /api/v1/proof/:height
POST /api/v1/submit
GET  /api/bridge
POST /api/rpc`)}
    <p><code>/api/rpc</code> takes the usual Solana JSON RPC calls for reading accounts and sending transactions.</p>
    </section>
  </article>
  <canvas class="follow-art" data-shape="seal" data-options="${JSON.stringify({ blocks: [1, 1, 1, 1, 1] })}" aria-hidden="true"></canvas></div></div>`;
}
