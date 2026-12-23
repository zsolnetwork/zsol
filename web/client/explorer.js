// The explorer keeps up with the chain: the slot counts on, and a new block joins the chain in the scene.
import { stage } from './inner.js';

const slot = document.querySelector('#slot');
const live = document.querySelector('#blocks[data-live]');
let height = Number(live?.dataset.top ?? -1);
let shown = Number(slot?.dataset.value || 0);
const read = async (path, init) => { const r = await fetch(path, init); if (!r.ok) throw new Error('busy'); return r.json(); };

async function tick() {
  if (document.hidden) return;
  try {
    if (slot) {
      const { result } = await read('/api/rpc', { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ method: 'getSlot' }) });
      const from = shown;
      const t0 = performance.now();
      const run = (now) => {
        const k = Math.min(1, (now - t0) / 2800);
        shown = Math.round(from + (result - from) * k);
        slot.textContent = shown.toLocaleString('en-US');
        if (k < 1) requestAnimationFrame(run);
      };
      if (result > from) requestAnimationFrame(run);
    }
    if (live) {
      const got = await read('/api/v1/blocks?limit=5');
      const list = Array.isArray(got) ? got : got.blocks || [];
      const top = Math.max(-1, ...list.map((b) => b.height));
      if (top > height) {
        height = top;
        stage?.change({ blocks: list.sort((a, b) => b.height - a.height).map((b) => (b.payments > 0 ? 1 : 0)) });
        const next = new DOMParser().parseFromString(await (await fetch('/explorer')).text(), 'text/html').querySelector('.lower');
        if (next) document.querySelector('.lower').replaceWith(document.adoptNode(next));
      }
    }
  } catch { /* the next pass tries again */ }
}
if (slot || live) setInterval(tick, 3000);
