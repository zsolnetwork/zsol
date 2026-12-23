// Tiny element builder. Text always goes in as text, so nothing from the network becomes markup.
export function h(tag, props = {}, ...kids) {
  const el = document.createElement(tag);
  for (const [k, v] of Object.entries(props || {})) {
    if (v === undefined || v === null || v === false) continue;
    if (k.startsWith('on')) el.addEventListener(k.slice(2), v);
    else if (k === 'class') el.className = v;
    else if (k in el && k !== 'list') el[k] = v;
    else el.setAttribute(k, v);
  }
  el.append(...kids.flat(9).filter((x) => x !== null && x !== undefined && x !== false));
  return el;
}
export const show = (host, ...kids) => { host.replaceChildren(...kids.flat(9).filter(Boolean)); return host; };
export const rows = (pairs) => h('dl', { class: 'rows' }, pairs.filter((p) => p && p[1]).map(([k, v]) => h('div', {}, h('dt', {}, k), h('dd', {}, v))));
export const short = (s, a = 10, b = 8) => (s.length > a + b + 1 ? `${s.slice(0, a)}…${s.slice(-b)}` : s);
export const size = (b) => (b >= 1000 ? `${(b / 1000).toFixed(1)} KB` : `${b} bytes`);
export const secs = (v) => (v >= 1000 ? `${(v / 1000).toFixed(1)} s` : `${Math.max(1, Math.round(v))} ms`);
// Counts real elapsed time while something is being made.
export function clock(el, text) {
  const t0 = performance.now();
  const tick = () => { el.textContent = `${text} ${Math.floor((performance.now() - t0) / 1000)} s`; };
  tick();
  const id = setInterval(tick, 1000);
  return () => clearInterval(id);
}
