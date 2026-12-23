// Safe HTML templating: everything interpolated is escaped unless it came from html`` itself.
class Raw { constructor(s) { this.s = s; } toString() { return this.s; } }
const ENT = { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' };
export const esc = (v) => String(v).replace(/[&<>"']/g, (c) => ENT[c]);
const part = (v) =>
  v === null || v === undefined || v === false ? '' : v instanceof Raw ? v.s : Array.isArray(v) ? v.map(part).join('') : esc(v);
export const html = (s, ...v) => new Raw(s.reduce((a, t, i) => a + t + (i < v.length ? part(v[i]) : ''), ''));
export const raw = (s) => new Raw(String(s));

const LAMPORTS = 1_000_000_000n;
export function sol(lamports) {
  let n;
  try { n = BigInt(lamports ?? 0); } catch { return ''; }
  const neg = n < 0n;
  if (neg) n = -n;
  const frac = (n % LAMPORTS).toString().padStart(9, '0').replace(/0+$/, '');
  const whole = (n / LAMPORTS).toString().replace(/\B(?=(\d{3})+$)/g, ',');
  return `${neg ? '−' : ''}${whole}${frac ? `.${frac}` : ''}`;
}
export const positive = (v) => { try { return BigInt(v ?? 0) > 0n; } catch { return Number(v) > 0; } };
export const count = (n) => Number(n).toLocaleString('en-US');
export const size = (b) => (b >= 1000 ? `${(b / 1000).toFixed(1)} KB` : `${b} bytes`);
export const ms = (v) => (v >= 1000 ? `${(v / 1000).toFixed(2)} s` : `${v < 1 ? "under 1" : Math.round(v)} ms`);
export const short = (s, a = 8, b = 6) => (s && s.length > a + b + 1 ? `${s.slice(0, a)}…${s.slice(-b)}` : s);
export function when(t) {
  if (!t) return null;
  const d = new Date(Number(t) < 1e12 ? Number(t) * 1000 : Number(t));
  if (Number.isNaN(d.getTime())) return null;
  const iso = d.toISOString();
  return html`<time datetime="${iso}">${d.toLocaleString('en-GB', { day: 'numeric', month: 'short', hour: '2-digit', minute: '2-digit', timeZone: 'UTC' })} UTC</time>`;
}
