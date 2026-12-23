// Who is asking, for the request limits only. An address is held in memory for one minute and never stored or logged.
import net from 'node:net';
import { config } from './config.js';

// Railway's edge writes the visitor's address into X-Real-IP itself. X-Forwarded-For can hold more than one hop there, and the
// last one is shared by many visitors. Everywhere else the address is the one that TRUST_PROXY leads to.
const address = (req) => {
  const given = config.railway && req.headers['x-real-ip'];
  return typeof given === 'string' && net.isIP(given.trim()) ? given.trim() : String(req.ip || '');
};

// An IPv6 network of /64 is one visitor, in whatever way the address is written.
export function group(ip) {
  const v4 = /^(?:::ffff:)?(\d+\.\d+\.\d+\.\d+)$/i.exec(ip);
  if (v4) return v4[1];
  if (net.isIP(ip) !== 6) return ip.slice(0, 64);
  const [head, tail] = ip.split('%')[0].toLowerCase().split('::');
  const a = head ? head.split(':') : []; const b = tail ? tail.split(':') : [];
  const all = tail === undefined ? a : [...a, ...Array(Math.max(0, 8 - a.length - b.length)).fill('0'), ...b];
  return all.slice(0, 4).map((x) => Number.parseInt(x, 16).toString(16)).join(':');
}
export const visitor = (req) => group(address(req));

const MOST = 50_000; // visitors remembered in one minute. Beyond that new ones wait, so memory has a limit
export function limiter(perMinute, { cost = () => 1, page = false } = {}) {
  const seen = new Map();
  setInterval(() => seen.clear(), 60_000).unref();
  return (req, res, next) => {
    const key = visitor(req);
    const n = (seen.get(key) ?? (seen.size < MOST ? 0 : Infinity)) + cost(req);
    if (Number.isFinite(n)) seen.set(key, n);
    if (n > perMinute && page) { res.set('retry-after', '60'); return next(Object.assign(new Error('limit'), { status: 429 })); }
    if (n > perMinute) return res.status(429).set('retry-after', '60').json({ error: 'Too many requests from this connection. Try again in a minute.' });
    next();
  };
}
