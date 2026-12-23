// Which AI app a test came through. The name is what the app says about itself when it connects, and nobody checks it. So it is kept as a
// note beside the inscription and has no part in rewards, limits or difficulty.
import { randomBytes } from 'node:crypto';

const KNOWN = [['Claude', /claude|anthropic/i], ['ChatGPT', /chatgpt|openai|codex/i], ['Grok', /grok|\bx\.?ai\b/i], ['Gemini', /gemini/i], ['Cursor', /cursor/i]];
export const APPS = [...KNOWN.map(([name]) => name), 'Other'];
// Plain letters, digits and a few signs, 40 at most.
export const clean = (name) => (typeof name === 'string' ? name.slice(0, 200).replace(/[^A-Za-z0-9 ._/-]/g, '').replace(/\s+/g, ' ').trim().slice(0, 40) : '');
export const appOf = (name) => KNOWN.find(([, re]) => re.test(name))?.[0] || 'Other';

// An app names itself only in its first call. The answer hands the name back as the session id, which MCP clients repeat with every
// later call, so no instance has to remember anything.
export const sessionFor = (body) => {
  const first = (Array.isArray(body) ? body : [body]).find((m) => m?.method === 'initialize');
  return first ? `a1.${Buffer.from(clean(first.params?.clientInfo?.name)).toString('base64url')}.${randomBytes(9).toString('base64url')}` : null;
};
export const nameFrom = (session) => { const m = /^a1\.([\w-]{0,60})\.[\w-]{12}$/.exec(typeof session === 'string' ? session : ''); return m ? clean(Buffer.from(m[1], 'base64url').toString('latin1')) : ''; };
