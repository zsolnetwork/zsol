// Talks to the shielded engine, the chain's RPC and the bridge. Every read has a short timeout and
// returns null when the other side is away, so pages can leave the element out.
import fs from 'node:fs';
import path from 'node:path';
import { config } from './config.js';

export async function getJson(url, { timeout = 2500, ...init } = {}) {
  try {
    const r = await fetch(url, { ...init, signal: AbortSignal.timeout(timeout) });
    if (!r.ok) return null;
    return await r.json();
  } catch {
    return null;
  }
}

// Reads that many visitors share are kept for one second.
const memo = new Map();
export function shared(key, load, ttl = 1000) {
  const hit = memo.get(key);
  if (hit && hit.until > Date.now()) return hit.value;
  if (memo.size > 500) memo.clear();
  const value = load();
  memo.set(key, { value, until: Date.now() + ttl });
  return value;
}

const v1 = (p) => shared(p, () => getJson(`${config.daemonUrl}/v1${p}`));
export const pool = {
  health: () => v1('/health'),
  head: () => v1('/head'),
  stats: () => v1('/stats'),
  blocks: (from, limit) => v1(`/blocks?${from === undefined ? '' : `from=${from}&`}limit=${limit}`),
  block: (h) => v1(`/block/${h}`),
  tx: (id) => v1(`/tx/${id}`),
};

let rpcId = 0;
export const rpc = async (url, method, params = []) => {
  const r = await getJson(url, {
    method: 'POST',
    headers: { 'content-type': 'application/json' },
    body: JSON.stringify({ jsonrpc: '2.0', id: ++rpcId, method, params }),
  });
  return r && 'result' in r ? r.result : null;
};
export const node = {
  slot: () => shared('slot', () => rpc(config.nodeRpcUrl, 'getSlot', [{ commitment: 'finalized' }])),
  version: () => shared('version', () => rpc(config.nodeRpcUrl, 'getVersion'), 30_000),
  genesis: () => shared('genesis', () => rpc(config.nodeRpcUrl, 'getGenesisHash'), 60_000),
  account: (a) => shared(`acc:${a}`, () => rpc(config.nodeRpcUrl, 'getAccountInfo', [a, { encoding: 'base64', dataSlice: { offset: 0, length: 0 } }]), 5000),
};
export const bridge = {
  report: () => shared('bridge', () => getJson(`${config.bridgeUrl}/reserve`, { timeout: 6000 }), 5000),
  info: () => shared('bridge-info', () => getJson(`${config.bridgeUrl}/info`), 5000),
};

// Addresses the node agent publishes. Read fresh so a new chain needs no restart.
export function program() {
  try {
    return JSON.parse(fs.readFileSync(path.join(config.repoRoot, 'shared/program.json'), 'utf8'));
  } catch {
    return null;
  }
}
export const repoHas = (p) => fs.existsSync(path.join(config.repoRoot, p));
