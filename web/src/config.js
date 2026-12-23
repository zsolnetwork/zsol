// Every setting the site reads lives here. Change PROJECT_NAME and the whole site follows.
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const env = (k, d = '') => (process.env[k] || '').trim() || d;
const url = (k, d = '') => env(k, d).replace(/\/+$/, '');
const BASE58 = /^[1-9A-HJ-NP-Za-km-z]{32,44}$/;

const tokenCa = env('TOKEN_CA');

export const config = {
  mining: false, // set when the mining part has started
  fees: null, // the fee vault, set at start
  name: env('PROJECT_NAME', 'ZSOL'),
  fullName: env('PROJECT_FULL_NAME', env('PROJECT_NAME') || 'Shielded Solana'),
  port: Number(env('PORT', '3000')),
  repoRoot: path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..'),
  siteUrl: url('SITE_URL', 'https://zsol.network'),
  repoUrl: url('REPO_URL'),
  xUrl: url('X_URL', 'https://x.com/zsolnetwork'),
  daemonUrl: url('DAEMON_URL', 'http://127.0.0.1:8900'),
  nodeRpcUrl: url('NODE_RPC_URL', 'http://127.0.0.1:8899'),
  bridgeUrl: url('BRIDGE_URL', 'http://127.0.0.1:8950'),
  solanaRpcUrl: url('SOLANA_RPC_URL', 'https://api.mainnet-beta.solana.com'),
  // host:port of a public node of our chain. When set, the node page shows how to join.
  entrypoint: env('NODE_ENTRYPOINT'),
  // http address of a public RPC of our chain, where a new node gets the latest state
  publicRpc: url('NODE_PUBLIC_RPC'),
  // Addresses that belong to our own chain have no page on a Solana explorer, so only
  // mainnet addresses are linked out.
  solanaExplorer: url('SOLANA_EXPLORER_URL', 'https://solscan.io'),
  provesPerMinute: Number(env('PROVES_PER_MINUTE', '6')),
  readsPerMinute: Number(env('READS_PER_MINUTE', '240')),
  pagesPerMinute: Number(env('PAGES_PER_MINUTE', '240')),
  codename: env('PROJECT_CODENAME', 'zsol'), // must match the relayer: it is part of the unwrap memo
  // How many trusted proxies sit in front of us. On Railway the address comes from its own header, see visitor.js.
  trustProxy: Number(env('TRUST_PROXY', '1')),
  railway: Boolean(env('RAILWAY_ENVIRONMENT_ID')),
  token: BASE58.test(tokenCa)
    ? {
        ca: tokenCa,
        symbol: env('TOKEN_SYMBOL').replace(/^\$/, ''),
        buyUrl: `https://raydium.io/launchpad/token/?mint=${tokenCa}`,
      }
    : null,
};
