// Every number of the mining programme lives here. Each can be set from the environment under the name beside it.
import path from 'node:path';
import { config as site } from '../../web/src/config.js';

const env = (k, d = '') => (process.env[k] || '').trim() || d;
const num = (k, d) => { const v = Number(env(k, String(d))); if (!Number.isFinite(v) || v < 0) throw new Error(`${k} must be a number of zero or more`); return v; };
const dir = path.join(site.repoRoot, 'mining');

export const config = {
  name: site.name,
  codename: site.codename,
  tick: `${site.codename}-20`,

  // Rewards. The locks on Solana decide what can be paid. These numbers say what the locks must look like.
  supply: num('MINING_SUPPLY', 1_000_000_000),
  share: num('MINING_SHARE', 0.2), // of the supply. 0.1 makes it 10 percent
  days: num('MINING_DAYS', 182), // days over which the share is released, in equal periods
  periods: env('MINING_PERIODS', '4,2,1').split(',').map(Number), // weight of each period: 4/7, 2/7, 1/7. One lock for each
  accountShare: num('MINING_ACCOUNT_SHARE', 0.05), // most that one account can take of a day's release
  testsPerDay: num('MINING_TESTS_PER_DAY', 30), // accepted tests per account per day
  minClaim: num('MINING_MIN_CLAIM', 1), // whole tokens

  // Difficulty. An epoch ends when that many inscriptions exist. `rank` is how deep a test must reach, see rules.js.
  epochs: [
    { until: num('MINING_EPOCH_1', 5_000), rank: 1, text: 'Any consensus rule beyond decoding' },
    { until: num('MINING_EPOCH_2', 15_000), rank: 2, text: 'A payment rule or deeper' },
    { until: num('MINING_EPOCH_3', 35_000), rank: 3, text: 'A spending rule or the proof itself' },
    { until: Infinity, rank: 4, combined: 3, text: 'The proof itself, or a spending rule reached by a compound attack' },
  ],

  // Limits against floods and invented accounts.
  attemptsPerMinute: num('MINING_ATTEMPTS_PER_MINUTE', 12), // per account
  callsPerMinute: num('MINING_CALLS_PER_MINUTE', 600), // per address of the caller. AI services share addresses, so this is wide
  walletsPerIpPerDay: num('MINING_WALLETS_PER_IP_PER_DAY', 3),
  challengeMinutes: 30,
  sessionDays: 7,

  // The test process.
  verifier: env('MINING_VERIFIER', path.join(dir, 'verifier/target/release/mining-verifier')),
  testSeconds: num('MINING_TEST_SECONDS', 15),
  startSeconds: num('MINING_START_SECONDS', 180),
  memoryMb: num('MINING_MEMORY_MB', 4096),
  queue: num('MINING_QUEUE', 40),
  reference: path.join(dir, 'reference'),
  data: env('MINING_DATA_DIR', path.join(dir, 'data')),
  daemonUrl: site.daemonUrl,

  // Storage. Mongo when MONGODB_URI is set, files in MINING_DATA_DIR otherwise.
  mongoUri: env('MONGODB_URI'),
  mongoDb: env('MONGODB_DB'),

  // Our own chain, for the memo of each inscription.
  nodeRpcUrl: site.nodeRpcUrl,

  // Payout on Solana. Nothing is allocated or sent until all three are set and the locks on chain agree with them.
  tokenCa: site.token?.ca || '',
  symbol: site.token?.symbol || '',
  locks: env('MINING_LOCK_ADDRESS').split(',').map((s) => s.trim()).filter(Boolean), // one for each period, separated by commas
  rewardKey: env('MINING_REWARD_KEY'), // private key of the reward wallet, base58 or a JSON list. Never logged
  solanaRpcUrl: site.solanaRpcUrl,
  explorer: site.solanaExplorer,

  // Sign in with X. Off without a client id; people then sign in with a wallet alone.
  xClientId: env('X_CLIENT_ID'),
  xClientSecret: env('X_CLIENT_SECRET'),
  xAuthorizeUrl: env('X_AUTHORIZE_URL', 'https://x.com/i/oauth2/authorize'),
  xApiUrl: env('X_API_URL', 'https://api.x.com'),

  siteUrl: site.siteUrl,
  alertUrl: env('MINING_ALERT_URL'), // optional: gets a POST when a changed block is accepted
  reviewed: env('MINING_REVIEWED'), // id of a finding that a person has reviewed. Opens the queue again
};

export const epochAt = (n) => { const i = config.epochs.findIndex((e) => n < e.until); return { index: i + 1, from: i ? config.epochs[i - 1].until : 0, ...config.epochs[i] }; };
