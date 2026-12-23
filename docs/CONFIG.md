# Site settings

`npm start` runs with no settings at all. These override the defaults in `web/src/config.js`.

| Name | Default | Meaning |
|-|-|-|
| `PROJECT_NAME` | `ZSOL` | The name shown everywhere on the site |
| `PROJECT_CODENAME` | `zsol` | Part of the memo that unwraps SOL. Must equal the relayer's value |
| `PORT` | `3000` | Port of the site |
| `SITE_URL` | `https://zsol.network` | Public address of the site |
| `X_URL` | `https://x.com/zsolnetwork` | Link to X |
| `DAEMON_URL` | `http://127.0.0.1:8900` | Where `shieldd` listens |
| `NODE_RPC_URL` | `http://127.0.0.1:8899` | RPC of our chain |
| `BRIDGE_URL` | `http://127.0.0.1:8950` | Where the bridge relayer reports |
| `SOLANA_RPC_URL` | public mainnet RPC | Used to send bridge deposits |
| `NODE_ENTRYPOINT` | empty | `host:port` of a public node. When set, the node page shows the join command |
| `NODE_PUBLIC_RPC` | empty | `http://host:port` of a public RPC of our chain. The join command needs it and `NODE_ENTRYPOINT` |
| `SOLANA_EXPLORER_URL` | `https://solscan.io` | Links for mainnet addresses |
| `PROVES_PER_MINUTE` | `6` | Proof requests allowed per visitor per minute |
| `READS_PER_MINUTE` | `240` | Other API calls allowed per visitor per minute |
| `PAGES_PER_MINUTE` | `240` | Pages allowed per visitor per minute |
| `QUOTE_MINT` | ZEC, `A7bdiYdS5GjqGFtxf17ppRHtDKPkkRqbKtR27dxvQXaS` | What the token trades against. The other choice is wrapped SOL. Must be what the fee vault was opened for |
| `KEEPER_MINUTES` | `5` | Minutes between two rounds of the fee vault's keeper |
| `EXTENSION` | empty | A module in this folder with a function `extend(app)`, for routes of your own |
| `TRUST_PROXY` | `1` | How many proxies stand in front of the site. On Railway (`RAILWAY_ENVIRONMENT_ID` is set) the visitor's address is read from `X-Real-IP` instead |

`TOKEN_CA`, `TOKEN_SYMBOL` and `REPO_URL` have no default and are listed in `.env.example`.
The site reads real environment variables. For a local `.env` file, run `node --env-file=.env web/server.js`.

## Mining

All in `mining/src/config.js`. The test process comes built, `mining/verifier/build-wasm.sh` builds it again. `MINING=0` turns mining off.

| Name | Default | Meaning |
|-|-|-|
| `MINING_SUPPLY` | `1000000000` | Whole tokens in existence |
| `MINING_SHARE` | `0.2` | Share of the supply for mining. `0.1` makes it 10 percent |
| `MINING_DAYS` | `182` | Days over which the share is given out, in equal periods |
| `MINING_PERIODS` | `4,2,1` | Weight of each period, one lock for each. 4/7, 2/7, 1/7 means that the emission halves twice |
| `MINING_ACCOUNT_SHARE` | `0.05` | Most that one account can take of a day |
| `MINING_TESTS_PER_DAY` | `30` | Inscriptions per account per day |
| `MINING_EPOCH_1` to `_3` | `5000`, `15000`, `35000` | Inscriptions at which the next epoch starts |
| `MINING_MIN_CLAIM` | `1` | Smallest claim in whole tokens |
| `MINING_ATTEMPTS_PER_MINUTE` | `12` | Tests per account per minute |
| `MINING_CALLS_PER_MINUTE` | `600` | Connector calls per caller address. AI services share addresses |
| `MINING_WALLETS_PER_IP_PER_DAY` | `3` | New addresses per connection per day |
| `MINING_TEST_SECONDS`, `MINING_MEMORY_MB` | `15`, `2048` | Limits of one test |
| `MINING_DATA_DIR` | `mining/data` | Copies of blocks, and storage without Mongo |
| `MONGODB_DB` | from the URI | Database. Collections start with the codename and `_mining_` |
| `MINING_ALERT_URL` | empty | Gets a POST when a changed block is wrongly accepted |
| `MINING_REVIEWED` | empty | Id of a finding that a person has reviewed. Opens mining again |

`MINING_LOCK_ADDRESS` takes three Streamflow contracts, separated by commas, in any order. With the defaults they are

| Period | Length | Amount |
|-|-|-|
| 1 | 60 days 16 hours | 114,285,714 |
| 2 | 60 days 16 hours | 57,142,857 |
| 3 | 60 days 16 hours | 28,571,429 |

Each must hold `TOKEN_CA`, release to the wallet of `MINING_REWARD_KEY`, release evenly at least once a day, and be closed to cancelling by sender
and recipient. Each starts when the one before it ends, up to an hour early or a day late. Amounts may differ by 1 percent and lengths by 5.
If one lock breaks a rule, all rewards stay off and the log says which lock and why. What the locks have released and handed over is read
from chain before every payment, and their sum is the upper limit. The reward wallet also needs a little SOL for fees and new token accounts.
