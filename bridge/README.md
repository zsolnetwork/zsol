# Bridge

Moves SOL between Solana mainnet and our chain. SOL deposited in a vault on mainnet is credited one
for one from a reserve on our chain. Sending it back to the reserve releases it from the vault.

    program/   escrow program (Pinocchio, no_std), deployed on both chains under two different ids
    relayer/   relayer, attestor service, admin tool, reserve report (Node 22, plain JavaScript)

On mainnet the program holds deposits. On our chain it holds the reserve. A credit and a release are
the same instruction, and both need M of N attestor signatures. No key can move the reserve. The two
ids must differ, otherwise a credit signature could be used on mainnet; the code refuses equal ids.

## Who you trust

* **Attestors hold the bridge.** Any M of the N attestor keys can release SOL from the vault, or
  credit coins from the reserve, within the limits. The program counts signatures; it cannot see the
  other chain. If one person runs all of them, the bridge is as safe as that person. Setting
  `BRIDGE_ATTESTOR_KEYS` on the relayer does exactly that and is for local use.
* **Each attestor trusts its own RPC nodes.** One that shares the relayer's node checks nothing.
* **The upgrade authority of each program can replace it**, and with it every rule below. There are
  two: one on mainnet, one on our chain.
* **The validators of our chain.** Whoever controls enough stake decides what is finalized there, and
  so which returns exist.
* **The admin** can pause (which stops withdrawals too), lower limits at once, and propose new
  attestors or higher limits, which apply after the timelock (24 hours at least). A stolen admin key
  can therefore install its own attestors after the timelock unless somebody reacts. The admin cannot
  be changed after init, so use a multisig.
* **Coins on our chain that never came over the bridge** (validators, fee accounts, a faucet,
  inflation) look the same as credited ones. They can be returned, and up to the total ever credited
  they are released ahead of real depositors. The attestors bound this but cannot see it. The
  report counts them as `coinsNotFromBridge`, from the node's `getSupply` call.
* The relayer itself holds no power over the money, only small balances for fees and record rent. It
  can delay. Somebody who bridges tiny amounts many times makes it spend more on rent than they do.
* The bridge uses ed25519 signatures and is not post-quantum. Neither is Solana mainnet.
* SOL sent to the vault outside `Deposit` is stuck there.

## What the program enforces

M distinct attestors (2 <= M <= N <= 8, M a strict majority); one release per id, through a record
account that is never closed; a limit per release and per UTC day (two full days' worth can go out
around midnight); a cap on SOL owed at any time; never more out than came in; the vault always holds
its rent plus everything owed; init only by the upgrade authority, and a reserve starts only if its
coins are already there.

## What every attestor checks before it signs

It reads both chains itself at finalized commitment. The deposit or return must exist, and the
destination, amount and id come from that transaction, never from the relayer. Then, from the two
program accounts:

    credit    credited + amount <= deposited         wrapped + amount <= deposited - released
    release   released + amount <= credited, returned
              wrapped <= deposited - released - amount

where `wrapped = credited - returned`, and `returned` counts every coin that reached the reserve.

## What the relayer guarantees

Credits and releases cannot happen twice, even if the database is lost or two relayers run at once,
because each one creates its record account in the same transaction. Only finalized transactions are
read. A transaction is accepted under one spelling of its name only, checked against the transaction
itself, because our node answers to several. Signed bytes are saved before they are sent. A transaction that cannot be fetched or understood
is set aside, retried and listed in the report; it never holds up the ones behind it.

**Daily share.** Per UTC day, one sending account gets at most 25 percent of the
daily limit (`BRIDGE_USER_DAILY_PERCENT`); the first release of the day always passes. This is a queue
rule of the relayer, not of the program, and somebody with many accounts can get around it by cycling
deposits. While the cap is small, set the daily limit at or near the cap: then it cannot be used up.

A return is the program's own `Deposit` instruction on our chain, or a system transfer to the reserve
followed directly by a memo instruction `<codename>:unwrap:<mainnet address>`. Returns without a
destination, or under 1,000,000 lamports, are held and reported, not released; there is no automatic
refund.

## Requirements on our chain

* The program at BRIDGE_RESERVE_PROGRAM_ID, upgradeable, at genesis.
* The reserve address (`npm run admin -- address --reserve`) funded at genesis with at least the deposit
  cap plus the rent of an empty account, then `admin init ... --reserve` with that supply.
* The SPL memo program is present at genesis.
* **No other spendable coins**: inflation off, no faucet, fee accounts as small as possible.

## Run

    cd relayer && npm ci
    npm run keygen -- /secure/payer.json       # refuses to overwrite
    npm start                                  # settings: ../.env.example
    npm run attestor                           # BRIDGE_MAINNET_RPC BRIDGE_CHAIN_RPC BRIDGE_PROGRAM_ID
                                               # BRIDGE_RESERVE_PROGRAM_ID BRIDGE_ATTESTOR_KEY
    npm run admin                              # init, pause, limits, attestors; dry run unless --send; --reserve for our chain

**What is stored.** A transfer keeps its sender, destination and amount only while it is open, a release until its UTC day is over.
After that its record holds an id and the names of the two transactions. Logs name neither people nor amounts.

Optional: `PROJECT_NAME`, `PROJECT_CODENAME` (zsol; part of the memo and the collection names, must
match on relayer, attestors and web), `BRIDGE_PORT` (8950), `BRIDGE_HOST` (127.0.0.1),
`BRIDGE_POLL_MS` (5000), `BRIDGE_ATTESTOR_PORT` (8951), `MONGO_DB`. Mongo collections are
`<codename>_bridge_deposits`, `_withdrawals`, `_unread`, `_meta`; nothing else is touched.

    GET /reserve           vaultBalance, deposited, credited, returned, released, wrapped, pending, held,
                           backed, fullyBacked, problems, coinsNotFromBridge, unread
    GET /info              program, vault, reserve, memo format, minimum
    GET /transfer/<sig>    progress of one deposit or return
    GET /health

Every amount except `held` is computed from finalized accounts on both chains, never from the relayer's
database, so anybody can repeat it (`relayer/src/books.js`). `backed` means `wrapped <= vaultBalance`,
nothing credited beyond deposits, nothing released beyond returns, and a reserve that holds what its
own books say. `fullyBacked` also covers transfers in progress.

## Build and test

    cd program && ./build.sh                         # needs Docker, gives the same bytes everywhere
    cd relayer && npm test                           # TEST_MONGO_URL adds the MongoDB test
    VALIDATOR=<solana-test-validator> npm run e2e    # CHAIN_VALIDATOR=<our node> SHIELD_CTL=<its tool>

`program/deploy/bridge.so` is sBPF v3. It has had no outside review.
