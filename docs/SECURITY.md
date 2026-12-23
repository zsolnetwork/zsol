# Security

What you trust when you use this, and what is known to be weak. Read it before you move money.

## Trust points

**The bridge attestors.** SOL on mainnet is released by M of N attestor signatures. If M of them collude or
lose their keys, they can release SOL from the vault, up to the limit per transfer and per day. The program
on mainnet cannot see our chain. Whoever holds that program's upgrade authority can replace it, and with it
every rule. The live number of attestors and the limits are on the bridge page.
The project holds all the attestor keys at the start, on separate machines, so the vault is only as safe as the project.

There are two copies of the bridge program, one on each chain, and so two upgrade authorities. Each attestor has to run its own
nodes for both chains, because it signs only what it can read there itself. A pause of the bridge stops deposits and withdrawals.
Our chain starts with a small number of coins that never came over the bridge, needed to run it. Their addresses are in
`shared/unbacked.json`. If they were returned, SOL of depositors would pay for them, so the operator covers that amount in the vault.

**The prover sees payments.** Making a proof needs a fast processor, so by default our machine does it. The
browser sends it the wallet key with every balance check and payment, and it keeps recently used wallets in
memory so that it can answer quickly. It can read your balance, the receiver, the amount and the memo, and
it could spend from the wallet. The public chain sees none of that. The site and the prover are
written not to log keys or write them to disk, but you cannot check what runs on our machine. To avoid this, build
`shield-cli` from `pool/` and prove on your own.

**The operator of the chain.** The network starts with one block producer. Other nodes can join and check every block for themselves. A set of them with enough stake can stop the
chain or censor. They cannot make a false private payment pass on a validator that you run yourself.

**The fee program.** The token trades against ZEC. Its trading fees in ZEC stay in a program on Solana until one named wallet pulls them,
as ZEC. Fees that arrive in the token can only be burned. Whoever holds that program's upgrade authority can replace it.

**ZEC on Solana.** It is a bridged token with a mint authority. Whoever runs that bridge can create more of it. It has no freeze authority.

**The pool admin.** The admin can pause deposits and private blocks, and change the caps. The admin cannot
pause Claim and has no way to withdraw from the pool.

## What is and is not post quantum

Private payments use hashes and a lattice KEM. No elliptic curve protects them. These parts are **not** post
quantum:

- Solana mainnet, and so the bridge vault and the attestor signatures
- validator votes and block production on our chain
- ordinary Ed25519 accounts on our chain, including the public account in the web wallet

A quantum attacker could therefore take SOL from the bridge or disturb consensus even though the payment
proofs hold.

## What the proofs assume

- A proof verifies other proofs inside itself. That this recursion is sound is an assumption, as in most
  systems of this kind. It is not a theorem.
- Keyed BLAKE3 is treated as a random oracle.
- The note proves privacy of single proofs under stated conditions. Privacy of the whole system is a sketch.
- Lean proofs in the note concern models of parts of its designs. They do not cover this code or this chain.
- For a very large number of payments the note's own bound against quantum attackers is about 58 bits. A bound
  is not an attack, but it is below the usual target.

## Privacy limits

**On the chain.** Shield and unshield amounts and accounts are public. Matching amounts or close timing can link them. A small
number of users makes everyone easier to guess. Everyone sees the time and the fee of a private payment.

**Your private address.** It contains the same owner key as your deposits. Whoever has your address can recognise your shields on
the chain, with their amounts and the public account they came from. Payments you receive or send do not show it.

**What reaches the site.** Every request brings the network address of the visitor. It is held in memory for a minute, or for the
running day when a new address signs in to mine, to apply limits. It is never written down or passed on by this code. Railway, which
hosts the site, keeps its own access log with address, path and time. The paths include `/tx/<id>`, `/block/<height>` and
`/mine?wallet=<address>`.

| Request | What we could learn from it |
|-|-|
| `getBalance` through `/api/rpc` | The public account of the visitor, and so its bridge deposits and shields on the chain |
| `sendTransaction` through `/api/rpc` | Who shields or sends SOL home. The transaction is public, the network address behind it is not |
| `/api/v1/submit` | Which private payment came from which network address. Not the sender, receiver, amount or memo |
| `/tx/<id>` | Which payment somebody looks at. Often it is their own |
| `/api/solana` | A recent blockhash. Bridge deposits pass here only if the Solana wallet cannot send by itself |
| `/api/mining/*`, `/mcp` | The Solana address that mines, and the name of the AI app |

Someone who runs this site could join a shield, a payment and an unshield that come from one network address. A VPN, or your own node, avoids that.

**What is stored.** The bridge relayer: transfers that are open, with sender, destination and amount, all public on chain. When one
is done only its id and two transaction names remain. A release keeps its details until its UTC day is over, for the daily share.
Mining: Solana address, inscriptions with their time and AI app, claims, a hash of each session, and the X account number of
people who signed in with X, because one X account may mine to one address only. X sees that you signed in here.

## State of the code

This is research code. It has had no outside review. It is not constant time, so someone who can measure the
prover closely may learn secrets from it. The engine needs AVX-512 and has been tested only on such machines.
Deposits are capped for these reasons, per transfer and in total. Do not put in more than you can lose.
