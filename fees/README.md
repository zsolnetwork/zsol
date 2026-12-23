# Fee vault

The coin trades against ZEC on Raydium. That earns fees in ZEC and in the coin itself. Both go to a Solana program, and the program
leaves little room for anybody to decide what happens to them.

**ZEC** waits in the vault until the custodian withdraws it, as ZEC. No other address can, and it only goes to an account
of the custodian. None of it is ever used to buy or burn anything.
**Coins** are burned. The program has no instruction that moves them anywhere.

The vault is an address of the program without a private key. At Raydium it is entered as the owner of the launch
platform, as the creator of the pool, and as the holder of the fee position in the locked liquidity.

| Op | Name | Signer | Effect |
|---|---|---|---|
| 10 | Open | the upgrade authority | Once. Fixes the custodian and creates the launch platform in the vault's name |
| 11 | Register | the launch wallet or the custodian | Once. Names the coin, which must have been launched on this platform with the vault as creator |
| 12 | Collect | nobody | Signs one of three Raydium calls, if it pays into the vault's own accounts |
| 14 | Burn | nobody | Burns all coins in the vault and counts them |
| 15 | Withdraw | the custodian | Moves ZEC to an account of the custodian. The same for wrapped SOL, which comes in when a stranger launches a coin against SOL on this platform |

"Nobody" means that anybody may send it: the keeper in `src/keeper.js` does so every few minutes.

The ledger account (seed `ledger`, 160 bytes, layout in `program/src/ledger.rs`) shows withdrawals and burned coins. What
is held is the balance of the vault's ZEC account. Every burn names the address with the seed `furnace`, so the history of that address lists them all.

## Trust

* Whoever holds the upgrade authority can replace the program. It should be with the custodian.
* Raydium can change its own programs. After each Collect the vault checks that its ZEC has not become less and that
  nobody was given a right over that account. It does not check other tokens.
* ZEC on Solana is a bridged token. Its mint authority belongs to the bridge. It has no freeze authority.
* The SOL in the vault, 0.015, pays the deposits of its accounts and stays there.
* If the custodian's key is lost, only an upgrade can reach the ZEC.

## Use

```js
import { feeVault } from './fees/src/index.js';
const fees = feeVault();     // reads FEE_PROGRAM_ID, TOKEN_CA, KEEPER_KEY, QUOTE_MINT
fees.start();                // idle unless all three are set
await fees.burns();          // { vault, program, ours, burned, burns, quote: { symbol, decimals, income, held }, latest } or null
await fees.stop();
```

Amounts are strings in the smallest unit, for ZEC a hundred millionth. `QUOTE_MINT` is ZEC unless set, the choices are in
`src/quotes.js`. It has to be what the vault was opened for. All of it is read from finalized blocks. The keeper tries a
transaction before sending it, leaves dust alone, and cannot send a withdrawal.

## Build and test

    npm ci
    npm run chain        copies Raydium's programs and settings from mainnet, only reads
    npm test             the coin's whole life, and every attack we could think of
    npm run split        where the fee goes after bonding
    VALIDATOR=<solana-test-validator> npm run node      the keeper over real RPC

`program/build.sh` needs Docker and arrives at the same bytes everywhere, `solana-verify build --library-name zsol_fee_vault
--arch v3` in `program/` does the same. The program has had no outside review.
