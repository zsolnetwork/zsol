// Copies what the tests need from mainnet into test/chain: Raydium's programs and a handful of accounts. Only reads.
//   node test/copy-raydium.js        SOLANA_RPC_URL picks another node
import fs from 'node:fs';
import { Connection, PublicKey } from '@solana/web3.js';

const folder = new URL('./chain/', import.meta.url);
const rpc = new Connection(process.env.SOLANA_RPC_URL || 'https://api.mainnet-beta.solana.com', 'confirmed');
const programs = {
  LanMV9sAd7wArD4vJFi2qDdfnVhFxYSUg6eADduJ3uj: 'launch curve',
  CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C: 'pools',
  LockrWmn6K5twhz3y9w1dQERbmgSaRkfnTeTKbpofwE: 'liquidity lock',
  metaqbxxUerdq28cj1RbAWkYQm3ybzjb6a8bt518x1s: 'coin names',
};
const accounts = {
  '6s1xP3hpbAfFoNtUNF8mfHsjr2Bd97JxFJRWLbL6aHuX': 'settings for launches against SOL',
  E2fd24QycuwszEK8WyU8CgtCfp5bUkTMenUthzgShJxA: 'settings for launches against ZEC',
  A7bdiYdS5GjqGFtxf17ppRHtDKPkkRqbKtR27dxvQXaS: 'ZEC on Solana',
  '2LUhdN19zFJU7fUjWyRB5CfHmGSsA32NhL7qHmNj2rnB': 'the 2.31 percent pool tier',
  So11111111111111111111111111111111111111112: 'wrapped SOL',
  DNXgeM9EiiaAbaWvwjHj9fQQLAX5ZsfHyvmYUNRAdNC8: 'takes the fee for a new pool',
  RAYpQbFNq9i3mu6cKpTKKRwwHFDeK5AuZz8xvxUrCgw: "Raydium's wallet that moves full launches",
  '3f7GcQFG397GAaEnv51zR6tsTVihYRydnydDD1cXekxH': 'signer of the lock',
  '7NrevmQXcRTRGsgruwTCwWkn9qwA29rXcMwfenWunHP': 'Raydium account used on the way to the pool',
};
fs.mkdirSync(folder, { recursive: true });
for (const [id, what] of Object.entries(programs)) {
  const [where] = PublicKey.findProgramAddressSync([new PublicKey(id).toBuffer()], new PublicKey('BPFLoaderUpgradeab1e11111111111111111111111'));
  fs.writeFileSync(new URL(`${id}.so`, folder), (await rpc.getAccountInfo(where)).data.subarray(45));
  console.log(id, what);
}
for (const [id, what] of Object.entries(accounts)) {
  const a = await rpc.getAccountInfo(new PublicKey(id));
  fs.writeFileSync(new URL(`${id}.json`, folder), JSON.stringify({ owner: a.owner.toBase58(), lamports: a.lamports, data: a.data.toString('base64') }));
  console.log(id, what);
}
