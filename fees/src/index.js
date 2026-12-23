// The fee vault inside the service.
//
//   FEE_PROGRAM_ID and TOKEN_CA    the burn figures can be read
//   KEEPER_KEY as well             the keeper runs. It needs about 0.05 SOL for network fees and nothing else
//   QUOTE_MINT                     what the coin is traded against, ZEC unless set
//   KEEPER_MINUTES                 between two rounds, 5 unless set
//   SOLANA_RPC_URL                 the public node unless set
import { Connection, Keypair, PublicKey } from '@solana/web3.js';
import bs58 from 'bs58';
import { Burns } from './burns.js';
import { quoteFrom } from './quotes.js';
import { Keeper } from './keeper.js';

/** A secret key as base58 or as a JSON list. What was typed never appears in the error. */
export function readKey(text, name) {
  try {
    const bytes = text.trim().startsWith('[') ? Uint8Array.from(JSON.parse(text)) : bs58.decode(text.trim());
    const make = bytes.length === 64 ? 'fromSecretKey' : 'fromSeed'; // the short form is the seed alone
    return Keypair[make](bytes);
  } catch { throw new Error(`${name} cannot be read as a secret key`); }
}

export function feeVault(env = process.env, { rpc, say = console.log } = {}) {
  const idle = { running: false, start() {}, async stop() {}, burns: async () => null };
  const value = (name) => (env[name] ?? '').trim();
  if (!value('FEE_PROGRAM_ID') || !value('TOKEN_CA')) return idle;
  let setting;
  try {
    setting = { vault: new PublicKey(value('FEE_PROGRAM_ID')), coin: new PublicKey(value('TOKEN_CA')), quote: quoteFrom(value('QUOTE_MINT')), gasKey: value('KEEPER_KEY') && readKey(value('KEEPER_KEY'), 'KEEPER_KEY') };
  } catch (e) { say(`fee vault  not started, ${e.message}`); return idle; }
  setting.rpc = rpc ?? new Connection(value('SOLANA_RPC_URL') || 'https://api.mainnet-beta.solana.com', 'confirmed');

  const figures = new Burns(setting), readable = { ...idle, burns: () => figures.read() };
  if (!setting.gasKey) return readable;

  const keeper = new Keeper({ ...setting, say }), gap = (Number(value('KEEPER_MINUTES')) || 5) * 60_000;
  let next, current, over = false;
  const go = async () => {
    current = keeper.round().catch((e) => say(`fee vault  this round failed, ${e.message}`));
    await current;
    if (!over) next = setTimeout(go, gap).unref();
  };
  return { ...readable, running: true, keeper,
    start() { say(`fee vault  keeper ${setting.gasKey.publicKey.toBase58()} is on`); go(); },
    async stop() { over = true; clearTimeout(next); await current; } };
}
