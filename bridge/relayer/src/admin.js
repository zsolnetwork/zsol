// Program administration. Signs with BRIDGE_ADMIN_KEY. Acts on the mainnet program, or with --reserve
// on the reserve program on our chain.
// Prints what it would do; add --send to actually send it.
import { Transaction } from '@solana/web3.js';
import { Chain } from './chain.js';
import { parseKey } from './keys.js';
import * as P from './program.js';

const usage = `usage: npm run admin -- <command> [--reserve] [--send]
  show
  address      where the vault (or, with --reserve, the reserve) lives; fund the reserve there at genesis
  init <admin address> <timelock seconds> <per tx> <per day> <cap> <supply> <threshold> <attestor,attestor,...>
       supply is 0 on mainnet, and the coins already in the reserve on our chain;
       signed by the program's upgrade authority; amounts are lamports
  pause <none|deposits|releases|all>
  limits <per tx> <per day> <cap>        lower now, higher after the timelock
  apply-limits
  propose-attestors <threshold> <attestor,attestor,...>
  apply-attestors
  cancel <attestors|limits|all>`;
const send = process.argv.includes('--send');
const onReserve = process.argv.includes('--reserve');
const [cmd, ...a] = process.argv.slice(2).filter((x) => x !== '--send' && x !== '--reserve');
const env = process.env, p = onReserve ? env.BRIDGE_RESERVE_PROGRAM_ID : env.BRIDGE_PROGRAM_ID;
const rpc = onReserve ? env.BRIDGE_CHAIN_RPC : env.BRIDGE_MAINNET_RPC;
const pick = (o, k) => { if (!(k in o)) throw new Error(usage); return o[k]; };
const limits = ([perTx, perDay, cap]) => ({ perTx: BigInt(perTx), perDay: BigInt(perDay), cap: BigInt(cap) });

const build = {
  init: (me) => P.initIx(p, { authority: me, admin: a[0], timelock: BigInt(a[1]), limits: limits(a.slice(2, 5)), supply: BigInt(a[5]), threshold: Number(a[6]), attestors: a[7].split(',') }),
  pause: (me) => P.pauseIx(p, me, pick({ none: 0, deposits: 1, releases: 2, all: 3 }, a[0])),
  limits: (me) => P.setLimitsIx(p, me, limits(a)),
  'apply-limits': () => P.applyLimitsIx(p),
  'propose-attestors': (me) => P.proposeAttestorsIx(p, me, Number(a[0]), a[1].split(',')),
  'apply-attestors': () => P.applyAttestorsIx(p),
  cancel: (me) => P.cancelIx(p, me, pick({ attestors: 1, limits: 2, all: 3 }, a[0])),
};

try {
  if (!cmd || (!['show', 'address'].includes(cmd) && !build[cmd])) throw new Error(usage);
  if (!p || (!rpc && cmd !== 'address')) throw new Error(`the ${onReserve ? 'BRIDGE_RESERVE_PROGRAM_ID and BRIDGE_CHAIN_RPC' : 'BRIDGE_PROGRAM_ID and BRIDGE_MAINNET_RPC'} settings are required`);
  const chain = new Chain(rpc);
  const show = async () => {
    const acc = await chain.account(P.configAddress(p));
    console.log(acc ? JSON.stringify(P.decodeConfig(acc.data), (_, v) => (typeof v === 'bigint' ? String(v) : v), 2) : 'not initialised');
  };
  if (cmd === 'address') console.log(P.vaultAddress(p).toBase58());
  else if (cmd === 'show') await show();
  else {
    if (!env.BRIDGE_ADMIN_KEY) throw new Error('BRIDGE_ADMIN_KEY is required');
    const me = parseKey(env.BRIDGE_ADMIN_KEY, 'BRIDGE_ADMIN_KEY');
    const { blockhash, lastValidBlockHeight } = await chain.blockhash();
    const tx = new Transaction({ feePayer: me.publicKey, recentBlockhash: blockhash }).add(build[cmd](me.publicKey));
    tx.sign(me);
    const raw = tx.serialize();
    const sim = (await chain.call('simulateTransaction', [raw.toString('base64'), { encoding: 'base64' }])).value;
    const code = sim.err?.InstructionError?.[1]?.Custom;
    console.log(`${cmd} signed by ${me.publicKey.toBase58()}: ${sim.err ? `would fail, ${P.ERRORS[code] ?? JSON.stringify(sim.err)}` : 'would succeed'}`);
    if (sim.err) process.exitCode = 1;
    else if (!send) console.log('not sent, add --send');
    else {
      const sig = await chain.send(raw);
      console.log(`sent ${sig}`);
      for (;;) {
        const s = await chain.status(sig);
        if (s?.err) throw new Error(`failed: ${JSON.stringify(s.err)}`);
        if (s?.finalized) break;
        if (!s && await chain.blockHeight() > lastValidBlockHeight) throw new Error('expired without landing, run it again');
        await new Promise((r) => setTimeout(r, 1000));
      }
      await show();
    }
  }
} catch (e) { console.error(e.message); process.exitCode = 1; }
