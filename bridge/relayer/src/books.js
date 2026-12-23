// The bridge's accounts, computed only from the two program accounts at finalized commitment.
// Nothing here comes from the relayer or its database, so attestors and anybody else can repeat it.
import { configAddress, decodeConfig, vaultAddress } from './program.js';

export async function readBridge(chain, program) {
  const [c, v] = await Promise.all([chain.account(configAddress(program)), chain.account(vaultAddress(program))]);
  if (!c || c.owner !== String(program) || !v || v.owner !== String(program)) throw new Error('waiting: bridge program is not initialised');
  const config = decodeConfig(c.data);
  // The base was fixed at init, so a later change of the rent rate cannot shift the books.
  return { config, balance: v.lamports - config.base };
}

/** mainnet and chain are { rpc, program }. */
export async function readBooks(mainnet, chain) {
  for (let i = 0; i < 5; i++) {
    // Our chain is read between two identical reads of mainnet, so all numbers held at one moment.
    const m = await readBridge(mainnet.rpc, mainnet.program);
    const r = await readBridge(chain.rpc, chain.program);
    const again = await readBridge(mainnet.rpc, mainnet.program);
    if (m.balance !== again.balance || m.config.deposited !== again.config.deposited || m.config.released !== again.config.released) continue;
    const deposited = m.config.deposited - m.config.supply;
    const credited = r.config.released;
    // Everything that ever came back to the reserve, whichever way it was sent.
    const returned = r.balance - (r.config.supply - credited);
    const b = {
      mainnet: m.config, reserve: r.config, vaultBalance: m.balance, reserveBalance: r.balance,
      deposited, credited, returned, released: m.config.released, wrapped: credited - returned,
    };
    // More back than credited means coins from elsewhere were sent in. That only adds to the reserve,
    // and anybody can do it with one lamport, so it must not stop anything.
    b.problems = [
      m.config.supply !== 0n && 'the mainnet side was not started empty',
      r.balance < r.config.deposited - credited && 'the reserve holds less than its own books say',
      credited > deposited && 'more was credited than deposited',
      b.released > returned && 'more was released than returned',
      b.wrapped > m.balance && 'the vault holds less than the wrapped supply',
    ].filter(Boolean);
    return b;
  }
  throw new Error('waiting: books are changing');
}

/**
 * May this amount be credited or released on top of what already happened? Throws if not.
 * Attestors run this on their own reads before every signature.
 */
export function assertCovered(b, kind, lamports) {
  if (b.problems.length) throw new Error(`refused: ${b.problems.join('; ')}`);
  if (kind === 'credit') {
    if (b.credited + lamports > b.deposited) throw new Error('refused: more than the finalized deposits');
    // After the credit the vault must still owe enough to pay every wrapped coin.
    if (b.wrapped + lamports > b.deposited - b.released) throw new Error('refused: the vault does not cover this credit');
  } else {
    if (b.released + lamports > b.credited) throw new Error('refused: more than was ever credited');
    if (b.released + lamports > b.returned) throw new Error('refused: more than has come back');
    if (b.wrapped > b.deposited - b.released - lamports) throw new Error('refused: other holders would not be covered');
  }
}
