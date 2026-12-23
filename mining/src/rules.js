// The engine's rule names, how deep each one lies, and what it means in one sentence.
//   0 the bytes are not a block   1 the block does not fit the chain or its own header
//   2 a rule about one payment    3 spending, deposits and the balance of the pool   4 the proof
const T = {
  'block.version': [0, 'The block has the wrong format version'],
  'block.size': [0, 'The block is too large'],
  'block.flag': [0, 'A marker in the block has no meaning'],
  'K1.short': [0, 'A payment ends too early'],
  'K1.canonical': [0, 'A payment is written in a second way'],
  'inputs.disabled': [0, 'Public inputs do not exist here'],
  'K0.link': [1, 'The block does not follow the last block'],
  'K0.anchor': [1, 'The block names a state that is not the current one'],
  'K0.bytes': [1, 'The block is larger than allowed'],
  'K0.stamps': [1, 'The block carries more proofs than allowed'],
  'K0.values': [1, 'The block holds too many marks'],
  'K0.wtx': [1, 'The header does not match the payments'],
  'K0.stamp.digest': [1, 'The header does not match the proof'],
  'K0.stream': [1, 'The header does not match the notes for receivers'],
  'K5.header': [1, 'The header is wrong about the epoch'],
  'block.disabled': [1, 'The block uses a part that is switched off'],
  'block.empty': [1, 'The block holds nothing'],
  'fee.low': [2, 'The fee is below the minimum'],
  'out.count': [2, 'A payment has more than one public payout'],
  'out.small': [2, 'A public payout is too small'],
  'out.reserved': [2, 'A public payout goes to a reserved address'],
  'mints.queue': [3, 'The deposits differ from the ones that were paid in'],
  'K0.distinct': [3, 'The same payment appears twice'],
  'K4.tg0': [3, 'A coin is spent a second time'],
  'K4.tg1': [3, 'A mark was already used'],
  'K4.bw': [3, 'A mark was already used in the epoch before'],
  'K4.cmF': [3, 'A new coin repeats an old one'],
  'K4.mint': [3, 'A deposit repeats an old coin'],
  'K6.pool': [3, 'More SOL would leave than the pool holds'],
  'K6.sum': [3, 'The amounts do not add up'],
  'K7.count': [3, 'The block takes too many deposits'],
  'K7.value': [3, 'A deposit has an amount that is not allowed'],
  'K1.covered': [4, 'Payments come without a proof'],
  'K1.assign': [4, 'Payments are assigned to a proof that is not there'],
  'K1.order': [4, 'The proofs are out of order'],
  'K1.count': [4, 'A proof covers no payment'],
  'K1.object': [4, 'The proof cannot be read for these payments'],
  'K1.seal': [4, 'The proof is of the wrong kind'],
  'K1.check': [4, 'The proof does not hold for these payments'],
  'K2.anchor': [4, 'The proof was made for a state that is too old or not there'],
  'K2.future': [4, 'The proof names a state that does not exist yet'],
};
const GROUPS = [[/^(bytes|state)\./, 0, 'The bytes are not a block'], [/^K1\./, 2, 'A payment has the wrong form'], [/^K3\./, 2, 'A payment is outside its time or chain'], [/^K6\./, 2, 'The amounts of a payment do not balance'], [/^K5\./, 1, 'The block is wrong about the epoch']];
export function rule(name) {
  if (T[name]) return { rank: T[name][0], text: T[name][1] };
  const g = GROUPS.find(([re]) => re.test(name));
  return g ? { rank: g[1], text: g[2] } : { rank: 0, text: 'The block is refused' };
}
export const RANKS = ['The bytes', 'The header', 'The payment', 'Spending and balance', 'The proof'];

// Fields in words, for the board.
const FIELDS = [[/^stamps\[\d+\]\.proof$/, 'Proof bytes'], [/^stamps\[\d+\]\.h$/, 'Age of the proof'], [/^stamps/, 'Proof'], [/^mints/, 'Deposit'], [/outs\[\d+\]\.lamports$/, 'Payout amount'], [/outs\[\d+\]\.dest$/, 'Payout address'], [/outs/, 'Payout'], [/\.fee$/, 'Fee'], [/\.vbal$/, 'Balance'], [/\.x$|\.expiry$|\.lock$/, 'Time limit'], [/\.branch$/, 'Chain name'], [/\.cm_f$/, 'New fee coin'], [/pairs\[\d+\]\.a$/, 'Spend mark'], [/pairs\[\d+\]\.z$/, 'Coin mark'], [/\.l\[\d+\]$/, 'Coin list'], [/slots/, 'Note for the receiver'], [/^header/, 'Header'], [/^assign/, 'Proof assignment'], [/^part/, 'Raw bytes']];
const OPS = { remove: 'removed', swap: 'swapped', copy_tx: 'Payment copied', add_out: 'Payout added', swap_proof: 'Proof from another block', copy_stamp: 'Proof added twice', cut_proof: 'Proof cut short', replay: 'Block sent again' };
export function changeText(op, path) {
  if (['copy_tx', 'add_out', 'swap_proof', 'copy_stamp', 'cut_proof', 'replay'].includes(op)) return OPS[op];
  const f = /^txs\[\d+\]( with .*)?$/.test(path) ? 'Payment' : FIELDS.find(([re]) => re.test(path))?.[1] || 'Block';
  return `${f} ${OPS[op] || 'changed'}`;
}
