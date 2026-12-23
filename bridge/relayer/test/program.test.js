// Attacks against the compiled escrow program, run in an in-process Solana VM.
import test from 'node:test';
import assert from 'node:assert/strict';
import { bridge, Vm, P, SOL, DAY, START, LIMITS, Keypair, PublicKey, SystemProgram } from './helpers.js';

const fails = (r, error) => { assert.equal(r.ok, false, 'expected a failure'); assert.equal(r.error, error, r.logs.join('\n')); };
const works = (r) => { assert.ok(r.ok, `${r.error}\n${r.logs?.join('\n')}`); return r; };
const funded = (o) => { const b = bridge(o); for (let i = 0; i < 4; i++) works(b.deposit(20n * SOL)); return b; };
const swap = (i, k) => (ix) => { ix.keys[i] = { ...ix.keys[i], pubkey: new PublicKey(k) }; };
const books = (b) => { const c = b.config(); return { vault: b.vm.balance(b.vault), deposited: c.deposited, released: c.released, day: c.dayReleased }; };
const unchanged = (b, fn) => { const before = books(b); fn(); assert.deepEqual(books(b), before); };

test('deposit and release move exactly the stated lamports', () => {
  const b = bridge();
  const rent = b.vm.balance(b.vault);
  works(b.deposit(5n * SOL));
  assert.equal(b.vm.balance(b.vault), rent + 5n * SOL);
  const r = works(b.release({ lamports: 2n * SOL }));
  assert.equal(b.vm.balance(r.dest), 2n * SOL);
  assert.equal(b.vm.balance(b.vault), rent + 3n * SOL);
  const rec = P.decodeRecord(b.vm.account(P.recordAddress(b.program, r.id)).data);
  assert.equal(rec.dest, r.dest.toBase58());
  assert.equal(rec.lamports, 2n * SOL);
});

test('replayed withdrawal id is refused, also with another amount, destination or attestor pair', () => {
  const b = funded();
  const { id, dest } = works(b.release());
  unchanged(b, () => {
    fails(b.release({ id, dest }), 'AlreadyReleased');
    fails(b.release({ id, lamports: 3n * SOL }), 'AlreadyReleased');
    fails(b.release({ id, dest, by: b.attestors.slice(1) }), 'AlreadyReleased');
    b.vm.setTime(START + 5n * DAY);
    fails(b.release({ id, dest }), 'AlreadyReleased');
  });
});

test('a record at a non canonical bump cannot be used to replay an id', () => {
  const b = funded();
  const { id } = works(b.release());
  const [, bump] = PublicKey.findProgramAddressSync([Buffer.from('w'), id], new PublicKey(b.program));
  let tried = 0;
  for (let n = bump - 1; n >= 0 && tried < 3; n--) {
    let other; try { other = PublicKey.createProgramAddressSync([Buffer.from('w'), id, Buffer.from([n])], new PublicKey(b.program)); } catch { continue; }
    tried++;
    fails(b.release({ id, edit: swap(3, other) }), 'BadAccount');
  }
  assert.equal(tried, 3);
});

test('two releases of one id inside one transaction fail together', () => {
  const b = funded();
  const id = Buffer.alloc(32, 7), dest = Keypair.generate().publicKey, by = b.attestors.slice(0, 2);
  const ix = () => P.releaseIx(b.program, { payer: b.payer.publicKey, id, dest, lamports: SOL, attestors: by.map((a) => a.publicKey) });
  unchanged(b, () => fails(b.vm.send([ix(), ix()], [b.payer, ...by]), 'AlreadyReleased'));
  assert.equal(b.vm.balance(dest), 0n);
});

test('wrong vault', () => {
  const b = funded(), other = funded();
  const mine = b.vm.wallet();
  unchanged(b, () => {
    fails(b.release({ edit: swap(2, mine.publicKey) }), 'BadAccount');
    fails(b.release({ edit: swap(2, P.configAddress(b.program)) }), 'BadAccount');
    fails(b.release({ edit: swap(2, P.vaultAddress(other.program)) }), 'BadAccount');
    const ix = P.depositIx(b.program, { depositor: b.user.publicKey, lamports: SOL, dest: mine.publicKey });
    swap(2, mine.publicKey)(ix);
    fails(b.vm.send(ix, [b.user]), 'BadAccount');
  });
});

test('forged config with the attacker as every attestor', () => {
  const b = funded();
  const evil = [Keypair.generate(), Keypair.generate()];
  const data = Buffer.from(b.vm.account(P.configAddress(b.program)).data);
  data[187] = 2; evil.forEach((k, i) => k.publicKey.toBuffer().copy(data, 188 + 32 * i));
  const fake = Keypair.generate().publicKey;
  b.vm.set(fake, { lamports: 10n * SOL, owner: SystemProgram.programId, data });
  unchanged(b, () => fails(b.release({ by: evil, edit: swap(1, fake) }), 'BadAccount'));
  // A withdrawal record is owned by the program too, and must not pass for a config or a vault.
  const { id } = works(b.release());
  fails(b.release({ edit: swap(1, P.recordAddress(b.program, id)) }), 'BadAccount');
  fails(b.release({ edit: swap(2, P.recordAddress(b.program, id)) }), 'BadAccount');
});

test('fake attestor', () => {
  const b = funded();
  unchanged(b, () => {
    fails(b.release({ by: [b.attestors[0], Keypair.generate()] }), 'NotAnAttestor');
    fails(b.release({ by: [Keypair.generate(), Keypair.generate()] }), 'NotAnAttestor');
    fails(b.release({ by: [b.admin, b.authority] }), 'NotAnAttestor');
  });
});

test('below threshold, and one attestor listed twice counts once', () => {
  const b = funded();
  const [a] = b.attestors;
  unchanged(b, () => {
    fails(b.release({ by: [] }), 'BelowThreshold');
    fails(b.release({ by: [a] }), 'BelowThreshold');
    fails(b.release({ by: [a, a] }), 'BelowThreshold');
    fails(b.release({ by: [a, a, a, a, a, a] }), 'BelowThreshold');
  });
});

test('an attestor named without a signature does not count', () => {
  const b = funded();
  unchanged(b, () => fails(b.release({ edit: (ix) => { ix.keys[7].isSigner = false; } }), 'MissingSignature'));
});

test('limit for one release', () => {
  const b = funded();
  unchanged(b, () => fails(b.release({ lamports: 10n * SOL + 1n }), 'OverTxLimit'));
  works(b.release({ lamports: 10n * SOL }));
});

test('daily limit and rollover', () => {
  const b = funded();
  const day0 = (START / DAY) * DAY;
  b.vm.setTime(day0 + DAY - 1n);
  works(b.release({ lamports: 10n * SOL }));
  works(b.release({ lamports: 10n * SOL }));
  fails(b.release({ lamports: 5n * SOL + 1n }), 'OverDayLimit');
  works(b.release({ lamports: 5n * SOL }));
  fails(b.release({ lamports: 1_000_000n }), 'OverDayLimit');
  b.vm.setTime(day0 + DAY);
  works(b.release({ lamports: 10n * SOL }));
  assert.equal(b.config().dayReleased, 10n * SOL);
  // The clock going back must not open a new allowance.
  b.vm.setTime(day0 + 5n);
  works(b.release({ lamports: 10n * SOL }));
  fails(b.release({ lamports: 6n * SOL }), 'OverDayLimit');
});

test('overflow in amounts', () => {
  const max = 2n ** 64n - 1n;
  const b = funded({ limits: { perTx: max, perDay: max, cap: max } });
  unchanged(b, () => {
    fails(b.release({ lamports: max }), 'ExceedsDeposits');
    works(b.vm.send(P.cancelIx(b.program, b.admin.publicKey, 0), [b.admin]));
    fails(b.deposit(max), 'Overflow');
  });
  works(b.release({ lamports: SOL }));
  unchanged(b, () => fails(b.release({ lamports: max }), 'Overflow'));
});

test('cannot release more than is owed, even if someone donated to the vault', () => {
  const b = bridge();
  works(b.deposit(SOL));
  works(b.vm.send(SystemProgram.transfer({ fromPubkey: b.user.publicKey, toPubkey: b.vault, lamports: 5n * SOL }), [b.user]));
  unchanged(b, () => fails(b.release({ lamports: SOL + 1n }), 'ExceedsDeposits'));
  works(b.release({ lamports: SOL }));
  fails(b.release({ lamports: 1n }), 'ExceedsDeposits');
  fails(b.release({ lamports: 0n }), 'BelowMinimum');
});

test('vault keeps its rent after every depositor has left', () => {
  const b = bridge();
  const rent = b.vm.balance(b.vault);
  works(b.deposit(3n * SOL));
  works(b.release({ lamports: 3n * SOL }));
  assert.equal(b.vm.balance(b.vault), rent);
  works(b.deposit(SOL));
});

test('a vault short of what it owes refuses to pay', () => {
  const b = funded();
  const v = b.vm.account(b.vault);
  b.vm.set(b.vault, { ...v, lamports: v.lamports - 1n });
  fails(b.release(), 'VaultShort');
});

test('rent drain: records are paid by the payer, never by the vault or destination', () => {
  const b = funded();
  const vault = b.vm.balance(b.vault), payer = b.vm.balance(b.payer);
  const r = works(b.release({ lamports: SOL }));
  assert.equal(b.vm.balance(b.vault), vault - SOL);
  assert.equal(b.vm.balance(r.dest), SOL);
  assert.equal(payer - b.vm.balance(b.payer), b.vm.balance(P.recordAddress(b.program, r.id)) + 15_000n);
});

test('dust sent ahead to a record address cannot block the withdrawal', () => {
  const b = funded();
  for (const dust of [900_000n, 5n * SOL]) {
    const id = Keypair.generate().publicKey.toBuffer();
    works(b.vm.send(SystemProgram.transfer({ fromPubkey: b.user.publicKey, toPubkey: P.recordAddress(b.program, id), lamports: dust }), [b.user]));
    works(b.release({ id }));
    fails(b.release({ id }), 'AlreadyReleased');
  }
});

test('program accounts cannot be the destination', () => {
  const b = funded();
  const id = Buffer.alloc(32, 9);
  const first = works(b.release());
  unchanged(b, () => {
    fails(b.release({ dest: b.vault }), 'BadAccount');
    fails(b.release({ dest: P.configAddress(b.program) }), 'BadAccount');
    fails(b.release({ id, dest: P.recordAddress(b.program, id) }), 'BadAccount');
    fails(b.release({ dest: P.recordAddress(b.program, first.id) }), 'BadAccount');
  });
});

test('payer may also be the destination', () => {
  const b = funded();
  const before = b.vm.balance(b.payer);
  const r = works(b.release({ dest: b.payer.publicKey, lamports: SOL }));
  assert.equal(b.vm.balance(b.payer), before + SOL - 15_000n - b.vm.balance(P.recordAddress(b.program, r.id)));
});

test('a substituted system program cannot fake a deposit', () => {
  const b = bridge();
  const ix = P.depositIx(b.program, { depositor: b.user.publicKey, lamports: SOL, dest: b.user.publicKey });
  swap(3, b.program)(ix);
  unchanged(b, () => assert.equal(b.vm.send(ix, [b.user]).ok, false));
  // Deposit from an account that did not sign.
  const ix2 = P.depositIx(b.program, { depositor: b.admin.publicKey, lamports: SOL, dest: b.user.publicKey });
  ix2.keys[0].isSigner = false;
  unchanged(b, () => fails(b.vm.send(ix2, [b.user]), 'MissingSignature'));
});

test('pause covers deposits and releases separately, only the admin can set it', () => {
  const b = funded();
  const pause = (k, f) => b.vm.send(P.pauseIx(b.program, k.publicKey, f), [k]);
  fails(pause(b.user, 3), 'NotAdmin');
  fails(pause(b.vm.fund(b.attestors[0]), 3), 'NotAdmin');
  works(pause(b.admin, 2));
  fails(b.release(), 'Paused'); works(b.deposit(SOL));
  works(pause(b.admin, 1));
  fails(b.deposit(SOL), 'Paused'); works(b.release());
  works(pause(b.admin, 3));
  fails(b.deposit(SOL), 'Paused'); fails(b.release(), 'Paused');
  fails(pause(b.admin, 4), 'BadData');
  works(pause(b.admin, 0));
  works(b.deposit(SOL)); works(b.release());
  const ix = P.pauseIx(b.program, b.admin.publicKey, 0); ix.keys[0].isSigner = false;
  fails(b.vm.send(ix, [b.user]), 'MissingSignature');
});

test('deposit cap counts what is owed now, minimum and zero destination are enforced', () => {
  const b = bridge();
  for (let i = 0; i < 5; i++) works(b.deposit(20n * SOL));
  fails(b.deposit(1_000_000n), 'OverDepositCap');
  works(b.release({ lamports: 4n * SOL }));
  fails(b.deposit(4n * SOL + 1n), 'OverDepositCap');
  works(b.deposit(4n * SOL));
  const c = bridge();
  fails(c.deposit(999_999n), 'BelowMinimum');
  fails(c.deposit(SOL, PublicKey.default), 'BadData');
  works(c.deposit(1_000_000n));
});

test('attestor rotation waits for the timelock, then old keys stop working', () => {
  const b = funded();
  const next = Array.from({ length: 5 }, () => Keypair.generate());
  const propose = (k) => b.vm.send(P.proposeAttestorsIx(b.program, k.publicKey, 3, next.map((a) => a.publicKey)), [k]);
  const apply = () => b.vm.send(P.applyAttestorsIx(b.program), [b.user]);
  fails(apply(), 'NothingPending');
  fails(propose(b.user), 'NotAdmin');
  works(propose(b.admin));
  fails(apply(), 'TimelockActive');
  b.vm.setTime(START + DAY - 1n);
  fails(apply(), 'TimelockActive');
  fails(b.release({ by: next.slice(0, 3) }), 'NotAnAttestor');
  works(b.release());
  b.vm.setTime(START + DAY);
  works(apply());
  fails(apply(), 'NothingPending');
  fails(b.release(), 'NotAnAttestor');
  fails(b.release({ by: next.slice(0, 2) }), 'BelowThreshold');
  works(b.release({ by: next.slice(0, 3) }));
  assert.equal(b.config().setVersion, 2n);
});

test('a second proposal restarts the clock, and a cancelled one never applies', () => {
  const b = funded();
  const set = () => P.proposeAttestorsIx(b.program, b.admin.publicKey, 2, [1, 2, 3].map(() => Keypair.generate().publicKey));
  const apply = () => b.vm.send(P.applyAttestorsIx(b.program), [b.user]);
  works(b.vm.send(set(), [b.admin]));
  b.vm.setTime(START + DAY - 10n);
  works(b.vm.send(set(), [b.admin]));
  b.vm.setTime(START + DAY + 10n);
  fails(apply(), 'TimelockActive');
  fails(b.vm.send(P.cancelIx(b.program, b.user.publicKey, 1), [b.user]), 'NotAdmin');
  works(b.vm.send(P.cancelIx(b.program, b.admin.publicKey, 1), [b.admin]));
  b.vm.setTime(START + 9n * DAY);
  fails(apply(), 'NothingPending');
});

test('bad attestor sets are refused at init and at rotation', () => {
  const k = () => Keypair.generate().publicKey;
  const x = k();
  const bad = [[1, [k()]], [1, [k(), k()]], [2, [x, x]], [2, [x, k(), x]], [2, [k(), PublicKey.default]],
    [3, [k(), k()]], [2, [k(), k(), k(), k()]], [5, Array.from({ length: 9 }, k)], [0, []]];
  const a = bridge({ init: false }), b = bridge();
  for (const [m, keys] of bad) {
    fails(a.vm.send(a.initIx({ threshold: m, attestors: keys }), [a.authority]), 'BadAttestorSet');
    fails(b.vm.send(P.proposeAttestorsIx(b.program, b.admin.publicKey, m, keys), [b.admin]), 'BadAttestorSet');
  }
});

test('limits drop at once but rise only after the timelock', () => {
  const b = funded();
  const set = (l, k = b.admin) => b.vm.send(P.setLimitsIx(b.program, k.publicKey, { ...LIMITS, ...l }), [k]);
  const apply = () => b.vm.send(P.applyLimitsIx(b.program), [b.user]);
  fails(set({ perTx: 1n }, b.user), 'NotAdmin');
  fails(set({ perTx: 0n }), 'BadLimits');
  fails(set({ perTx: 26n * SOL }), 'BadLimits');
  works(set({ perTx: 20n * SOL }));
  fails(b.release({ lamports: 11n * SOL }), 'OverTxLimit');
  fails(apply(), 'TimelockActive');
  // Lowering one while raising another is still a raise.
  works(set({ perTx: SOL, perDay: 26n * SOL }));
  assert.equal(b.config().limits.perTx, LIMITS.perTx);
  works(set({ perTx: 2n * SOL }));
  assert.equal(b.config().pendingLimits, null);
  fails(b.release({ lamports: 3n * SOL }), 'OverTxLimit');
  works(set({ perTx: 20n * SOL }));
  b.vm.setTime(START + DAY);
  works(apply());
  works(b.release({ lamports: 11n * SOL }));
});

test('init: only the upgrade authority, only once, real program data, sane timelock', () => {
  const b = bridge({ init: false });
  const thief = b.vm.wallet();
  const ix = b.initIx({ authority: thief.publicKey, admin: thief.publicKey });
  fails(b.vm.send(ix, [thief]), 'NotUpgradeAuthority');
  const forged = Keypair.generate().publicKey;
  const data = Buffer.alloc(45); data.writeUInt32LE(3, 0); data[12] = 1; thief.publicKey.toBuffer().copy(data, 13);
  b.vm.set(forged, { lamports: SOL, owner: P.LOADER_V3, data });
  swap(3, forged)(ix);
  fails(b.vm.send(ix, [thief]), 'BadAccount');
  for (const timelock of [0n, -1n, DAY - 1n, 31n * DAY]) fails(b.vm.send(b.initIx({ timelock }), [b.authority]), 'BadTimelock');
  // Dust on the config and vault addresses must not block init.
  for (const a of [P.configAddress(b.program), b.vault]) works(b.vm.send(SystemProgram.transfer({ fromPubkey: thief.publicKey, toPubkey: a, lamports: 1_000_000n }), [thief]));
  works(b.vm.send(b.initIx(), [b.authority]));
  fails(b.vm.send(b.initIx({ admin: thief.publicKey }), [b.authority]), 'AlreadyInitialized');
});

test('no tag pays anybody but release, and malformed data is refused', () => {
  const b = funded();
  const keys = [b.admin.publicKey, P.configAddress(b.program), b.vault, b.admin.publicKey, b.admin.publicKey, SystemProgram.programId]
    .map((pubkey, i) => ({ pubkey, isSigner: i === 0, isWritable: i < 5 }));
  unchanged(b, () => {
    for (let tag = 0; tag < 256; tag++) for (const len of [0, 1, 8, 40]) {
      const vault = b.vm.balance(b.vault);
      const r = b.vm.send({ programId: new PublicKey(b.program), keys, data: Buffer.concat([Buffer.from([tag]), Buffer.alloc(len, 1)]) }, [b.admin]);
      assert.equal(b.vm.balance(b.vault), vault);
      if (tag > 8) fails(r, 'BadData');
    }
    fails(b.vm.send({ programId: new PublicKey(b.program), keys, data: Buffer.alloc(0) }, [b.admin]), 'BadData');
    fails(b.release({ edit: (ix) => { ix.data = Buffer.concat([ix.data, Buffer.from([0])]); } }), 'BadData');
    fails(b.release({ edit: (ix) => { ix.data = ix.data.subarray(0, 40); } }), 'BadData');
  });
});

test('random operations never leave the vault short', () => {
  const b = bridge();
  let seed = 12345; const rnd = (n) => { seed = (Math.imul(seed, 1103515245) + 12345) & 0x7fffffff; return (seed >>> 12) % n; };
  const rent = b.vm.balance(b.vault);
  let owed = 0n, ok = 0;
  for (let i = 0; i < 400; i++) {
    const amt = BigInt(1 + rnd(12_000)) * 1_000_000n;
    if (rnd(8) === 0) b.vm.setTime(b.vm.time() + DAY / 2n);
    const dep = rnd(2) === 0;
    const r = dep ? b.deposit(amt) : b.release({ lamports: amt, by: b.attestors.slice(0, 1 + rnd(3)) });
    if (r.ok) { ok++; owed += dep ? amt : -amt; }
    const c = b.config();
    assert.equal(c.deposited - c.released, owed);
    assert.equal(b.vm.balance(b.vault), rent + owed);
    assert.ok(c.dayReleased <= LIMITS.perDay && owed <= LIMITS.cap);
  }
  assert.ok(ok > 100, `only ${ok} succeeded`);
});

test('reserve mode: starts only with the coins really there, and pays only through attestors', () => {
  const supply = 500n * SOL, limits = { perTx: 50n * SOL, perDay: 100n * SOL, cap: 1000n * SOL };
  const empty = bridge({ init: false, limits });
  fails(empty.vm.send(empty.initIx({ supply }), [empty.authority]), 'VaultShort');
  fails(empty.vm.send(empty.initIx({ supply: 1001n * SOL }), [empty.authority]), 'BadLimits');
  const b = bridge({ limits, supply });
  assert.equal(b.config().supply, supply);
  assert.equal(b.config().deposited, supply);
  for (const by of [[], [b.attestors[0]]]) fails(b.release({ by }), 'BelowThreshold');
  fails(b.release({ by: [b.authority, b.admin] }), 'NotAnAttestor');
  // The runtime itself refuses a transfer out: the reserve is a program address without a key.
  const steal = SystemProgram.transfer({ fromPubkey: b.vault, toPubkey: b.user.publicKey, lamports: SOL });
  steal.keys[0].isSigner = false;
  unchanged(b, () => assert.equal(b.vm.send(steal, [b.user]).ok, false));
  works(b.release({ lamports: 50n * SOL }));
  works(b.deposit(SOL));
});
