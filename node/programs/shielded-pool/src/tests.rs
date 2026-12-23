use {
    super::*,
    solana_account::{Account, AccountSharedData, ReadableAccount, state_traits::StateMutWincode as _},
    solana_instruction::AccountMeta,
    solana_program_runtime::{
        invoke_context::mock_process_instruction,
        solana_sbpf::program::BuiltinFunctionDefinition,
    },
};

const ADMIN: Pubkey = Pubkey::new_from_array([1; 32]);
const USER: Pubkey = Pubkey::new_from_array([2; 32]);
const BUF: Pubkey = Pubkey::new_from_array([3; 32]);
const DEST: Pubkey = Pubkey::new_from_array([4; 32]);

struct Chain(Vec<(Pubkey, AccountSharedData)>);
impl Chain {
    fn new() -> Chain {
        let mk = |l, n: usize, o: &Pubkey| AccountSharedData::new(l, n, o);
        let mut pool = mk(500, ledger::POOL_LEN, &id());
        let blank = Pool { admin: ADMIN.to_bytes(), ..Pool::default() };
        let mut d = vec![0; ledger::POOL_LEN];
        blank.write(&mut d).unwrap();
        pool.set_data_from_slice(&d);
        Chain(vec![
            (*POOL, pool),
            (*MINTS, mk(1, ledger::MINTS_LEN, &id())),
            (*UNSHIELDS, mk(1, ledger::UNSHIELDS_LEN, &id())),
            (STATES[0], mk(1, 20, &id())),
            (STATES[1], mk(1, 20, &id())),
            (BUF, mk(9, 200, &id())),
            (ADMIN, mk(1000, 0, &system_program::id())),
            (USER, mk(1 << 40, 0, &system_program::id())),
            (DEST, mk(0, 0, &system_program::id())),
            (solana_sdk_ids::sysvar::clock::id(), mk(1, 0, &solana_sdk_ids::sysvar::id())),
        ])
        .at(10_000)
    }
    fn at(mut self, slot: u64) -> Chain {
        self.slot(slot);
        self
    }
    fn slot(&mut self, slot: u64) {
        let clock = solana_clock::Clock { slot, ..Default::default() };
        let a = Account::new_data(1, &clock, &solana_sdk_ids::sysvar::id()).unwrap().into();
        self.0.last_mut().unwrap().1 = a;
    }
    fn run(&mut self, data: &[u8], metas: &[(Pubkey, bool, bool)], want: Out) {
        let metas: Vec<_> = metas
            .iter()
            .map(|(pubkey, is_signer, is_writable)| AccountMeta {
                pubkey: *pubkey,
                is_signer: *is_signer,
                is_writable: *is_writable,
            })
            .collect();
        let failed = want.is_err();
        let out = mock_process_instruction(
            &id(),
            data,
            self.0.clone(),
            metas,
            want,
            Entrypoint::register,
            |c| c.mock_set_remaining(1_400_000),
            |_| {},
        );
        if !failed {
            for (slot, a) in self.0.iter_mut().zip(out) {
                slot.1 = a;
            }
        }
    }
    fn get(&self, k: &Pubkey) -> &AccountSharedData {
        &self.0.iter().find(|a| a.0 == *k).unwrap().1
    }
    fn pool(&self) -> Pool {
        Pool::read(self.get(&POOL).data()).unwrap()
    }
    fn init(&mut self, by: Pubkey, want: Out) {
        let d = [&[0][..], &ADMIN.to_bytes(), &(1u64 << 39).to_le_bytes(), &(1u64 << 38).to_le_bytes()].concat();
        self.run(&d, &[(*POOL, false, true), (by, true, false), (STATES[0], false, true), (STATES[1], false, true)], want);
    }
    fn write(&mut self, by: Pubkey, block: &[u8], want: Out) {
        let d = [&[2][..], &[0; 4], &(block.len() as u32).to_le_bytes(), block].concat();
        self.run(&d, &[(BUF, false, true), (by, true, false)], want);
    }
    fn submit(&mut self, n: u32, want: Out) {
        self.submit_by(USER, n, want)
    }
    fn submit_by(&mut self, who: Pubkey, n: u32, want: Out) {
        let d = [&[3][..], &n.to_le_bytes()].concat();
        let m = [
            (who, true, true),
            (*POOL, false, true),
            (*MINTS, false, true),
            (*UNSHIELDS, false, true),
            (BUF, false, false),
            (STATES[0], false, true),
            (STATES[1], false, true),
        ];
        self.run(&d, &m, want);
    }
    fn claim(&mut self, i: u64, to: Pubkey, want: Out) {
        let d = [&[4][..], &i.to_le_bytes()].concat();
        self.run(&d, &[(*POOL, false, true), (*UNSHIELDS, false, true), (to, false, true)], want);
    }
    fn pause(&mut self, by: Pubkey, on: u8, want: Out) {
        self.run(&[5, on], &[(*POOL, false, true), (by, true, false)], want);
    }
}

#[test]
fn addresses_match_shared_file() {
    let f = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../shared/program.json")).unwrap();
    let all = [id(), *POOL, *MINTS, *UNSHIELDS].into_iter().chain(STATES.iter().copied());
    for k in all {
        assert!(f.contains(&k.to_string()), "{k}");
    }
}

#[test]
fn init_only_once_and_only_by_the_genesis_key() {
    let mut c = Chain::new();
    c.pause(ADMIN, 1, Err(Fault::NotInit.into()));
    c.init(USER, Err(InstructionError::MissingRequiredSignature));
    c.init(ADMIN, Ok(()));
    assert_eq!(c.pool().reserve, 500);
    c.init(ADMIN, Err(Fault::AlreadyInit.into()));
}

#[test]
fn blocks_buffers_and_claims() {
    let mut c = Chain::new();
    c.init(ADMIN, Ok(()));
    let mut block = [DEST.to_bytes().to_vec(), ledger::MIN_UNSHIELD.to_le_bytes().to_vec()].concat();
    c.write(USER, &block, Ok(()));
    c.write(ADMIN, b"x", Err(InstructionError::IncorrectAuthority));
    // Nothing was ever paid in, so an engine that lets value out is stopped here.
    c.submit(40, Err(Fault::Insolvent.into()));
    c.submit(39, Err(InstructionError::Custom(BLOCK_REFUSED)));
    c.submit(161, Err(InstructionError::AccountDataTooSmall));
    c.write(USER, b"!", Ok(()));
    c.submit(1, Err(InstructionError::Custom(BLOCK_REFUSED)));
    block[32..].fill(0);
    c.write(USER, &block, Ok(()));
    c.submit(40, Ok(()));
    for soon in [ledger::GAP_PAYMENTS - 1, ledger::GAP_EMPTY - 1] {
        c.slot(10_000 + soon);
        c.submit(40, Err(Fault::TooSoon.into()));
    }
    c.slot(10_000 + ledger::GAP_EMPTY);
    c.submit(40, Ok(()));
    for bad in [solana_sdk_ids::sysvar::clock::id(), system_program::id(), *POOL, STATES[2], id()] {
        assert!(!payable(&bad.to_bytes()));
    }
    assert!(payable(&DEST.to_bytes()));
    c.slot(20_000);
    let to_sysvar = [&solana_sdk_ids::sysvar::rent::id().to_bytes()[..], &ledger::MIN_UNSHIELD.to_le_bytes()].concat();
    c.write(USER, &to_sysvar, Ok(()));
    c.submit(40, Err(Fault::UnpayableAddress.into()));
    c.write(USER, &block, Ok(()));
    assert_eq!((c.pool().height, c.pool().blocks), (1, 2));
    c.pause(USER, 1, Err(InstructionError::MissingRequiredSignature));
    c.pause(ADMIN, 2, Err(InstructionError::InvalidInstructionData));
    c.pause(ADMIN, 1, Ok(()));
    c.submit(40, Err(Fault::Paused.into()));

    // Give the pool a paid in unshield by hand, then claim it while paused.
    let mut p = c.pool();
    p.supply = 50;
    let mut u = c.get(&UNSHIELDS).data().to_vec();
    p.block(&mut u, &[], 0, &[(DEST.to_bytes(), 30)], 0, 2, [0; 32], 0).unwrap();
    let mut d = vec![0; ledger::POOL_LEN];
    p.write(&mut d).unwrap();
    c.0[0].1.set_data_from_slice(&d);
    c.0[2].1.set_data_from_slice(&u);
    c.claim(0, DEST, Err(Fault::Insolvent.into()));
    let mut funded = AccountSharedData::new(550, 0, &id());
    funded.set_data_from_slice(&d);
    c.0[0].1 = funded;
    c.claim(0, USER, Err(InstructionError::InvalidArgument));
    c.claim(1, DEST, Err(Fault::NoSuchClaim.into()));
    c.claim(0, DEST, Ok(()));
    assert_eq!((c.get(&DEST).lamports(), c.get(&POOL).lamports()), (30, 520));
    c.claim(0, DEST, Err(Fault::NoSuchClaim.into()));

    let close = [(BUF, false, true), (USER, true, true)];
    c.run(&[8], &[(BUF, false, true), (ADMIN, true, true)], Err(InstructionError::IncorrectAuthority));
    c.run(&[8], &close, Ok(()));
    assert_eq!(c.get(&USER).lamports(), (1 << 40) + 9);
}

#[test]
fn junk_and_wrong_accounts() {
    let mut c = Chain::new();
    c.init(ADMIN, Ok(()));
    let e = || Err(InstructionError::InvalidInstructionData);
    for d in [&[][..], &[9], &[0], &[3, 1], &[5], &[5, 0, 0], &[1, 0], &[2, 0, 0, 0, 0, 255, 255, 255, 255]] {
        c.run(d, &[], e());
    }
    // The program's own accounts cannot be captured as buffers.
    let d = [&[2][..], &[0; 8]].concat();
    c.run(&d, &[(*MINTS, false, true), (USER, true, false)], Err(InstructionError::IncorrectAuthority));
    c.run(&d, &[(STATES[1], false, true), (USER, true, false)], Err(InstructionError::AccountDataTooSmall));
    c.run(&[5, 1], &[(*MINTS, false, true), (ADMIN, true, false)], Err(InstructionError::InvalidArgument));
}
