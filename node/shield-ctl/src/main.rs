//! Operator and test tool for the shielded pool program. Talks to a node over RPC.
//!
//! A key file is a JSON array: 64 numbers for Ed25519, 32 for the seed of an ML-DSA-44 key.
//! Transactions are the v2 format, which carries either kind of signature.
use {
    base64::{Engine, prelude::BASE64_STANDARD},
    serde_json::{Value, json},
    solana_commitment_config::CommitmentConfig,
    solana_instruction::{AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::{VersionedMessage, v1},
    solana_ml_dsa_keypair::MlDsa44Keypair,
    solana_pubkey::Pubkey,
    solana_rent::Rent,
    solana_rpc_client::rpc_client::RpcClient,
    solana_rpc_client_api::request::RpcRequest,
    solana_shielded_pool_program::{self as pool, MINTS, POOL, STATES, UNSHIELDS, ledger},
    solana_system_interface::{instruction as system, program as system_program},
    solana_transaction::versioned::VersionedTransaction,
    solana_typed_signature::TypedSigner,
    std::{
        error::Error,
        fs,
        io::Write,
        os::unix::fs::OpenOptionsExt,
        str::FromStr,
        thread::sleep,
        time::{Duration, Instant},
    },
};

type Res<T = ()> = Result<T, Box<dyn Error>>;
type Key = Box<dyn TypedSigner>;

/// Room for one Ed25519 and one ML-DSA-44 signature and the accounts of a BufferWrite.
const CHUNK: usize = 4096;
const TX_MAX: usize = 8192;

const USAGE: &str = "shield-ctl [--url URL] COMMAND
  keygen FILE [--ed25519]                     new key, never overwrites (ML-DSA-44 unless told)
  address FILE
  genesis DIR INIT_AUTHORITY STATE_BYTES ADDRESS=LAMPORTS ..   writes the first accounts
  status
  airdrop ADDRESS LAMPORTS
  transfer KEY TO LAMPORTS
  init KEY CAP_TOTAL CAP_TX
  shield KEY LAMPORTS ADDRESS_FILE            the file holds the raw shielded address
  submit KEY BLOCK_FILE                       uploads, submits, closes the buffer
  claim KEY INDEX DESTINATION
  pause KEY 0|1
  caps KEY CAP_TOTAL CAP_TX
  extend KEY SEGMENT TIMES                    10240 bytes each time
  sizes KEY                                   sends transactions of 8192 and 8193 bytes";

fn load(path: &str) -> Res<Key> {
    let bytes: Vec<u8> = serde_json::from_str(&fs::read_to_string(path)?)?;
    Ok(match bytes.len() {
        32 => Box::new(MlDsa44Keypair::from_seed(bytes[..].try_into()?)),
        64 => Box::new(Keypair::try_from(&bytes[..])?),
        _ => return Err("not a key file".into()),
    })
}
fn addr(k: &Key) -> Res<Pubkey> {
    Ok(k.try_address()?)
}
fn key(s: &str) -> Res<Pubkey> {
    Ok(Pubkey::from_str(s)?)
}

fn build(rpc: &RpcClient, signers: &[&Key], ixs: &[Instruction], cu: u32) -> Res<VersionedTransaction> {
    let config = v1::TransactionConfig {
        priority_fee: None,
        compute_unit_limit: Some(cu),
        loaded_accounts_data_size_limit: Some(64 << 20),
        heap_size: None,
    };
    let hash = rpc.get_latest_blockhash()?;
    let m = v1::Message::try_compile_with_config(&addr(signers[0])?, ixs, hash, config)
        .map_err(|e| format!("{e:?}"))?;
    let s: Vec<&dyn TypedSigner> = signers.iter().map(|k| &***k).collect();
    Ok(VersionedTransaction::try_new_typed(VersionedMessage::V2(m), &s)?)
}

struct Landed {
    signature: String,
    err: Value,
    slot: u64,
}

fn post(rpc: &RpcClient, tx: &VersionedTransaction) -> Res<String> {
    let raw = wincode::serialize(tx)?;
    let opts = json!({"encoding": "base64", "skipPreflight": true, "maxRetries": 5});
    Ok(rpc.send(
        RpcRequest::Custom { method: "sendTransaction" },
        json!([BASE64_STANDARD.encode(raw), opts]),
    )?)
}

/// Posts the same bytes again every two seconds until they land: a leader may skip its slots.
fn land(rpc: &RpcClient, tx: &VersionedTransaction) -> Res<Landed> {
    for _ in 0..30 {
        let s = post(rpc, tx)?;
        if let Some(l) = poll(rpc, s, Duration::from_secs(2))? {
            return Ok(l);
        }
    }
    Err("the transaction did not land in 60 s".into())
}

fn wait(rpc: &RpcClient, signature: String) -> Res<Landed> {
    poll(rpc, signature, Duration::from_secs(60))?.ok_or_else(|| "did not land in 60 s".into())
}

fn poll(rpc: &RpcClient, signature: String, limit: Duration) -> Res<Option<Landed>> {
    let t = Instant::now();
    while t.elapsed() < limit {
        let v: Value = rpc.send(
            RpcRequest::Custom { method: "getSignatureStatuses" },
            json!([[signature]]),
        )?;
        let s = &v["value"][0];
        if s["confirmationStatus"] == "confirmed" || s["confirmationStatus"] == "finalized" {
            return Ok(Some(Landed { signature, err: s["err"].clone(), slot: s["slot"].as_u64().unwrap_or(0) }));
        }
        sleep(Duration::from_millis(100));
    }
    Ok(None)
}

fn send(rpc: &RpcClient, signers: &[&Key], ixs: &[Instruction], cu: u32) -> Res<Landed> {
    let tx = build(rpc, signers, ixs, cu)?;
    let bytes = wincode::serialize(&tx)?.len();
    let l = land(rpc, &tx)?;
    println!("{} bytes={bytes} slot={} err={}", l.signature, l.slot, l.err);
    Ok(l)
}

fn logs(rpc: &RpcClient, l: &Landed) -> Res {
    let opts = json!({"encoding": "base64", "commitment": "confirmed", "maxSupportedTransactionVersion": 2});
    let v: Value = rpc.send(RpcRequest::Custom { method: "getTransaction" }, json!([l.signature, opts]))?;
    println!("computeUnits={}", v["meta"]["computeUnitsConsumed"]);
    for line in v["meta"]["logMessages"].as_array().into_iter().flatten() {
        println!("  {}", line.as_str().unwrap_or(""));
    }
    Ok(())
}

fn done(rpc: &RpcClient, l: Landed) -> Res {
    logs(rpc, &l)?;
    if l.err.is_null() { Ok(()) } else { Err(l.err.to_string().into()) }
}

fn ix(data: Vec<u8>, accounts: Vec<AccountMeta>) -> Instruction {
    Instruction { program_id: pool::id(), accounts, data }
}
fn w(k: Pubkey) -> AccountMeta {
    AccountMeta::new(k, false)
}
fn states() -> Vec<AccountMeta> {
    STATES.iter().map(|k| w(*k)).collect()
}

fn account(dir: &str, k: &Pubkey, lamports: u64, owner: &Pubkey, data: &[u8]) -> Res {
    let v = json!({"pubkey": k.to_string(), "account": {
        "lamports": lamports, "data": [BASE64_STANDARD.encode(data), "base64"],
        "owner": owner.to_string(), "executable": false, "rentEpoch": u64::MAX, "space": data.len()}});
    fs::write(format!("{dir}/{k}.json"), v.to_string())?;
    println!("{k} lamports={lamports} bytes={}", data.len());
    Ok(())
}

fn genesis(dir: &str, authority: &str, state: usize, funded: &[&str]) -> Res {
    fs::create_dir_all(dir)?;
    let rent = Rent::default();
    let blank = ledger::Pool { admin: key(authority)?.to_bytes(), ..Default::default() };
    let mut head = vec![0; ledger::POOL_LEN];
    blank.write(&mut head).map_err(|e| format!("{e:?}"))?;
    let own = pool::id();
    let mut all = vec![(*POOL, head), (*MINTS, vec![0; ledger::MINTS_LEN]), (*UNSHIELDS, vec![0; ledger::UNSHIELDS_LEN])];
    all.extend(STATES.iter().enumerate().map(|(i, k)| (*k, vec![0; if i == 0 { state } else { 0 }])));
    for (k, d) in all {
        account(dir, &k, rent.minimum_balance(d.len()), &own, &d)?;
    }
    for f in funded {
        let (k, n) = f.split_once('=').ok_or("ADDRESS=LAMPORTS")?;
        account(dir, &key(k)?, n.parse()?, &system_program::id(), &[])?;
    }
    Ok(())
}

fn submit(rpc: &RpcClient, k: &Key, block: &[u8]) -> Res {
    let (me, buffer): (Pubkey, Key) = (addr(k)?, Box::new(Keypair::new()));
    let b = addr(&buffer)?;
    let size = ledger::BUFFER_HEADER + block.len();
    let write = |i: usize, c: &[u8]| {
        let d = [&[2][..], &((i * CHUNK) as u32).to_le_bytes(), &(c.len() as u32).to_le_bytes(), c].concat();
        ix(d, vec![w(b), AccountMeta::new_readonly(me, true)])
    };
    let t = Instant::now();
    let rent = rpc.get_minimum_balance_for_rent_exemption(size)?;
    let make = [system::create_account(&me, &b, rent, size as u64, &pool::id()), write(0, &[])];
    let l = send(rpc, &[k, &buffer], &make, 50_000)?;
    if !l.err.is_null() {
        return Err("buffer".into());
    }
    let mut sent = vec![];
    for (i, c) in block.chunks(CHUNK).enumerate() {
        let tx = build(rpc, &[k], &[write(i, c)], 10_000)?;
        post(rpc, &tx)?;
        sent.push(tx);
    }
    for tx in &sent {
        let l = land(rpc, tx)?;
        if !l.err.is_null() {
            return Err(format!("chunk {}", l.err).into());
        }
    }
    println!("uploaded {} bytes in {} chunks, {} ms", block.len(), block.len().div_ceil(CHUNK), t.elapsed().as_millis());
    let mut m = vec![AccountMeta::new(me, true), w(*POOL), w(*MINTS), w(*UNSHIELDS), AccountMeta::new_readonly(b, false)];
    m.extend(states());
    let l = send(rpc, &[k], &[ix([&[3][..], &(block.len() as u32).to_le_bytes()].concat(), m)], 1_400_000)?;
    logs(rpc, &l)?;
    send(rpc, &[k], &[ix(vec![8], vec![w(b), AccountMeta::new(me, true)])], 10_000)?;
    if l.err.is_null() { Ok(()) } else { Err(l.err.to_string().into()) }
}

fn status(rpc: &RpcClient) -> Res {
    let a = rpc.get_account(&POOL)?;
    let p = ledger::Pool::read(&a.data).map_err(|e| format!("{e:?}"))?;
    let s = rpc.get_account(&STATES[0])?;
    let len = u64::from_le_bytes(s.data.get(8..16).unwrap_or(&[0; 8]).try_into()?);
    println!("lamports={} solvent={} stateBytes={len}/{}", a.lamports, p.check_solvent(a.lamports).is_ok(), s.data.len());
    println!("{p:?}");
    Ok(())
}

/// The largest transaction the chain takes, and one byte more, which must not get in.
fn sizes(rpc: &RpcClient, k: &Key) -> Res {
    let me = addr(k)?;
    let of = |n: usize| -> Res<(VersionedTransaction, usize)> {
        let mut t = system::transfer(&me, &me, 0);
        // The system program ignores what follows its own fields.
        t.data.resize(12 + n, 7);
        let tx = build(rpc, &[k], &[t], 10_000)?;
        let len = wincode::serialize(&tx)?.len();
        Ok((tx, len))
    };
    let base = of(0)?.1;
    for want in [TX_MAX, TX_MAX + 1] {
        let (tx, len) = of(want - base)?;
        match post(rpc, &tx).and_then(|s| wait(rpc, s)) {
            Ok(l) => println!("{len} bytes: landed slot={} err={}", l.slot, l.err),
            Err(e) => println!("{len} bytes: refused, {e}"),
        }
    }
    Ok(())
}

fn main() -> Res {
    let mut a: Vec<String> = std::env::args().skip(1).collect();
    let mut url = "http://127.0.0.1:8899".to_string();
    if a.first().is_some_and(|x| x == "--url") && a.len() > 1 {
        url = a.remove(1);
        a.remove(0);
    }
    let rpc = RpcClient::new_with_commitment(url, CommitmentConfig::confirmed());
    let v: Vec<&str> = a.iter().map(|s| &s[..]).collect();
    match v[..] {
        ["keygen", path, ref rest @ ..] => {
            let bytes = if rest == ["--ed25519"] { Keypair::new().to_bytes().to_vec() } else { MlDsa44Keypair::new().seed().to_vec() };
            let mut f = fs::OpenOptions::new().write(true).create_new(true).mode(0o600).open(path)?;
            f.write_all(serde_json::to_string(&bytes)?.as_bytes())?;
            f.sync_all()?;
            println!("{}", addr(&load(path)?)?);
            Ok(())
        }
        ["address", path] => {
            println!("{}", addr(&load(path)?)?);
            Ok(())
        }
        ["genesis", dir, who, s, ref funded @ ..] => genesis(dir, who, s.parse()?, funded),
        ["status"] => status(&rpc),
        ["airdrop", to, n] => {
            let s = rpc.request_airdrop(&key(to)?, n.parse()?)?;
            let l = wait(&rpc, s.to_string())?;
            println!("{} err={}", l.signature, l.err);
            Ok(())
        }
        ["transfer", k, to, n] => {
            let k = load(k)?;
            let t = system::transfer(&addr(&k)?, &key(to)?, n.parse()?);
            let l = send(&rpc, &[&k], &[t], 10_000)?;
            done(&rpc, l)
        }
        ["init", k, total, tx] => {
            let k = load(k)?;
            let me = addr(&k)?;
            let d = [&[0][..], me.as_ref(), &total.parse::<u64>()?.to_le_bytes(), &tx.parse::<u64>()?.to_le_bytes()].concat();
            let mut m = vec![w(*POOL), AccountMeta::new_readonly(me, true)];
            m.extend(states());
            let l = send(&rpc, &[&k], &[ix(d, m)], 200_000)?;
            done(&rpc, l)
        }
        ["shield", k, n, file] => {
            let (k, to) = (load(k)?, fs::read(file)?);
            let d = [&[1][..], &n.parse::<u64>()?.to_le_bytes(), &u16::try_from(to.len())?.to_le_bytes(), &to].concat();
            let m = vec![AccountMeta::new(addr(&k)?, true), w(*POOL), w(*MINTS), AccountMeta::new_readonly(system_program::id(), false)];
            let l = send(&rpc, &[&k], &[ix(d, m)], 50_000)?;
            done(&rpc, l)
        }
        ["submit", k, file] => submit(&rpc, &load(k)?, &fs::read(file)?),
        ["claim", k, i, to] => {
            let k = load(k)?;
            let d = [&[4][..], &i.parse::<u64>()?.to_le_bytes()].concat();
            let l = send(&rpc, &[&k], &[ix(d, vec![w(*POOL), w(*UNSHIELDS), w(key(to)?)])], 50_000)?;
            done(&rpc, l)
        }
        ["pause", k, on] => {
            let k = load(k)?;
            let m = vec![w(*POOL), AccountMeta::new_readonly(addr(&k)?, true)];
            let l = send(&rpc, &[&k], &[ix(vec![5, on.parse()?], m)], 50_000)?;
            done(&rpc, l)
        }
        ["caps", k, total, tx] => {
            let k = load(k)?;
            let d = [&[6][..], &total.parse::<u64>()?.to_le_bytes(), &tx.parse::<u64>()?.to_le_bytes()].concat();
            let m = vec![w(*POOL), AccountMeta::new_readonly(addr(&k)?, true)];
            let l = send(&rpc, &[&k], &[ix(d, m)], 50_000)?;
            done(&rpc, l)
        }
        ["extend", k, seg, times] => {
            let (k, seg) = (load(k)?, seg.parse::<u8>()?);
            let to = *STATES.get(seg as usize).ok_or("segment")?;
            let one = ix(
                [&[7, seg][..], &10_240u16.to_le_bytes()].concat(),
                vec![AccountMeta::new(addr(&k)?, true), w(to), AccountMeta::new_readonly(system_program::id(), false)],
            );
            let l = send(&rpc, &[&k], &vec![one; times.parse()?], 400_000)?;
            done(&rpc, l)
        }
        ["sizes", k] => sizes(&rpc, &load(k)?),
        _ => Err(USAGE.into()),
    }
}
