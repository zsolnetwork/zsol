#!/bin/sh
# Starts a fresh chain with the shielded pool and a bridge reserve.
#
#   DIR             chain data and keys          default ./local-chain
#   RPC_PORT 8899   GOSSIP_PORT 8001   FAUCET_PORT 9900   DYNAMIC_PORTS 8002-8030
#   CAP_TOTAL CAP_TX deposit caps of the shielded pool in lamports
#   STATE_BYTES     first size of the state account
#   KEEP_SHREDS     how much block history to keep, passed as --limit-blockstore-size. The default of
#                   the test validator holds about 5,000 slots (some 20 minutes, 3 GB). shieldd keeps
#                   its own copy of every private block; back that up.
#   MAKER           address of the block maker (default: $DIR/keys/maker.json, for shieldd --keypair)
#   KEEP=1          restart the existing chain instead of making a new one
#   PROD=1          no faucet, no mint, no inflation, and as few coins as possible that no deposit
#                   backs: see "Coins" below
#
# Bridge reserve (always on in PROD; set BRIDGE=1 to have it elsewhere). The reserve is the vault address
# of bridge.so, a program that pays only on attestor signatures. It has no key.
#   BRIDGE_RESERVE_PROGRAM_ID   must differ from BRIDGE_PROGRAM_ID, the one on mainnet
#   BRIDGE_LAMPORTS             coins in the reserve, 100 SOL
#   BRIDGE_ATTESTORS            addresses, comma separated.  BRIDGE_THRESHOLD, 2
#   BRIDGE_PER_TX BRIDGE_PER_DAY BRIDGE_CAP BRIDGE_TIMELOCK
#   RELAYER                     address that gets RELAYER_LAMPORTS for fees
#   Unset ids and attestors are made here as keys in $DIR/keys, which is only fit for one machine.
#
# Coins. Every coin on this chain should be the shadow of a deposit. In PROD the exceptions are:
#   spendable   admin, bridge admin, maker, relayer and the validator identity, for fees and buffers
#   locked      stake and vote account (withdraw authority is the incinerator address), program accounts
# Both lists are written to $DIR/unbacked.json (and UNBACKED_FILE). Before opening the bridge, put at
# least `spendableLamports` into the mainnet vault from your own money: those coins could be returned.
#
# Keys are made once and never overwritten. Without PROD=1 anyone who reaches the RPC port can take
# coins from the faucet.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
BIN=${BIN:-$HERE/target/fast}
DIR=${DIR:-$HERE/local-chain}
RPC_PORT=${RPC_PORT:-8899}
GOSSIP_PORT=${GOSSIP_PORT:-8001}
FAUCET_PORT=${FAUCET_PORT:-9900}
DYNAMIC_PORTS=${DYNAMIC_PORTS:-8002-8030}
PROD=${PROD:-0}
BRIDGE=${BRIDGE:-$PROD}
BRIDGE_DIR=${BRIDGE_DIR:-$HERE/../bridge}
BRIDGE_LAMPORTS=${BRIDGE_LAMPORTS:-100000000000}
ADMIN_LAMPORTS=${ADMIN_LAMPORTS:-10000000}
BRIDGE_ADMIN_LAMPORTS=${BRIDGE_ADMIN_LAMPORTS:-100000000}
MAKER_LAMPORTS=${MAKER_LAMPORTS:-2000000000}
RELAYER_LAMPORTS=${RELAYER_LAMPORTS:-500000000}
IDENTITY_LAMPORTS=10000000
CAP_TOTAL=${CAP_TOTAL:-1000000000000}
CAP_TX=${CAP_TX:-100000000000}
STATE_BYTES=${STATE_BYTES:-9439232}
URL=http://127.0.0.1:$RPC_PORT
CTL="$BIN/shield-ctl --url $URL"
KEYS=$DIR/keys

mkdir -p "$KEYS"
chmod 700 "$KEYS"
# newkey NAME [--ed25519]: makes the key if it is not there, prints its address
newkey() {
    [ -e "$KEYS/$1.json" ] || $CTL keygen "$KEYS/$1.json" ${2:-} >/dev/null
    $CTL address "$KEYS/$1.json"
}
ADMIN=$(newkey admin)
SENDER=$(newkey sender)
MAKER=${MAKER:-$(newkey maker --ed25519)}

if [ "$BRIDGE" = 1 ]; then
    BRIDGE_ADMIN=$(newkey bridge-admin --ed25519)
    BRIDGE_RESERVE_PROGRAM_ID=${BRIDGE_RESERVE_PROGRAM_ID:-$(newkey bridge-reserve-program --ed25519)}
    BRIDGE_ATTESTORS=${BRIDGE_ATTESTORS:-$(newkey attestor-1 --ed25519),$(newkey attestor-2 --ed25519),$(newkey attestor-3 --ed25519)}
    if [ "$BRIDGE_RESERVE_PROGRAM_ID" = "${BRIDGE_PROGRAM_ID:-}" ]; then
        echo "the reserve program needs its own id, not the one used on mainnet" >&2
        exit 1
    fi
    export BRIDGE_RESERVE_PROGRAM_ID BRIDGE_CHAIN_RPC="$URL"
    bridge_admin() { (cd "$BRIDGE_DIR/relayer" && node src/admin.js "$@" --reserve); }
    BRIDGE_RESERVE=$(bridge_admin address)
fi

RESET=--reset
if [ "${KEEP:-0}" = 1 ] && [ -e "$DIR/ledger/genesis.bin" ]; then RESET=; fi
set --
if [ -n "$RESET" ]; then
    rm -rf "${DIR:?}/genesis"
    set -- "$ADMIN=$ADMIN_LAMPORTS" "$MAKER=$MAKER_LAMPORTS"
    [ -z "${RELAYER:-}" ] || set -- "$@" "$RELAYER=$RELAYER_LAMPORTS"
    # 890,880 is the rent minimum of the reserve account, on top of its coins.
    [ "$BRIDGE" != 1 ] || set -- "$@" "$BRIDGE_ADMIN=$BRIDGE_ADMIN_LAMPORTS" "$BRIDGE_RESERVE=$((BRIDGE_LAMPORTS + 890880))"
    $CTL genesis "$DIR/genesis" "$ADMIN" "$STATE_BYTES" "$@"
    set -- --reset --account-dir "$DIR/genesis"
    [ "$BRIDGE" != 1 ] || set -- "$@" --upgradeable-program "$BRIDGE_RESERVE_PROGRAM_ID" "$BRIDGE_DIR/program/deploy/bridge.so" "$BRIDGE_ADMIN"
    # The one coin that the test validator insists on minting goes to the address that burns it.
    # The first three features switch inflation on, whatever --inflation-fixed says. The last
    # (remove_runtime_float_ops) replaces the configured rate by a fixed schedule that starts at 8%.
    [ "$PROD" != 1 ] || set -- "$@" --mint 1nc1nerator11111111111111111111111111111111 --faucet-sol 0 --inflation-fixed 0 \
        --deactivate-feature DT4n6ABDqs6w4bnfwrXT9rsprcPf6cdDga1egctaPkLC \
        --deactivate-feature 7XRJcS5Ud5vxGB54JbK9N2vBZVwnwdBNeJW1ibRgD9gx \
        --deactivate-feature 4RWNif6C2WCNiKVW7otP4G7dkmkHGyKQWRpuZ1pxKU5m \
        --deactivate-feature CJytyQPpbdLUwqyDHdDYxWK4p8opzVd1mXS1gP5NZgAX
fi
[ -z "${KEEP_SHREDS:-}" ] || set -- "$@" --limit-blockstore-size "$KEEP_SHREDS"
[ "$PROD" != 1 ] || export SMALL_GENESIS=1

"$BIN/solana-test-validator" "$@" --quiet --ledger "$DIR/ledger" \
    --rpc-port "$RPC_PORT" --gossip-port "$GOSSIP_PORT" --faucet-port "$FAUCET_PORT" \
    --dynamic-port-range "$DYNAMIC_PORTS" --bind-address 127.0.0.1 >"$DIR/validator.out" 2>&1 &
NODE=$!
echo "$NODE" >"$DIR/validator.pid"
trap 'kill $NODE 2>/dev/null; wait $NODE' INT TERM

i=0
until $CTL status >/dev/null 2>&1; do
    i=$((i + 1))
    if [ $i -gt 120 ] || ! kill -0 $NODE 2>/dev/null; then
        echo "the node did not start, see $DIR/validator.out and $DIR/ledger/validator.log" >&2
        exit 1
    fi
    sleep 1
done

if [ -n "$RESET" ]; then
    [ "$PROD" = 1 ] || $CTL airdrop "$SENDER" 1000000000000
    $CTL init "$KEYS/admin.json" "$CAP_TOTAL" "$CAP_TX"
    if [ "$BRIDGE" = 1 ]; then
        BRIDGE_ADMIN_KEY=$(cat "$KEYS/bridge-admin.json") bridge_admin init "$BRIDGE_ADMIN" "${BRIDGE_TIMELOCK:-86400}" \
            "${BRIDGE_PER_TX:-1000000000}" "${BRIDGE_PER_DAY:-10000000000}" "${BRIDGE_CAP:-$BRIDGE_LAMPORTS}" \
            "$BRIDGE_LAMPORTS" "${BRIDGE_THRESHOLD:-2}" "$BRIDGE_ATTESTORS" --send
    fi
fi
if [ -n "$RESET" ] && [ "$PROD" = 1 ]; then
    of() { $CTL address "$DIR/ledger/$1-keypair.json"; }
    SUM=$((ADMIN_LAMPORTS + MAKER_LAMPORTS + BRIDGE_ADMIN_LAMPORTS + IDENTITY_LAMPORTS))
    ROWS="{\"name\":\"admin\",\"address\":\"$ADMIN\",\"lamports\":$ADMIN_LAMPORTS},
    {\"name\":\"maker\",\"address\":\"$MAKER\",\"lamports\":$MAKER_LAMPORTS},
    {\"name\":\"bridgeAdmin\",\"address\":\"$BRIDGE_ADMIN\",\"lamports\":$BRIDGE_ADMIN_LAMPORTS},
    {\"name\":\"validatorIdentity\",\"address\":\"$(of validator)\",\"lamports\":$IDENTITY_LAMPORTS}"
    if [ -n "${RELAYER:-}" ]; then
        SUM=$((SUM + RELAYER_LAMPORTS))
        ROWS="$ROWS,
    {\"name\":\"relayer\",\"address\":\"$RELAYER\",\"lamports\":$RELAYER_LAMPORTS}"
    fi
    cat >"$DIR/unbacked.json" <<JSON
{
  "note": "Genesis coins that no deposit backs. spendable: a key can move them. locked: nobody can.",
  "spendableLamports": $SUM,
  "spendable": [
    $ROWS
  ],
  "locked": ["$(of vote-account)", "$(of stake-account)"],
  "reserve": "$BRIDGE_RESERVE",
  "reserveProgram": "$BRIDGE_RESERVE_PROGRAM_ID"
}
JSON
    [ -z "${UNBACKED_FILE:-}" ] || cp "$DIR/unbacked.json" "$UNBACKED_FILE"
fi
$CTL status
echo "ready rpc=$URL admin=$ADMIN sender=$SENDER maker=$MAKER reserve=${BRIDGE_RESERVE:-none} reserveProgram=${BRIDGE_RESERVE_PROGRAM_ID:-none} pid=$NODE"
wait $NODE
