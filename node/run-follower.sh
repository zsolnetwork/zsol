#!/bin/sh
# Runs a node that joins a running chain and follows it. It does not vote. Every block it receives,
# private ones included, is verified again here.
#
#   LEADER_RPC      http://127.0.0.1:8899   public RPC of a node of the chain
#   LEADER_GOSSIP   127.0.0.1:8001          its entrypoint
#   EXPECTED_HASH   genesis hash from a source you trust (default: ask LEADER_RPC)
#   JOIN            snapshot (default) or genesis
#   DIR             ./local-follower        RPC_PORT 9899   GOSSIP_PORT 9001   DYNAMIC_PORTS 9002-9040
#   BIN             folder of agave-validator and shield-ctl, default target/release, then target/fast
#   PUBLIC_IP       your own address, asked from LEADER_RPC if that is not on this machine
#
# JOIN=snapshot downloads the latest state and verifies everything after it. You trust the other node
# for that state. JOIN=genesis verifies all of history, which works only while the other node still
# has every block since genesis: nodes drop old blocks (see KEEP_SHREDS in run-local.sh).
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
if [ -z "${BIN:-}" ]; then BIN=$HERE/target/release; [ -e "$BIN/agave-validator" ] || BIN=$HERE/target/fast; fi
DIR=${DIR:-$HERE/local-follower}
LEADER_RPC=${LEADER_RPC:-http://127.0.0.1:8899}
LEADER_GOSSIP=${LEADER_GOSSIP:-127.0.0.1:8001}
RPC_PORT=${RPC_PORT:-9899}
EXPECTED_HASH=${EXPECTED_HASH:-$(curl -sf "$LEADER_RPC" -H 'content-type: application/json' \
    -d '{"jsonrpc":"2.0","id":1,"method":"getGenesisHash"}' | sed 's/.*"result":"\([^"]*\)".*/\1/')}
ask() { curl -sf "$LEADER_RPC" -H 'content-type: application/json' -d "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\"}"; }
mkdir -p "$DIR/ledger"
[ -e "$DIR/identity.json" ] || "$BIN/shield-ctl" keygen "$DIR/identity.json" --ed25519
if [ ! -e "$DIR/ledger/genesis.bin" ]; then
    if [ "${JOIN:-snapshot}" = snapshot ]; then
        name=$(curl -sf -o /dev/null -w '%{redirect_url}' "$LEADER_RPC/snapshot.tar.zst"); name=${name##*/}
        case $name in snapshot-*.tar.zst) ;; *) echo "no snapshot at $LEADER_RPC yet, try again in some minutes" >&2; exit 1 ;; esac
        echo "downloading $name"
        curl -sf "$LEADER_RPC/$name" -o "$DIR/ledger/$name.part"
        mv "$DIR/ledger/$name.part" "$DIR/ledger/$name"
    fi
    curl -sf "$LEADER_RPC/genesis.tar.bz2" -o "$DIR/ledger/genesis.tar.bz2"
    # also holds slot 0, which upstream leaves out when it unpacks this file itself
    tar -xjf "$DIR/ledger/genesis.tar.bz2" -C "$DIR/ledger"
fi
# A rented machine often has different public ports for TCP and UDP, so nothing is asked over the
# entrypoint's TCP side: both answers come from the RPC.
case $LEADER_GOSSIP in
127.*) set -- --bind-address 127.0.0.1 ;;
*) SHRED=$(ask getClusterNodes | sed 's/.*"shredVersion":\([0-9]*\).*/\1/')
    PUBLIC_IP=${PUBLIC_IP:-$(curl -sf "$LEADER_RPC/ip")}
    set -- --bind-address 0.0.0.0 --advertised-ip "$PUBLIC_IP" --expected-shred-version "$SHRED" ;;
esac
# The genesis is checked against EXPECTED_HASH by the node at start.
export ALLOW_LOW_NOFILE=${ALLOW_LOW_NOFILE-1}
exec "$BIN/agave-validator" --identity "$DIR/identity.json" --no-voting --ledger "$DIR/ledger" \
    --entrypoint "$LEADER_GOSSIP" --expected-genesis-hash "$EXPECTED_HASH" "$@" --no-genesis-fetch --no-snapshot-fetch \
    --max-genesis-archive-unpacked-size 100000000 --allow-private-addr \
    --gossip-port "${GOSSIP_PORT:-9001}" --dynamic-port-range "${DYNAMIC_PORTS:-9002-9040}" \
    --rpc-port "$RPC_PORT" --rpc-bind-address 127.0.0.1 --private-rpc --full-rpc-api \
    --enable-rpc-transaction-history --no-xdp --no-port-check --no-os-network-limits-test \
    --limit-blockstore-size "${KEEP_SHREDS:-10000000}" --log "$DIR/validator.log"
