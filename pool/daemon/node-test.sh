#!/bin/sh
# shieldd against the real forked node: genesis, deposit, private payment, withdrawal, claim, and a second daemon that rebuilds all
# blocks from the chain's history. Throwaway keys, a temporary ledger, real proofs. The chain is local.
set -eu
R=$(cd "$(dirname "$0")/../.." && pwd); B=${BIN:-$R/pool/target/release}; N=${NODE_BIN:-$R/node/target/fast}; P=${RPC_PORT:-24899}; H=${PORT:-23700}; U=http://127.0.0.1:$H; RPC=http://127.0.0.1:$P; D=$(mktemp -d); PIDS=
trap 'for p in $PIDS; do kill $p 2>/dev/null || true; done; echo "logs in $D"' EXIT
ctl() { "$N/shield-ctl" --url $RPC "$@"; }
post() { curl -s -X POST -H 'content-type: application/json' -d "$2" "$U$1"; }
field() { python3 -I -c 'import json,sys; print(json.load(sys.stdin)[sys.argv[1]])' "$1"; }
rpc() { curl -s -H 'content-type: application/json' -d "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\",\"params\":$2}" $RPC; }
wait_past() { n=0; while [ "$(curl -s ${2:-$U}/v1/head | field next)" -le "$1" ]; do sleep 0.5; n=$((n+1)); [ $n -lt 360 ] || { echo "no block $1"; tail -20 "$D"/*.log; exit 1; }; done; }
ctl keygen "$D/admin.json" --ed25519; ADMIN=$(ctl address "$D/admin.json"); ctl keygen "$D/dest.json" --ed25519; DEST=$(ctl address "$D/dest.json")
ctl genesis "$D/genesis" "$ADMIN" 2097152 "$ADMIN=100000000000" >/dev/null
nice -n 5 "$N/solana-test-validator" --ledger "$D/ledger" --account-dir "$D/genesis" --rpc-port $P --faucet-port $((P+20)) --gossip-port $((P+30)) --dynamic-port-range $((P+40))-$((P+80)) --quiet > "$D/node.log" 2>&1 & PIDS="$PIDS $!"
until rpc getHealth '[]' | grep -q '"ok"'; do sleep 1; kill -0 ${PIDS##* }; done; echo "node is up"
ctl init "$D/admin.json" 10000000000 5000000000
daemon() { "$B/shieldd" --mode node --rpc $RPC --program "$R/shared/program.json" --port $1 --data "$D/$2" --archive "$D/$2-archive" > "$D/$2.log" 2>&1 & PIDS="$PIDS $!"; until curl -sf http://127.0.0.1:$1/v1/health >/dev/null; do sleep 1; kill -0 ${PIDS##* }; done; }
daemon $H one; MAKER=$(sed -n 's/block maker account //p' "$D/one.log"); ctl airdrop "$MAKER" 20000000000
A=$(od -An -N32 -tx1 /dev/urandom | tr -d ' \n'); C=$(od -An -N32 -tx1 /dev/urandom | tr -d ' \n')
post /v1/address "{\"seed\":\"$A\"}" | field depositHex | python3 -I -c 'import sys; open(sys.argv[1],"wb").write(bytes.fromhex(sys.stdin.read().strip()))' "$D/deposit"
ctl shield "$D/admin.json" 3000000000 "$D/deposit"; wait_past 0; echo "deposit is in block 0"
TO=$(post /v1/address "{\"seed\":\"$C\"}" | field address)
echo "send:     $(post /v1/send "{\"seed\":\"$A\",\"to\":\"$TO\",\"lamports\":\"1000000000\",\"memo\":\"hi\"}")"; wait_past 1
echo "unshield: $(post /v1/unshield "{\"seed\":\"$C\",\"dest\":\"$DEST\",\"lamports\":\"700000000\"}")"; wait_past 2
n=0; until rpc getBalance "[\"$DEST\",{\"commitment\":\"confirmed\"}]" | grep -q '"value":700000000'; do sleep 1; n=$((n+1)); [ $n -lt 60 ] || { echo "no payout"; tail "$D/one.log"; exit 1; }; done; echo "destination was paid 0.7"
ctl status; echo "stats:    $(curl -s $U/v1/stats)"
daemon $((H+1)) two; wait_past 2 http://127.0.0.1:$((H+1)); [ "$(curl -s $U/v1/head)" = "$(curl -s http://127.0.0.1:$((H+1))/v1/head)" ] && echo "a second daemon rebuilt the same chain from the node's history"
U2=http://127.0.0.1:$((H+1)); ctl airdrop "$(sed -n 's/block maker account //p' "$D/two.log")" 20000000000
echo "a second block maker takes the next payment: $(curl -s -X POST -d "{\"seed\":\"$A\",\"to\":\"$TO\",\"lamports\":\"5000000\",\"memo\":\"\"}" $U2/v1/send)"; wait_past 3; wait_past 3 $U2; [ "$(curl -s $U/v1/head)" = "$(curl -s $U2/v1/head)" ] && echo "the first daemon followed a block that it did not make"
echo "refused at the door: $(post /v1/unshield "{\"seed\":\"$A\",\"dest\":\"SysvarC1ock11111111111111111111111111111111\",\"lamports\":\"1000000\"}") $(post /v1/unshield "{\"seed\":\"$A\",\"dest\":\"$DEST\",\"lamports\":\"890879\"}")"
cat "$D/one.log"; cat "$D/two.log"
if grep -rq -e "$A" -e "$C" "$D/one.log" "$D/two.log" "$D/one" "$D/two"; then echo "A SEED LEAKED"; exit 1; fi; echo PASS
