#!/bin/sh
# Drives shieldd in local mode over HTTP and shield-cli against it. Fresh throwaway seeds, a temporary directory, real proofs.
set -eu
B=${BIN:-$(dirname "$0")/../target/release}; P=${PORT:-23900}; U=http://127.0.0.1:$P; D=$(mktemp -d)
"$B/shieldd" --mode local --port "$P" --data "$D/data" > "$D/log" 2>&1 & PID=$!
trap 'kill $PID 2>/dev/null || true' EXIT
until curl -sf $U/v1/health >/dev/null; do sleep 0.5; kill -0 $PID; done
post() { curl -s -X POST -H 'content-type: application/json' -d "$2" "$U$1"; }
field() { python3 -I -c 'import json,sys; print(json.load(sys.stdin)[sys.argv[1]])' "$1"; }
height() { curl -s $U/v1/head | field next; }
wait_past() { while [ "$(height)" -le "$1" ]; do sleep 0.3; done; }
A=$(od -An -N32 -tx1 /dev/urandom | tr -d ' \n'); "$B/shield-cli" keygen "$D/bob.seed"; if "$B/shield-cli" keygen "$D/bob.seed" 2>/dev/null; then echo "overwrote a seed"; exit 1; fi
BOB=$("$B/shield-cli" --seed "$D/bob.seed" address | head -1)
DEP=$(post /v1/address "{\"seed\":\"$A\"}" | field depositHex)
echo "shield:   $(post /v1/local/shield "{\"addressHex\":\"$DEP\",\"lamports\":\"3000000000\"}")"; wait_past 0
echo "send:     $(post /v1/send "{\"seed\":\"$A\",\"to\":\"$BOB\",\"lamports\":\"1000000000\",\"memo\":\"hello\"}")"; wait_past 1
"$B/shield-cli" --url $U --seed "$D/bob.seed" balance
"$B/shield-cli" --url $U --seed "$D/bob.seed" unshield 9xQeWvG816bUx9EPjHmaT23yvVM2ZWbrrpZb9PusVFin 400000000; wait_past 2
echo "too much: $(post /v1/send "{\"seed\":\"$A\",\"to\":\"$BOB\",\"lamports\":\"9000000000\",\"memo\":\"\"}")"
echo "bad addr: $(post /v1/send "{\"seed\":\"$A\",\"to\":\"zsol1abc\",\"lamports\":\"1\",\"memo\":\"\"}")"
echo "balance:  $(post /v1/balance "{\"seed\":\"$A\"}")"
echo "stats:    $(curl -s $U/v1/stats)"; echo "block 2:  $(curl -s $U/v1/block/2)"
curl -s $U/v1/raw/1 -o "$D/block1"; "$B/shield-cli" verify "$D/block1"
python3 -I - "$D/block1" <<'PY'
import sys; p=sys.argv[1]; b=bytearray(open(p,'rb').read()); b[-20000]^=1; open(p+'.bad','wb').write(b)
PY
"$B/shield-cli" verify "$D/block1.bad" || true
"$B/shield-cli" --url $U export "$D/export"
S=$(curl -s $U/v1/head); kill $PID; wait $PID 2>/dev/null || true
mv "$D/data" "$D/lost"; "$B/shieldd" --mode local --port "$P" --data "$D/data" --archive "$D/export/blocks" >> "$D/log" 2>&1 & PID=$!; until curl -sf $U/v1/health >/dev/null; do sleep 0.5; done
[ "$S" = "$(curl -s $U/v1/head)" ] && echo "the data directory was lost; the exported archive alone gives the same head"
if grep -q -e "$A" -e "$(cat "$D/bob.seed")" -r "$D/log" "$D/data"; then echo "A SEED LEAKED"; exit 1; fi; echo "no seed in log or data"; cat "$D/log"
