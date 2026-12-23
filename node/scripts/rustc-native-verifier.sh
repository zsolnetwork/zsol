#!/bin/sh
# Cargo rustc wrapper. The proof verifier (everything under pool/) is written with AVX-512
# intrinsics and must be compiled for them; the rest of the node keeps its portable target CPU.
# The interface between the two is plain bytes, so no vector type crosses the boundary.
# "icelake-server" and not "native", so that a build made on one machine runs on the others. It uses
# avx512 f bw cd dq vl ifma vbmi vbmi2 vnni bitalg vpopcntdq, gfni, vaes, vpclmulqdq, sha, bmi2 and
# older: all of them exist on Intel since Ice Lake and on AMD since Zen 4. No AMX, no avx512fp16.
# A node therefore needs a CPU with AVX-512, GFNI, VBMI2 and VPCLMULQDQ to follow the chain.
rustc="$1"
shift
case " $* " in
*/pool/core/* | */pool/vendor/*)
    exec "$rustc" "$@" -Ctarget-cpu="${SHIELDED_TARGET_CPU:-icelake-server}" ;;
*) exec "$rustc" "$@" ;;
esac
