#!/usr/bin/env bash
# Run after building both Lax submissions as described in README.md.
set -euo pipefail
cd "$(dirname "$0")/.."
export ELAN_TOOLCHAIN="$(cat proofs/lean-toolchain)"
out="$PWD/proofs/.lake/build/verification"
mkdir -p "$out"
(cd proofs && lake build Lax920634Proofs.Algorithm Lax920634Proofs.Results)
width=$(cd proofs && lake env printenv LEAN_PATH)
sparse=$(cd ../uniform-sparsest-cut-hardness/proofs && lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$width:$sparse"
lean -R verification -o "$out/Link.olean" verification/Link.lean
lean -s 65536 -R verification -o "$out/Whole.olean" verification/Whole.lean
LEAN_NUM_THREADS=2 leanchecker -v Whole Lax920634Proofs
