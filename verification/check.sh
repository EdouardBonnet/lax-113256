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
# The width build imports only a subset of the pinned sparsest-cut concepts.
# Use the complete concept build for the additional proof imports in Whole.
concepts="$PWD/../uniform-sparsest-cut-hardness/concepts/.lake/build/lib/lean"
export LEAN_PATH="$out:$concepts:$width:$sparse"
lean -R verification -o "$out/Link.olean" verification/Link.lean
lean -s 65536 -R verification -o "$out/Whole.olean" verification/Whole.lean
LEAN_NUM_THREADS=2 leanchecker -v Whole Lax920634Proofs
