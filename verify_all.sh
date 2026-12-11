#!/usr/bin/env bash
set -euo pipefail

echo "=== [1/6] Python 3 Zero-Dependency Algebraic & Standardized S-Box Verifier ==="
python3 -B -W error -O verification/verify_algebra_and_standards.py

echo "=== [2/6] Python 3 Unpeeled 2.0R / 2.5R Secret Pole-Zero Recovery Verifier ==="
python3 -B -W error -O verification/verify_multiround_recovery.py

TMPDIR_RUN="$(mktemp -d)"
trap 'rm -rf "$TMPDIR_RUN"' EXIT

echo "=== [3/6] Exact O(256^3) C Cross-Ratio Engine (1R-3R + N=500 Random Baseline) ==="
gcc -O3 -Wall -Wextra verification/cr_exact_engine.c -o "$TMPDIR_RUN/cr_exact_engine" -lm
"$TMPDIR_RUN/cr_exact_engine"

echo "=== [4/6] Exhaustive C99 Toeplitz & Block-Circulant Verifier (Thm. 5, Prop. 5) ==="
gcc -O3 -Wall -Wextra verification/verify_toeplitz_and_blocks.c -o "$TMPDIR_RUN/verify_toeplitz"
"$TMPDIR_RUN/verify_toeplitz"

echo "=== [5/6] Full 128-Bit 3.0R Zero-Key-Guess Key Recovery & Decryption Dual (Thm. 7) ==="
gcc -O3 -Wall -Wextra verification/verify_3r_full128_attack.c -o "$TMPDIR_RUN/verify_3r_attack"
"$TMPDIR_RUN/verify_3r_attack"

echo "=== [6/6] Standalone Pure Lean 4.36.0 Kernel Proofs (Zero Mathlib, Zero sorry) ==="
lean lean/F2LinAlg8.lean
lean lean/TrackJ_MinimalNonCirculantClosure.lean
lean lean/TrackJ_PGL2_PhaseTransition.lean

if [ -f SHA256SUMS.txt ]; then
  echo "=== [SHA-256 Integrity Check] ==="
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c SHA256SUMS.txt
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 -c SHA256SUMS.txt
  else
    echo "ERROR: neither sha256sum nor shasum found." >&2
    exit 1
  fi
fi

echo "ALL_VERIFICATIONS_PASSED=1"
