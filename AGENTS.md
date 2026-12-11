# AGENTS.md — Repository Structure & Verification Guide

This repository accompanies the IACR Cryptology ePrint manuscript:
**"Exact PGL2-Flat Foliations of Circulant and Toeplitz Affine Layers and Zero-Key-Guess 3.0-Round Key Recovery in GF(2^n)-Inversion S-Boxes"**.

## Repository Layout
- `paper/`
  - `main.tex`: Springer `llncs` manuscript source with `\ifeprint` submission-mode toggle (default `\eprinttrue` for IACR ePrint full version; `\eprintfalse` for anonymous double-blind conference review).
  - `references.bib`: Primary-verified BibTeX entries (`splncs04`).
  - `main.pdf`: Compiled ePrint PDF (`pdflatex` + `bibtex` + `pdflatex` x2, zero warnings, zero Overfull `\hbox`).
- `lean/`
  - `TrackJ_PGL2_PhaseTransition.lean`: 19 standalone Lean 4.36.0 theorems (`J1`–`J18`, zero Mathlib, zero `sorry`, zero `native_decide`).
  - `TrackJ_MinimalNonCirculantClosure.lean`: 4 standalone Lean 4.36.0 perturbation-boundary theorems (`J19`–`J22`, zero Mathlib, zero `sorry`, zero `native_decide`).
  - `F2LinAlg8.lean`: 7 standalone Lean 4.36.0 foundation lemmas bridging computational Gaussian rank `f2RankBit` to true $\mathbb{F}_2$-kernel cardinality.
- `verification/`
  - `verify_algebra_and_standards.py`: Zero-dependency Python 3 verifier for Separation, Duality, Bi-Invariance, Frobenius trap, all 66 irreducibles ($n=4\dots 8$), $\mathrm{P\Gamma L}_2$ dominance, all active standardized $\mathrm{GF}(2^8)$-inversion S-boxes (AES, SM4, Camellia $s_1$–$s_4$, ARIA $S_2$, CLEFIA $S_1$ 256/256 vs. RFC 6114 Table 2), seeded $N=1{,}000$ random $\mathrm{GL}_8(\mathbb{F}_2)$ baseline, double-affine sweeps, `J19`–`J22`, `AES-3bit`, and sparse $M^*$.
  - `verify_multiround_recovery.py`: Zero-dependency Python 3 verifier for the exact $u = D^{-1}$ puncture across all 255 non-degenerate Round-1 keys and end-to-end 2.0R/2.5R 256-CP deterministic recovery (`AES` 8/8 vs. `AES-NC`, `S*`, `AES-3bit` 0/8).
  - `cr_exact_engine.c`: Zero-dependency C99 $O(256^3)$ exhaustive cross-ratio counter across all $\binom{256}{4} = 174{,}792{,}640$ quadruples (1.0R–3.0R single-byte and full 128-bit 3.0R AES, plus $N=500$ uniform random bijections).
  - `verify_toeplitz_and_blocks.c`: Zero-dependency C99 exhaustive verifier for Theorem 5 & Proposition 5 (all binary Toeplitz matrices across all 36 irreducibles for $n=4\dots 7$, all 16,384 invertible $8\times 8$ Toeplitz matrices over `0x11B` and `0x1F5`, and all 24,576 invertible $2\times 2$ block-circulant matrices over `0x11B`).
  - `verify_3r_full128_attack.c`: Zero-dependency C99 end-to-end verifier for Theorem 7 & Table 2 (full 128-bit 3.0R AES zero-key-guess key recovery across 20 independent random 512-bit round keys for `finalMC=0` and `finalMC=1` vs. $S^*$ and `AES-3bit`, plus AES decryption dual $G_{c_{\mathrm{dec}}}^{\mathrm{dec}}$).
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Pinned Lean version (`leanprover/lean4:v4.36.0`) with zero-dependency `lake build` support (`packages: []`).
- `verify_all.sh` / `verify_all.ps1`: One-command reproducibility runners.
- `SHA256SUMS.txt`: SHA-256 manifest for all release files.
- `CITATION.cff`, `LICENSE` (dual MIT code + CC-BY-4.0 manuscript/documentation).

## Verification Hierarchy & Commands
1. **Lean 4.36.0** (zero external dependencies — either `lake build` or standalone `lean`):
   ```bash
   lake build
   # Or individually:
   lean lean/F2LinAlg8.lean
   lean lean/TrackJ_MinimalNonCirculantClosure.lean
   lean lean/TrackJ_PGL2_PhaseTransition.lean
   ```
2. **Python 3** (safe under `-B -W error -O`, non-elidable `check()`):
   ```bash
   python3 -B -W error -O verification/verify_algebra_and_standards.py
   python3 -B -W error -O verification/verify_multiround_recovery.py
   ```
3. **C99 Engines** (`-O3 -Wall -Wextra`, 0 warnings):
   ```bash
   gcc -O3 -Wall -Wextra verification/cr_exact_engine.c -lm -o cr_exact_engine && ./cr_exact_engine
   gcc -O3 -Wall -Wextra verification/verify_toeplitz_and_blocks.c -o verify_toeplitz && ./verify_toeplitz
   gcc -O3 -Wall -Wextra verification/verify_3r_full128_attack.c -o verify_3r_attack && ./verify_3r_attack
   ```
4. **LaTeX Manuscript**:
   ```bash
   cd paper && pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
   ```
5. **Integrity Check**:
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```

## Editing Rules for Automated Agents
- Do not introduce `sorry`, `admit`, `native_decide`, or external Mathlib dependencies into `lean/`.
- Do not replace `check()` with `assert` in `verification/` (scripts must remain strict under `python3 -O`).
- Do not weaken or remove the Scope Note (3.0R independent-key separation; non-CVE) or the IACR AI-Use Disclosure.
- Track any post-publication corrections transparently via git history / changelog rather than silent overwrites.
