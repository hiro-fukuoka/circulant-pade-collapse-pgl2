# Exact PGL2-Flat Foliations of Circulant and Toeplitz Affine Layers and Zero-Key-Guess 3.0-Round Key Recovery in GF(2^n)-Inversion S-Boxes

> **Artifact Package for the IACR Cryptology ePrint Manuscript**
> Author: **Hironori FUKUOKA** (Terasu, Ltd.) · Repository: https://github.com/hiro-fukuoka/circulant-pade-collapse-pgl2

This repository contains the full Springer LLNCS manuscript (`paper/main.tex`, `paper/main.pdf`), standalone **Lean 4.36.0** formal proofs (`lean/`, **zero Mathlib, zero `sorry`, zero `native_decide`**), and zero-dependency **Python 3** and **C99** verification suites (`verification/`).

---

## 30-Second Overview: Three-Tier Padé Hierarchy & Full 128-Bit 3.0R Separation

Inversion-based S-boxes over $`\mathrm{GF}(2^n) = \mathbb{F}_2[x]/(P(x))`$ combine totalized finite-field inversion $`\mathrm{inv}(x) = x^{2^n-2}`$ ($`0 \mapsto 0`$) with an $`\mathbb{F}_2`$-affine layer $`A(y) = M y \oplus c`$. Rather than being globally incompatible, additive $`\mathbb{F}_2`$-linearity ($`M`$) and multiplicative field scaling ($`M_\alpha`$) meet along an exact algebraic contact surface — the **Addition–Multiplication Boundary (AMB)** — $`K_\alpha = \ker(M - M_\alpha)`$, quantified by the projective flatness pair $`(r_{\mathrm{flat}}^{(P)}(M), r_{\mathrm{flat}}^{\Gamma,(P)}(M))`$.

Structured shift-invariant layers fall into a universal $`P(x)`$-independent **three-tier Padé hierarchy** ($`\mathrm{Circ}_n(\mathbb{F}_2)^\times \subset \mathrm{Toep}_n(\mathbb{F}_2)^\times \subset \mathrm{GL}_n(\mathbb{F}_2)`$):
- **Binary Circulants (Thms. 2–4)**: $`r_{\mathrm{flat}}^{(P)}(C) = d_{\mathrm{Pad\acute{e}}}(C) \le \lfloor n/2 \rfloor`$, pointwise $`P(x)`$-independent, obeying the exact $`4^d`$ law for $`n = 2^m \ge 4`$ (`0/128` Frobenius drops over `0x11B` or `0x1F5`).
- **Binary Toeplitz Matrices (Thm. 5, Prop. 5)**: $`r_{\mathrm{flat}}^{(P)}(T) \le n - \lfloor (n+2)/3 \rfloor = \lceil (2n-2)/3 \rceil`$ for every $`n \ge 2`$ and every irreducible $`P(x)`$ (tight across $`n=4\dots 8`$: at $`n=8`$, **`0/16,384`** reach $`r_{\mathrm{flat}} \ge 6`$, and **`56.9%`** of non-circulant Toeplitz matrices collapse to $`r_{\mathrm{flat}} \le 4`$; $`2\times 2`$ block-circulants likewise concentrate at `29.9%` $`\le 4`$ and only `0.90%` at $`6`$).
- **Generic** $`\mathrm{GL}_8(\mathbb{F}_2)`$ **Bulk**: `76.2%` at $`r_{\mathrm{flat}} = 5`$, `22.7%` at $`r_{\mathrm{flat}} = 6`$, `1.1%` at $`4`$, `0.0%` at $`\le 3`$ ($`N = 1{,}000`$).

### Full 128-Bit 3.0-Round Zero-Key-Guess Key Recovery (Thm. 7, `verify_3r_full128_attack.c`)

Leaving Round-1 and Round-2 S-box affine layers unpeeled and inverting only the known constant final linear layer (**0 bits of key guessing**), intersecting 2.5R Möbius curves together with the $`0 \mapsto 0`$ totalization puncture oracle $`Y_b(D_{\mathrm{obs}}) = M_\mu(k_0)`$ recovers **100.0%** of full 128-bit $`rk_3`$ across 20 independent random 512-bit round-key tuples on official AES — yet drops to **0.0%** on $`\mathrm{AGL}_8(\mathbb{F}_2)`$-equivalent non-circulant S-boxes:

| 3.0R Full 128-Bit Cipher (20 Random 512-Bit Keys) | Avg. CPs | Key Guess | $`rk_3`$ Bytes | Full 128b | $`k_0`$ Sample |
|---|---|---|---|---|---|
| **Official AES** (`0x1F`, $`r_{\mathrm{flat}}=4`$, `finalMC=0`) | 1,123.4 | **0 bit** | **320/320 (100.0%)** | **20/20** | **80/80** |
| **Official AES** (`0x1F`, $`r_{\mathrm{flat}}=4`$, `finalMC=1`) | 1,161.8 | **0 bit** | **320/320 (100.0%)** | **20/20** | **80/80** |
| **Sparse** $`S^*`$ ($`M^*`$, 8/19 XORs, $`r_{\mathrm{flat}}=6`$, `finalMC=0`) | 2,045.0 | 0 bit | **0/320 (0.0%)** | **0/20** | **0/80** |
| **`AES-3bit`** (3-bit flip, $`r_{\mathrm{flat}}=6`$, `finalMC=0`) | 2,045.0 | 0 bit | **0/320 (0.0%)** | **0/20** | **0/80** |

### Standardized $`\mathrm{GF}(2^8)`$-Inversion S-Box Audit (Table 1)

| Standard / Design | Linear Layer (Field) | Circulant? | $`r_{\mathrm{flat}} / r_{\mathrm{flat}}^{\Gamma}`$ | Max Flat Leaf | 2.0R $`G_c`$ Max Clique ($`c=1,2,3`$) | 2.0R/2.5R $`D_{\mathrm{obs}}`$ & 3.0R Full 128b |
|---|---|---|---|---|---|---|
| **SM4** (GB/T 32907 / ISO 18033-3) | $`A_{\mathrm{SM4}}^{\pm 1}`$ (`0x1F5`) | **Yes** | **3 / 3** | **32** (full DA: 37 blks, max 8) | — (double-affine) | — |
| **AES / ARIA** $`S_1`$ (FIPS-197) | $`\mathrm{Aff}^{\pm 1}`$ (`0x11B`) | **Yes** | **4 / 4** | **16** (3 foliations, 85,995 CR) | **(11, 13, 14)** | **8/8 & 320/320 (100%)** |
| **CLEFIA** $`S_1`$ (RFC 6114, 256/256) | $`M_f, M_g`$ (`0x11D`) | No | 5,5 / 5,5 | 8 / 8 ($`\mathrm{PGL}_2`$: **0 blks** $`\ge 4`$) | — (double-affine) | 1.0R CR $`+0.86\sigma`$ |
| **Camellia** $`s_1`$–$`s_4`$ (RFC 3713) | $`f, h`$ ($`\mathrm{GF}((2^4)^2)`$) | No | 5,6 / 5,4 (rot. 5/5) | 8 / 4 ($`\mathrm{PGL}_2`$: **0 blks** $`\ge 4`$) | — (double-affine) | Generic random bulk |
| **ARIA** $`S_2`$ (RFC 5794) | $`B, B \circ \sigma^3`$ (`0x11B`) | No | 6,5 / 5,5 | 4 / 8 | **(4, 5, 6)** (`AES-NC`) | **0/8 / 0/8** |
| **`AES-3bit`** ($`M_{\mathrm{AES}}^{(3)}`$, 3-bit flip) | $`C_{\mathrm{AES}} \oplus \Delta_3`$ (`0x11B`) | No | **6 / 5** | 4 (CR4 $`-97.9\%`$, $`>47\times`$) | **(5, 5, 5)** | **0/8 & 0/320 (0%)** |
| **Sparse** $`S^*`$ ($`M^*`$, **8/19** naive XORs) | $`M^*`$ (`0x11B`, `0x0A`) | No | **6 / 5** | 4 ($`\mathrm{DU}=4, \mathrm{NL}=112, 9/9`$ poly, $`\mathrm{FP}=\mathrm{OFP}=0`$) | **(5, 5, 4)** | **0/8 & 0/320 (0%)** |
| **Random** $`\mathrm{GL}_8(\mathbb{F}_2)`$ ($`N=1{,}000`$) | `seed=20261212` | No | 5 (76.2%) / 6 (22.7%) | 8 / 4 ($`r_{\mathrm{flat}} \le 3`$: 0.0%) | Generic noise | — |

### Main Theorems (Sections 2–6)
1. **Structural Foundations & Separation (Prop. 2, Thm. 1)**: Inversion duality ($`r_{\mathrm{flat}}(M^{-1}) = r_{\mathrm{flat}}(M)`$), scaling & semilinear bi-invariance (factorization independence of the ordered pair over fixed $`P`$ for $`n \ge 5`$), universal upper bound $`n-1`$ with Frobenius trap ($`\sigma(x)=x^2 \implies (n-1, 0)`$), rank-perturbation subadditivity, and strict separation from $`\mathrm{AGL}_n(\mathbb{F}_2)`$ invariants and subspace trails (`0/48` AES and `0/8` SM4 flat-leaf preimages are $`\mathbb{F}_2`$-affine).
2. **Circulant Rank–Padé Equivalence, Exact** $`4^d`$ **Law & Universal Toeplitz Collapse (Thms. 2–5, Props. 4–5)**: Pointwise $`P(x)`$-independent identity $`r_{\mathrm{flat}}^{(P)}(C) = d_{\mathrm{Pad\acute{e}}}(C) \le \lfloor n/2 \rfloor`$, exact $`4^d`$ distribution for $`n = 2^m \ge 4`$ (0 mismatches across all 66 irreducibles $`n = 4\dots 8`$, `0/128` Frobenius drops), and universal Toeplitz ceiling $`r_{\mathrm{flat}}^{(P)}(T) \le \lceil (2n-2)/3 \rceil`$ (`0/16,384` reaching 6 at $`n=8`$, `56.9%` at $`\le 4`$).
3. **2.5R Pole–Zero Factorization & Full 128-Bit 3.0R Zero-Key-Guess Key Recovery (Thms. 6–7)**: Unpeeled 2.0R/2.5R AES conjugates to $`G_c(u)`$ on $`u \in \mathbb{F}_{2^8}^\times \setminus \{D^{-1}\}`$ across all 255 non-degenerate Round-1 keys (with symmetric decryption dual $`G_{c_{\mathrm{dec}}}^{\mathrm{dec}}`$), and Theorem 7 upgrades this to full 128-bit 3.0R AES (`320/320` [100.0%] vs. `0/320` [0.0%] on $`S^*`$ and `AES-3bit`).
4. **Sharp 2-Bit vs. 3-Bit Perturbation Phase Transition (Thm. 8, `J19`–`J22`)**: Exhaustively `0/2,016` 1-bit or 2-bit perturbations of AES or SM4 reach $`r_{\mathrm{flat}} \ge 6`$ (AES's triple Padé foliation strictly obstructs $`4+2=6`$), whereas 3-bit single-affine perturbations reach $`(6,5)`$ ($`>47\times`$ / $`>145\times`$ leaf CR4 reduction) and 2-bit symmetric double-affine layers achieve zero flat intersection blocks $`\ge 4`$ across all $`(\alpha_1, \alpha_2)`$.

---

## Quickstart Verification

### One-Command Full Verification
- **Linux / macOS**: `bash verify_all.sh`
- **Windows PowerShell**: `powershell -ExecutionPolicy Bypass -File verify_all.ps1`

### Individual Components
```bash
# 1. Standalone Lean 4.36.0 formal proofs (zero Mathlib, zero sorry, zero warnings)
lake build                                         # builds all 3 libraries in parallel (10 jobs, EXIT=0)
# Or run each standalone file directly:
lean lean/F2LinAlg8.lean                           # ~2.4s  (7 foundation lemmas)
lean lean/TrackJ_MinimalNonCirculantClosure.lean   # ~164s  (J19-J22, ALL zero Classical.choice)
lean lean/TrackJ_PGL2_PhaseTransition.lean         # ~278s  (J1-J18, zero warnings)

# 2. Zero-dependency Python 3 verifiers (safe under -O; non-elidable checks)
python3 -B -W error -O verification/verify_algebra_and_standards.py  # ~24s
python3 -B -W error -O verification/verify_multiround_recovery.py    # ~145s

# 3. Zero-dependency C99 engines (-O3 -Wall -Wextra, 0 warnings)
gcc -O3 -Wall -Wextra verification/cr_exact_engine.c -lm -o cr_exact_engine && ./cr_exact_engine
gcc -O3 -Wall -Wextra verification/verify_toeplitz_and_blocks.c -o verify_toeplitz && ./verify_toeplitz
gcc -O3 -Wall -Wextra verification/verify_3r_full128_attack.c -o verify_3r_attack && ./verify_3r_attack

# 4. Integrity manifest
sha256sum -c SHA256SUMS.txt
```

### Building the Manuscript (`paper/main.tex`)
`paper/main.tex` uses Springer `llncs` with an `\ifeprint` toggle at the top of the file:
- `\eprinttrue` (default): IACR Cryptology ePrint full version (author metadata, page numbers, AI-Use Disclosure, repository URL).
- `\eprintfalse`: Anonymous double-blind conference submission mode (CRYPTO / EUROCRYPT / ASIACRYPT / FSE).

```bash
cd paper && pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
```

---

## Formal Certification Boundary & Axiom Audit (Lean 4.36.0)

Formal syntax checking and semantic fidelity (translation gap) are distinct; we explicitly separate kernel-certified Lean theorems from analytical proofs and computational scripts (see Table 5 of `paper/main.pdf`):

- **`lean/TrackJ_MinimalNonCirculantClosure.lean`** (`EXIT=0`, 0 warnings): `J19`, `J20`, `J21` depend only on `[propext, Quot.sound]`; `J22` depends only on `[propext]` (**zero `Classical.choice` across all four perturbation-boundary theorems**).
- **`lean/TrackJ_PGL2_PhaseTransition.lean`** (`EXIT=0`, 0 warnings): `J3`, `J8`, `J14`, `J16` depend only on `[propext, Quot.sound]`; `J17a`, `J17b` depend only on `[propext]`; `J1`, `J2`, `J4`–`J7`, `J9`–`J13`, `J15`, `J18` use `[propext, Classical.choice, Quot.sound]`.
- **`lean/F2LinAlg8.lean`** (`EXIT=0`, 0 warnings): Standalone companion module proving $`\mathbb{F}_2`$-linearity of `applyCols8`/`mulAux` (`[propext, Quot.sound]`) and constructive rank-nullity (`f2RankBit_exists_witnesses`, `no_four_ker_of_rank_ge_7`).

Prior to release, the manuscript and verification artifacts underwent independent multi-model cross-checking alongside Lean 4.36.0, Python, and C verification. Issues or pull requests reporting mathematical errors, edge cases, or translation gaps are welcome.

---

## Scope Note & AI-Use Disclosure

- **Scope Note (Non-CVE)**: Our full 128-bit key-recovery attack targets 3.0-round AES with independent 512-bit round keys (zero key guessing, avg. 1,123–1,162 CPs, both `finalMC=0` and `finalMC=1`); pure unpeeled 3.0R single-byte counts without inverting the final linear layer sit at random noise ($`+0.30\sigma`$). None of these results improve upon state-of-the-art 4R low-data records (3–4 CPs) or 5–7R AES attacks, nor do they constitute a vulnerability against full-round AES or SM4. Their cryptanalytic significance is S-box affine-layer separation (100% on AES vs. 0% on $`S^*`$ and `AES-3bit`).
- **AI-Use Disclosure (IACR Generative AI Policy)**: Human-authored research with AI assistance. The core research direction, structural framing (the Addition–Multiplication Boundary and $`r_{\mathrm{flat}}`$ invariant), and analytical decisions are the author's own. Large language models assisted with proof exposition, Python/C verification scripts, Lean 4 formalization, English editing, and independent pre-release error auditing. The author verified all mathematical proofs, computational outputs, and claims, and takes full responsibility for this work.

## License & Citation

- **Code, Lean proofs, and verification scripts**: MIT License (see `LICENSE`).
- **Manuscript (`paper/`) and documentation**: CC-BY-4.0 (see `LICENSE`).
- **Citation**: Use GitHub's *Cite this repository* button (`CITATION.cff`).
