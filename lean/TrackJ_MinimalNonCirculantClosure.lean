/-
TrackJ_MinimalNonCirculantClosure.lean
Pure Lean 4.36.0 (zero external dependencies, zero Mathlib, zero `sorry`, zero warnings,
zero `native_decide`, default `maxHeartbeats` & `maxRecDepth`)

Kernel-fast certification of the minimal non-circulant perturbation phase transition
using depth-8 binary-tree `allPow2`/`sumPow2`, kernel-certified 16x16 lookup tables,
and chunked sub-certificates (zero `Classical.choice` across all four theorems).

Public theorems:
  - J19: `theorem_J19_1bit_2bit_noncirculant_ceiling`
         Exhaustive certification that NO 1-bit or 2-bit non-circulant perturbation of
         AES (`0x11B`, `0x1F`) or SM4 (`0x1F5`, `0xCB`) reaches `r_flat ≥ 6` (in fact
         EVERY 2-bit perturbation — all 2,016 pairs, invertible or not — satisfies
         `rank ≤ 5` on `{0x1F, 0x5F, 0xAE}` for AES and at `0x35` for SM4; every
         invertible 1-bit perturbation satisfies `rank ≤ 5` for AES and exact `rank = 4`
         at `0x35` for SM4).
  - J20: `theorem_J20_3bit_single_affine_rflat6_transition`
         3-bit non-circulant witnesses `[(0,1),(3,4),(5,6)]` (AES) and `[(0,0),(2,6),(3,5)]`
         (SM4) are invertible (`rank = 8`) and satisfy `rank(M - αI) ≥ 6` for ALL
         `α ∈ [1..255]` (`r_flat = 6`, max single-affine leaf size `4`).
  - J21: `theorem_J21_2bit_double_affine_zero_leakage`
         2-bit symmetric double-affine witnesses `[(0,0),(3,5)]` (AES) and `[(0,0),(2,6)]`
         (SM4) both have `r_flat = 5`, yet `M ∘ inv ∘ M` has ZERO leaf-intersection blocks
         of size `≥ 4` across ALL `(α1, α2) ∈ GF(2^8)* × GF(2^8)*` (certified via the exact
         quotient criterion: if 4 distinct elements of a coset `C1` of `M(ker(M - α1·I))`
         fell in one coset of `ker(M - α2·I)`, then `M(z_i ⊕ z_0) · (z_i ⊕ z_0)⁻¹ = α2`
         would agree on all 3 nonzero differences; we certify every `rank ≤ 6` subspace
         basis and rule out any 3-way quotient collision on every coset).
  - J22: `theorem_J22_leaf_cr_reduction_ratios`
         Exact single-affine leaf cross-ratio 4-tuple collapse counts:
           * AES: `102,336 → 2,176` (`> 47×` reduction);
           * SM4: `307,136 → 2,112` (`> 145×` reduction).
-/

namespace TrackJ_MinNC

private theorem nat_beq_iff (a b : Nat) : (a == b) = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

private def memNat (a : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => (a == x) || memNat a xs

private theorem memNat_mem (a : Nat) : ∀ l : List Nat, memNat a l = true → a ∈ l
  | [], h => Bool.noConfusion h
  | x :: xs, h => by
    simp only [memNat, Bool.or_eq_true, nat_beq_iff] at h
    rcases h with rfl | hrest
    · exact List.Mem.head xs
    · exact List.Mem.tail x (memNat_mem a xs hrest)

/-! ### Kernel-Fast `GF(2)` and `GF(2^8)` Primitives (Matching `TrackJ v3`) -/

def xor8 (a b : Nat) : Nat := a ^^^ b

def rol1 (x : Nat) : Nat := if x ≥ 128 then 2 * x - 255 else 2 * x

def circColsFast8 (c0 : Nat) : List Nat :=
  let c1 := rol1 c0; let c2 := rol1 c1; let c3 := rol1 c2
  let c4 := rol1 c3; let c5 := rol1 c4; let c6 := rol1 c5; let c7 := rol1 c6
  [c0, c1, c2, c3, c4, c5, c6, c7]

def pow2Bit : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8
  | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128 | _ => 0

def flipBit8 (cols : List Nat) (j b : Nat) : List Nat :=
  let m := pow2Bit b
  let rec go : Nat → List Nat → List Nat
    | _, [] => []
    | idx, c :: rest => (if idx == j then xor8 c m else c) :: go (idx + 1) rest
  go 0 cols

def applyFlips8 (cols : List Nat) : List (Nat × Nat) → List Nat
  | [] => cols
  | (j, b) :: rest => applyFlips8 (flipBit8 cols j b) rest

def xtimeAES (a : Nat) : Nat :=
  if a ≥ 128 then xor8 (2 * a - 256) 0x1B else 2 * a

def xtimeSM4 (a : Nat) : Nat :=
  if a ≥ 128 then xor8 (2 * a - 256) 0xF5 else 2 * a

def aesMulAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, a, b, acc =>
      let acc' := if b % 2 = 1 then xor8 acc a else acc
      let aShift := a * 2
      let a' := if aShift ≥ 256 then xor8 (aShift - 256) 0x1B else aShift
      aesMulAux k a' (b / 2) acc'

def sm4MulAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, a, b, acc =>
      let acc' := if b % 2 = 1 then xor8 acc a else acc
      let aShift := a * 2
      let a' := if aShift ≥ 256 then xor8 (aShift - 256) 0xF5 else aShift
      sm4MulAux k a' (b / 2) acc'

def aesMulNat (a b : Nat) : Nat := aesMulAux 8 a b 0
def sm4MulNat (a b : Nat) : Nat := sm4MulAux 8 a b 0

def aesMulColsFast (a0 : Nat) : List Nat :=
  let a1 := xtimeAES a0; let a2 := xtimeAES a1; let a3 := xtimeAES a2
  let a4 := xtimeAES a3; let a5 := xtimeAES a4; let a6 := xtimeAES a5; let a7 := xtimeAES a6
  [a0, a1, a2, a3, a4, a5, a6, a7]

def sm4MulColsFast (a0 : Nat) : List Nat :=
  let a1 := xtimeSM4 a0; let a2 := xtimeSM4 a1; let a3 := xtimeSM4 a2
  let a4 := xtimeSM4 a3; let a5 := xtimeSM4 a4; let a6 := xtimeSM4 a5; let a7 := xtimeSM4 a6
  [a0, a1, a2, a3, a4, a5, a6, a7]

def xorCols (c1 c2 : List Nat) : List Nat :=
  List.zipWith xor8 c1 c2

def applyCols8 (cols : List Nat) (x : Nat) : Nat :=
  let rec go : List Nat → Nat → Nat → Nat
    | [], _, acc => acc
    | c :: rest, shift, acc =>
        let acc' := if (x / (2 ^ shift)) % 2 = 1 then xor8 acc c else acc
        go rest (shift + 1) acc'
  go cols 0 0

/-- Exact structural 8-bit `F_2`-rank (depth 8, zero `WellFounded.fix`, matching `TrackJ v3`). -/
def f2RankBit : Nat → List Nat → Nat
  | 0, _ => 0
  | b + 1, cols =>
      let mask := 2 ^ b
      match cols.find? (fun c => (c / mask) % 2 == 1) with
      | none => f2RankBit b cols
      | some piv =>
          let rest := cols.map (fun c => if (c / mask) % 2 == 1 then xor8 c piv else c)
          1 + f2RankBit b rest

/-! ### Structural Binary-Tree Verifiers (Depth ≤ 8, Zero `List.range 256`) -/

def allPow2 (P : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => P lo
  | d + 1, lo => allPow2 P d lo && allPow2 P d (lo + 2 ^ d)

theorem allPow2_sound (P : Nat → Bool) :
    ∀ (d lo : Nat), allPow2 P d lo = true →
      ∀ k : Nat, lo ≤ k → k < lo + 2 ^ d → P k = true := by
  intro d
  induction d with
  | zero =>
      intro lo h k hk1 hk2
      have hk : k = lo := by omega
      subst hk; exact h
  | succ m ih =>
      intro lo h k hk1 hk2
      simp only [allPow2, Bool.and_eq_true] at h
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      if hlt : k < lo + 2 ^ m then
        exact ih lo h.1 k hk1 hlt
      else
        exact ih (lo + 2 ^ m) h.2 k (by omega) (by omega)

def sumPow2 (f : Nat → Nat) : Nat → Nat → Nat
  | 0, lo => f lo
  | d + 1, lo => sumPow2 f d lo + sumPow2 f d (lo + 2 ^ d)

/-! ### Baseline Matrices & Precomputed Diff Constants (Kernel-Certified) -/

def aesCols : List Nat := circColsFast8 0x1F
def sm4Cols : List Nat := circColsFast8 0xCB

def aesD1F : List Nat := [0, 0, 0, 0, 26, 46, 70, 150]
def aesD5F : List Nat := [64, 128, 27, 54, 118, 246, 237, 219]
def aesDAE : List Nat := [177, 121, 242, 255, 255, 255, 255, 255]
def sm4D35 : List Nat := [254, 253, 251, 3, 6, 248, 5, 254]

private theorem diff_consts_sound :
    aesD1F = xorCols aesCols (aesMulColsFast 0x1F) ∧
    aesD5F = xorCols aesCols (aesMulColsFast 0x5F) ∧
    aesDAE = xorCols aesCols (aesMulColsFast 0xAE) ∧
    sm4D35 = xorCols sm4Cols (sm4MulColsFast 0x35) := by
  decide

/-! ### J19: 1-Bit & 2-Bit Non-Circulant Ceilings -/

def aes1BitCheck (p : Nat) : Bool :=
  let j := p / 8; let b := p % 8
  let c := flipBit8 aesCols j b
  if f2RankBit 8 c < 8 then true
  else
    decide (f2RankBit 8 (flipBit8 aesD1F j b) ≤ 5) ||
    decide (f2RankBit 8 (flipBit8 aesD5F j b) ≤ 5) ||
    decide (f2RankBit 8 (flipBit8 aesDAE j b) ≤ 5)

def sm41BitCheck (p : Nat) : Bool :=
  let j := p / 8; let b := p % 8
  let c := flipBit8 sm4Cols j b
  if f2RankBit 8 c < 8 then true
  else f2RankBit 8 (flipBit8 sm4D35 j b) == 4

def aes2BitPairCheck (p1 p2 : Nat) : Bool :=
  if p1 ≥ p2 then true
  else
    let j1 := p1 / 8; let b1 := p1 % 8
    let j2 := p2 / 8; let b2 := p2 % 8
    decide (f2RankBit 8 (flipBit8 (flipBit8 aesD1F j1 b1) j2 b2) ≤ 5) ||
    decide (f2RankBit 8 (flipBit8 (flipBit8 aesD5F j1 b1) j2 b2) ≤ 5) ||
    decide (f2RankBit 8 (flipBit8 (flipBit8 aesDAE j1 b1) j2 b2) ≤ 5)

def sm42BitPairCheck (p1 p2 : Nat) : Bool :=
  if p1 ≥ p2 then true
  else
    let j1 := p1 / 8; let b1 := p1 % 8
    let j2 := p2 / 8; let b2 := p2 % 8
    decide (f2RankBit 8 (flipBit8 (flipBit8 sm4D35 j1 b1) j2 b2) ≤ 5)

def aes2BitRowOk (j1 : Nat) : Bool :=
  allPow2 (fun p1 => allPow2 (fun p2 => aes2BitPairCheck p1 p2) 6 0) 3 (j1 * 8)

def sm42BitRowOk (j1 : Nat) : Bool :=
  allPow2 (fun p1 => allPow2 (fun p2 => sm42BitPairCheck p1 p2) 6 0) 3 (j1 * 8)

-- Chunked per-row certificates (≤ 316 rank evaluations each; frees kernel cache per lemma)
private theorem aes2Bit_row0 : aes2BitRowOk 0 = true := by decide
private theorem aes2Bit_row1 : aes2BitRowOk 1 = true := by decide
private theorem aes2Bit_row2 : aes2BitRowOk 2 = true := by decide
private theorem aes2Bit_row3 : aes2BitRowOk 3 = true := by decide
private theorem aes2Bit_row4 : aes2BitRowOk 4 = true := by decide
private theorem aes2Bit_row5 : aes2BitRowOk 5 = true := by decide
private theorem aes2Bit_row6 : aes2BitRowOk 6 = true := by decide
private theorem aes2Bit_row7 : aes2BitRowOk 7 = true := by decide

private theorem sm42Bit_row0 : sm42BitRowOk 0 = true := by decide
private theorem sm42Bit_row1 : sm42BitRowOk 1 = true := by decide
private theorem sm42Bit_row2 : sm42BitRowOk 2 = true := by decide
private theorem sm42Bit_row3 : sm42BitRowOk 3 = true := by decide
private theorem sm42Bit_row4 : sm42BitRowOk 4 = true := by decide
private theorem sm42Bit_row5 : sm42BitRowOk 5 = true := by decide
private theorem sm42Bit_row6 : sm42BitRowOk 6 = true := by decide
private theorem sm42Bit_row7 : sm42BitRowOk 7 = true := by decide

private theorem aes2BitRowOk_all (j1 : Nat) (hj : j1 < 8) : aes2BitRowOk j1 = true := by
  match j1, hj with
  | 0, _ => exact aes2Bit_row0
  | 1, _ => exact aes2Bit_row1
  | 2, _ => exact aes2Bit_row2
  | 3, _ => exact aes2Bit_row3
  | 4, _ => exact aes2Bit_row4
  | 5, _ => exact aes2Bit_row5
  | 6, _ => exact aes2Bit_row6
  | 7, _ => exact aes2Bit_row7
  | _ + 8, hj => omega

private theorem sm42BitRowOk_all (j1 : Nat) (hj : j1 < 8) : sm42BitRowOk j1 = true := by
  match j1, hj with
  | 0, _ => exact sm42Bit_row0
  | 1, _ => exact sm42Bit_row1
  | 2, _ => exact sm42Bit_row2
  | 3, _ => exact sm42Bit_row3
  | 4, _ => exact sm42Bit_row4
  | 5, _ => exact sm42Bit_row5
  | 6, _ => exact sm42Bit_row6
  | 7, _ => exact sm42Bit_row7
  | _ + 8, hj => omega

theorem theorem_J19_1bit_2bit_noncirculant_ceiling :
    (aesD1F = xorCols aesCols (aesMulColsFast 0x1F) ∧
     aesD5F = xorCols aesCols (aesMulColsFast 0x5F) ∧
     aesDAE = xorCols aesCols (aesMulColsFast 0xAE) ∧
     sm4D35 = xorCols sm4Cols (sm4MulColsFast 0x35)) ∧
    (∀ p : Fin 64, aes1BitCheck p.val = true) ∧
    (∀ p : Fin 64, sm41BitCheck p.val = true) ∧
    (∀ p1 p2 : Fin 64, p1.val < p2.val →
      f2RankBit 8 (flipBit8 (flipBit8 aesD1F (p1.val / 8) (p1.val % 8)) (p2.val / 8) (p2.val % 8)) ≤ 5 ∨
      f2RankBit 8 (flipBit8 (flipBit8 aesD5F (p1.val / 8) (p1.val % 8)) (p2.val / 8) (p2.val % 8)) ≤ 5 ∨
      f2RankBit 8 (flipBit8 (flipBit8 aesDAE (p1.val / 8) (p1.val % 8)) (p2.val / 8) (p2.val % 8)) ≤ 5) ∧
    (∀ p1 p2 : Fin 64, p1.val < p2.val →
      f2RankBit 8 (flipBit8 (flipBit8 sm4D35 (p1.val / 8) (p1.val % 8)) (p2.val / 8) (p2.val % 8)) ≤ 5) := by
  refine ⟨diff_consts_sound, ?_, ?_, ?_, ?_⟩
  · intro p
    exact allPow2_sound aes1BitCheck 6 0 (by decide) p.val (Nat.zero_le _) (by have := p.isLt; omega)
  · intro p
    exact allPow2_sound sm41BitCheck 6 0 (by decide) p.val (Nat.zero_le _) (by have := p.isLt; omega)
  · intro p1 p2 hlt
    have hp1lt := p1.isLt; have hp2lt := p2.isLt
    have hj : p1.val / 8 < 8 := by omega
    have hrow := aes2BitRowOk_all (p1.val / 8) hj
    have hp1 := allPow2_sound (fun q1 => allPow2 (fun q2 => aes2BitPairCheck q1 q2) 6 0)
                  3 ((p1.val / 8) * 8) hrow p1.val (by omega) (by omega)
    have hp2 := allPow2_sound (fun q2 => aes2BitPairCheck p1.val q2)
                  6 0 hp1 p2.val (Nat.zero_le _) (by omega)
    simp only [aes2BitPairCheck] at hp2
    have hnge : ¬ (p1.val ≥ p2.val) := by omega
    simp only [hnge, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hp2
    rcases hp2 with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · intro p1 p2 hlt
    have hp1lt := p1.isLt; have hp2lt := p2.isLt
    have hj : p1.val / 8 < 8 := by omega
    have hrow := sm42BitRowOk_all (p1.val / 8) hj
    have hp1 := allPow2_sound (fun q1 => allPow2 (fun q2 => sm42BitPairCheck q1 q2) 6 0)
                  3 ((p1.val / 8) * 8) hrow p1.val (by omega) (by omega)
    have hp2 := allPow2_sound (fun q2 => sm42BitPairCheck p1.val q2)
                  6 0 hp1 p2.val (Nat.zero_le _) (by omega)
    simp only [sm42BitPairCheck] at hp2
    have hnge : ¬ (p1.val ≥ p2.val) := by omega
    simp only [hnge, ↓reduceIte, decide_eq_true_eq] at hp2
    exact hp2

/-! ### J20: 3-Bit Single-Affine `r_flat = 6` Phase Transition -/

def aes3BitCols : List Nat := applyFlips8 aesCols [(0, 1), (3, 4), (5, 6)]
def sm43BitCols : List Nat := applyFlips8 sm4Cols [(0, 0), (2, 6), (3, 5)]

theorem theorem_J20_3bit_single_affine_rflat6_transition :
    (f2RankBit 8 aes3BitCols = 8) ∧
    (∀ α : Fin 256, α.val ≠ 0 → f2RankBit 8 (xorCols aes3BitCols (aesMulColsFast α.val)) ≥ 6) ∧
    (f2RankBit 8 sm43BitCols = 8) ∧
    (∀ α : Fin 256, α.val ≠ 0 → f2RankBit 8 (xorCols sm43BitCols (sm4MulColsFast α.val)) ≥ 6) := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · intro α hα
    have hall := allPow2_sound
      (fun a => (a == 0) || decide (f2RankBit 8 (xorCols aes3BitCols (aesMulColsFast a)) ≥ 6))
      8 0 (by decide) α.val (Nat.zero_le _) (by have := α.isLt; omega)
    simp only [Bool.or_eq_true, nat_beq_iff, decide_eq_true_eq] at hall
    rcases hall with h0 | hge
    · exact absurd h0 hα
    · exact hge
  · intro α hα
    have hall := allPow2_sound
      (fun a => (a == 0) || decide (f2RankBit 8 (xorCols sm43BitCols (sm4MulColsFast a)) ≥ 6))
      8 0 (by decide) α.val (Nat.zero_le _) (by have := α.isLt; omega)
    simp only [Bool.or_eq_true, nat_beq_iff, decide_eq_true_eq] at hall
    rcases hall with h0 | hge
    · exact absurd h0 hα
    · exact hge

/-! ### J21: 2-Bit Symmetric Double-Affine Zero-Leakage (`max_blk ≤ 3`) -/

def aes2BitCols : List Nat := applyFlips8 aesCols [(0, 0), (3, 5)]
def sm42BitCols : List Nat := applyFlips8 sm4Cols [(0, 0), (2, 6)]

def gf256InvNat (x : Nat) : Nat :=
  match x / 16 with
  | 0 => match x % 16 with | 0 => 0 | 1 => 1 | 2 => 141 | 3 => 246 | 4 => 203 | 5 => 82 | 6 => 123 | 7 => 209 | 8 => 232 | 9 => 79 | 10 => 41 | 11 => 192 | 12 => 176 | 13 => 225 | 14 => 229 | 15 => 199 | _ => 0
  | 1 => match x % 16 with | 0 => 116 | 1 => 180 | 2 => 170 | 3 => 75 | 4 => 153 | 5 => 43 | 6 => 96 | 7 => 95 | 8 => 88 | 9 => 63 | 10 => 253 | 11 => 204 | 12 => 255 | 13 => 64 | 14 => 238 | 15 => 178 | _ => 0
  | 2 => match x % 16 with | 0 => 58 | 1 => 110 | 2 => 90 | 3 => 241 | 4 => 85 | 5 => 77 | 6 => 168 | 7 => 201 | 8 => 193 | 9 => 10 | 10 => 152 | 11 => 21 | 12 => 48 | 13 => 68 | 14 => 162 | 15 => 194 | _ => 0
  | 3 => match x % 16 with | 0 => 44 | 1 => 69 | 2 => 146 | 3 => 108 | 4 => 243 | 5 => 57 | 6 => 102 | 7 => 66 | 8 => 242 | 9 => 53 | 10 => 32 | 11 => 111 | 12 => 119 | 13 => 187 | 14 => 89 | 15 => 25 | _ => 0
  | 4 => match x % 16 with | 0 => 29 | 1 => 254 | 2 => 55 | 3 => 103 | 4 => 45 | 5 => 49 | 6 => 245 | 7 => 105 | 8 => 167 | 9 => 100 | 10 => 171 | 11 => 19 | 12 => 84 | 13 => 37 | 14 => 233 | 15 => 9 | _ => 0
  | 5 => match x % 16 with | 0 => 237 | 1 => 92 | 2 => 5 | 3 => 202 | 4 => 76 | 5 => 36 | 6 => 135 | 7 => 191 | 8 => 24 | 9 => 62 | 10 => 34 | 11 => 240 | 12 => 81 | 13 => 236 | 14 => 97 | 15 => 23 | _ => 0
  | 6 => match x % 16 with | 0 => 22 | 1 => 94 | 2 => 175 | 3 => 211 | 4 => 73 | 5 => 166 | 6 => 54 | 7 => 67 | 8 => 244 | 9 => 71 | 10 => 145 | 11 => 223 | 12 => 51 | 13 => 147 | 14 => 33 | 15 => 59 | _ => 0
  | 7 => match x % 16 with | 0 => 121 | 1 => 183 | 2 => 151 | 3 => 133 | 4 => 16 | 5 => 181 | 6 => 186 | 7 => 60 | 8 => 182 | 9 => 112 | 10 => 208 | 11 => 6 | 12 => 161 | 13 => 250 | 14 => 129 | 15 => 130 | _ => 0
  | 8 => match x % 16 with | 0 => 131 | 1 => 126 | 2 => 127 | 3 => 128 | 4 => 150 | 5 => 115 | 6 => 190 | 7 => 86 | 8 => 155 | 9 => 158 | 10 => 149 | 11 => 217 | 12 => 247 | 13 => 2 | 14 => 185 | 15 => 164 | _ => 0
  | 9 => match x % 16 with | 0 => 222 | 1 => 106 | 2 => 50 | 3 => 109 | 4 => 216 | 5 => 138 | 6 => 132 | 7 => 114 | 8 => 42 | 9 => 20 | 10 => 159 | 11 => 136 | 12 => 249 | 13 => 220 | 14 => 137 | 15 => 154 | _ => 0
  | 10 => match x % 16 with | 0 => 251 | 1 => 124 | 2 => 46 | 3 => 195 | 4 => 143 | 5 => 184 | 6 => 101 | 7 => 72 | 8 => 38 | 9 => 200 | 10 => 18 | 11 => 74 | 12 => 206 | 13 => 231 | 14 => 210 | 15 => 98 | _ => 0
  | 11 => match x % 16 with | 0 => 12 | 1 => 224 | 2 => 31 | 3 => 239 | 4 => 17 | 5 => 117 | 6 => 120 | 7 => 113 | 8 => 165 | 9 => 142 | 10 => 118 | 11 => 61 | 12 => 189 | 13 => 188 | 14 => 134 | 15 => 87 | _ => 0
  | 12 => match x % 16 with | 0 => 11 | 1 => 40 | 2 => 47 | 3 => 163 | 4 => 218 | 5 => 212 | 6 => 228 | 7 => 15 | 8 => 169 | 9 => 39 | 10 => 83 | 11 => 4 | 12 => 27 | 13 => 252 | 14 => 172 | 15 => 230 | _ => 0
  | 13 => match x % 16 with | 0 => 122 | 1 => 7 | 2 => 174 | 3 => 99 | 4 => 197 | 5 => 219 | 6 => 226 | 7 => 234 | 8 => 148 | 9 => 139 | 10 => 196 | 11 => 213 | 12 => 157 | 13 => 248 | 14 => 144 | 15 => 107 | _ => 0
  | 14 => match x % 16 with | 0 => 177 | 1 => 13 | 2 => 214 | 3 => 235 | 4 => 198 | 5 => 14 | 6 => 207 | 7 => 173 | 8 => 8 | 9 => 78 | 10 => 215 | 11 => 227 | 12 => 93 | 13 => 80 | 14 => 30 | 15 => 179 | _ => 0
  | 15 => match x % 16 with | 0 => 91 | 1 => 35 | 2 => 56 | 3 => 52 | 4 => 104 | 5 => 70 | 6 => 3 | 7 => 140 | 8 => 221 | 9 => 156 | 10 => 125 | 11 => 160 | 12 => 205 | 13 => 26 | 14 => 65 | 15 => 28 | _ => 0
  | _ => 0

def sm4InvNat (x : Nat) : Nat :=
  match x / 16 with
  | 0 => match x % 16 with | 0 => 0 | 1 => 1 | 2 => 250 | 3 => 172 | 4 => 125 | 5 => 100 | 6 => 86 | 7 => 149 | 8 => 196 | 9 => 115 | 10 => 50 | 11 => 224 | 12 => 43 | 13 => 118 | 14 => 176 | 15 => 143 | _ => 0
  | 1 => match x % 16 with | 0 => 98 | 1 => 214 | 2 => 195 | 3 => 244 | 4 => 25 | 5 => 238 | 6 => 112 | 7 => 129 | 8 => 239 | 9 => 20 | 10 => 59 | 11 => 130 | 12 => 88 | 13 => 243 | 14 => 189 | 15 => 97 | _ => 0
  | 2 => match x % 16 with | 0 => 49 | 1 => 140 | 2 => 107 | 3 => 132 | 4 => 155 | 5 => 169 | 6 => 122 | 7 => 81 | 8 => 246 | 9 => 240 | 10 => 119 | 11 => 12 | 12 => 56 | 13 => 126 | 14 => 186 | 15 => 117 | _ => 0
  | 3 => match x % 16 with | 0 => 141 | 1 => 32 | 2 => 10 | 3 => 225 | 4 => 231 | 5 => 255 | 6 => 65 | 7 => 227 | 8 => 44 | 9 => 127 | 10 => 131 | 11 => 26 | 12 => 164 | 13 => 76 | 14 => 202 | 15 => 90 | _ => 0
  | 4 => match x % 16 with | 0 => 226 | 1 => 54 | 2 => 70 | 3 => 150 | 4 => 207 | 5 => 204 | 6 => 66 | 7 => 151 | 8 => 183 | 9 => 158 | 10 => 174 | 11 => 134 | 12 => 61 | 13 => 165 | 14 => 210 | 15 => 146 | _ => 0
  | 5 => match x % 16 with | 0 => 123 | 1 => 39 | 2 => 120 | 3 => 179 | 4 => 193 | 5 => 95 | 6 => 6 | 7 => 148 | 8 => 28 | 9 => 242 | 10 => 63 | 11 => 203 | 12 => 93 | 13 => 92 | 14 => 192 | 15 => 85 | _ => 0
  | 6 => match x % 16 with | 0 => 188 | 1 => 31 | 2 => 16 | 3 => 215 | 4 => 5 | 5 => 124 | 6 => 138 | 7 => 111 | 8 => 137 | 9 => 156 | 10 => 133 | 11 => 34 | 12 => 218 | 13 => 216 | 14 => 139 | 15 => 103 | _ => 0
  | 7 => match x % 16 with | 0 => 22 | 1 => 128 | 2 => 197 | 3 => 9 | 4 => 187 | 5 => 47 | 6 => 13 | 7 => 42 | 8 => 82 | 9 => 178 | 10 => 38 | 11 => 80 | 12 => 101 | 13 => 4 | 14 => 45 | 15 => 57 | _ => 0
  | 8 => match x % 16 with | 0 => 113 | 1 => 23 | 2 => 27 | 3 => 58 | 4 => 35 | 5 => 106 | 6 => 75 | 7 => 175 | 8 => 157 | 9 => 104 | 10 => 102 | 11 => 110 | 12 => 33 | 13 => 48 | 14 => 177 | 15 => 15 | _ => 0
  | 9 => match x % 16 with | 0 => 161 | 1 => 198 | 2 => 79 | 3 => 211 | 4 => 87 | 5 => 7 | 6 => 67 | 7 => 71 | 8 => 228 | 9 => 181 | 10 => 168 | 11 => 36 | 12 => 105 | 13 => 136 | 14 => 73 | 15 => 182 | _ => 0
  | 10 => match x % 16 with | 0 => 199 | 1 => 144 | 2 => 233 | 3 => 166 | 4 => 60 | 5 => 77 | 6 => 163 | 7 => 232 | 8 => 154 | 9 => 37 | 10 => 213 | 11 => 185 | 12 => 3 | 13 => 251 | 14 => 74 | 15 => 135 | _ => 0
  | 11 => match x % 16 with | 0 => 14 | 1 => 142 | 2 => 121 | 3 => 83 | 4 => 229 | 5 => 153 | 6 => 159 | 7 => 72 | 8 => 212 | 9 => 171 | 10 => 46 | 11 => 116 | 12 => 96 | 13 => 30 | 14 => 208 | 15 => 220 | _ => 0
  | 12 => match x % 16 with | 0 => 94 | 1 => 84 | 2 => 245 | 3 => 18 | 4 => 8 | 5 => 114 | 6 => 145 | 7 => 160 | 8 => 248 | 9 => 222 | 10 => 62 | 11 => 91 | 12 => 69 | 13 => 206 | 14 => 205 | 15 => 68 | _ => 0
  | 13 => match x % 16 with | 0 => 190 | 1 => 221 | 2 => 78 | 3 => 147 | 4 => 184 | 5 => 170 | 6 => 17 | 7 => 99 | 8 => 109 | 9 => 219 | 10 => 108 | 11 => 217 | 12 => 191 | 13 => 209 | 14 => 201 | 15 => 249 | _ => 0
  | 14 => match x % 16 with | 0 => 11 | 1 => 51 | 2 => 64 | 3 => 55 | 4 => 152 | 5 => 180 | 6 => 254 | 7 => 52 | 8 => 167 | 9 => 162 | 10 => 237 | 11 => 253 | 12 => 252 | 13 => 234 | 14 => 21 | 15 => 24 | _ => 0
  | 15 => match x % 16 with | 0 => 41 | 1 => 247 | 2 => 89 | 3 => 29 | 4 => 19 | 5 => 194 | 6 => 40 | 7 => 241 | 8 => 200 | 9 => 223 | 10 => 2 | 11 => 173 | 12 => 236 | 13 => 235 | 14 => 230 | 15 => 53 | _ => 0
  | _ => 0

def aes2QuotNat (x : Nat) : Nat :=
  match x / 16 with
  | 0 => match x % 16 with | 0 => 0 | 1 => 30 | 2 => 31 | 3 => 233 | 4 => 31 | 5 => 77 | 6 => 31 | 7 => 206 | 8 => 27 | 9 => 115 | 10 => 72 | 11 => 172 | 12 => 238 | 13 => 193 | 14 => 160 | 15 => 75 | _ => 0
  | 1 => match x % 16 with | 0 => 123 | 1 => 186 | 2 => 57 | 3 => 112 | 4 => 193 | 5 => 167 | 6 => 168 | 7 => 183 | 8 => 91 | 9 => 193 | 10 => 140 | 11 => 246 | 12 => 248 | 13 => 93 | 14 => 79 | 15 => 81 | _ => 0
  | 2 => match x % 16 with | 0 => 73 | 1 => 60 | 2 => 139 | 3 => 62 | 4 => 42 | 5 => 218 | 6 => 41 | 7 => 12 | 8 => 253 | 9 => 121 | 10 => 206 | 11 => 220 | 12 => 36 | 13 => 206 | 14 => 153 | 15 => 45 | _ => 0
  | 3 => match x % 16 with | 0 => 174 | 1 => 17 | 2 => 95 | 3 => 109 | 4 => 30 | 5 => 30 | 6 => 210 | 7 => 154 | 8 => 67 | 9 => 131 | 10 => 169 | 11 => 125 | 12 => 233 | 13 => 59 | 14 => 135 | 15 => 233 | _ => 0
  | 4 => match x % 16 with | 0 => 80 | 1 => 44 | 2 => 194 | 3 => 153 | 4 => 68 | 5 => 124 | 6 => 30 | 7 => 30 | 8 => 137 | 9 => 100 | 10 => 23 | 11 => 156 | 12 => 78 | 13 => 171 | 14 => 51 | 15 => 109 | _ => 0
  | 5 => match x % 16 with | 0 => 174 | 1 => 163 | 2 => 40 | 3 => 158 | 4 => 72 | 5 => 37 | 6 => 95 | 7 => 244 | 8 => 83 | 9 => 103 | 10 => 254 | 11 => 33 | 12 => 208 | 13 => 154 | 14 => 72 | 15 => 230 | _ => 0
  | 6 => match x % 16 with | 0 => 174 | 1 => 216 | 2 => 84 | 3 => 97 | 4 => 95 | 5 => 247 | 6 => 1 | 7 => 161 | 8 => 183 | 9 => 38 | 10 => 154 | 11 => 5 | 12 => 232 | 13 => 153 | 14 => 148 | 15 => 165 | _ => 0
  | 7 => match x % 16 with | 0 => 236 | 1 => 107 | 2 => 30 | 3 => 30 | 4 => 126 | 5 => 141 | 6 => 192 | 7 => 238 | 8 => 159 | 9 => 209 | 10 => 129 | 11 => 238 | 12 => 109 | 13 => 215 | 14 => 195 | 15 => 183 | _ => 0
  | 8 => match x % 16 with | 0 => 209 | 1 => 160 | 2 => 72 | 3 => 240 | 4 => 138 | 5 => 137 | 6 => 11 | 7 => 9 | 8 => 72 | 9 => 142 | 10 => 22 | 11 => 132 | 12 => 50 | 13 => 106 | 14 => 14 | 15 => 160 | _ => 0
  | 9 => match x % 16 with | 0 => 174 | 1 => 42 | 2 => 52 | 3 => 164 | 4 => 171 | 5 => 90 | 6 => 217 | 7 => 38 | 8 => 23 | 9 => 163 | 10 => 36 | 11 => 235 | 12 => 5 | 13 => 175 | 14 => 207 | 15 => 148 | _ => 0
  | 10 => match x % 16 with | 0 => 174 | 1 => 82 | 2 => 255 | 3 => 69 | 4 => 40 | 5 => 10 | 6 => 84 | 7 => 47 | 8 => 228 | 9 => 66 | 10 => 119 | 11 => 197 | 12 => 247 | 13 => 162 | 14 => 78 | 15 => 199 | _ => 0
  | 11 => match x % 16 with | 0 => 198 | 1 => 71 | 2 => 245 | 3 => 108 | 4 => 115 | 5 => 42 | 6 => 36 | 7 => 144 | 8 => 201 | 9 => 77 | 10 => 224 | 11 => 241 | 12 => 77 | 13 => 115 | 14 => 191 | 15 => 222 | _ => 0
  | 12 => match x % 16 with | 0 => 174 | 1 => 168 | 2 => 134 | 3 => 157 | 4 => 84 | 5 => 140 | 6 => 178 | 7 => 204 | 8 => 163 | 9 => 247 | 10 => 223 | 11 => 246 | 12 => 76 | 13 => 137 | 14 => 190 | 15 => 48 | _ => 0
  | 13 => match x % 16 with | 0 => 246 | 1 => 88 | 2 => 23 | 3 => 65 | 4 => 32 | 5 => 111 | 6 => 72 | 7 => 168 | 8 => 179 | 9 => 171 | 10 => 25 | 11 => 4 | 12 => 72 | 13 => 19 | 14 => 54 | 15 => 140 | _ => 0
  | 14 => match x % 16 with | 0 => 143 | 1 => 136 | 2 => 78 | 3 => 180 | 4 => 55 | 5 => 146 | 6 => 120 | 7 => 63 | 8 => 181 | 9 => 46 | 10 => 21 | 11 => 114 | 12 => 86 | 13 => 39 | 14 => 8 | 15 => 74 | _ => 0
  | 15 => match x % 16 with | 0 => 174 | 1 => 148 | 2 => 35 | 3 => 203 | 4 => 196 | 5 => 18 | 6 => 40 | 7 => 5 | 8 => 116 | 9 => 209 | 10 => 102 | 11 => 173 | 12 => 128 | 13 => 24 | 14 => 38 | 15 => 176 | _ => 0
  | _ => 0

def sm42QuotNat (x : Nat) : Nat :=
  match x / 16 with
  | 0 => match x % 16 with | 0 => 0 | 1 => 202 | 2 => 177 | 3 => 152 | 4 => 156 | 5 => 33 | 6 => 135 | 7 => 65 | 8 => 140 | 9 => 41 | 10 => 228 | 11 => 213 | 12 => 47 | 13 => 77 | 14 => 29 | 15 => 167 | _ => 0
  | 1 => match x % 16 with | 0 => 140 | 1 => 209 | 2 => 109 | 3 => 15 | 4 => 237 | 5 => 247 | 6 => 143 | 7 => 80 | 8 => 140 | 9 => 63 | 10 => 164 | 11 => 81 | 12 => 85 | 13 => 185 | 14 => 234 | 15 => 136 | _ => 0
  | 2 => match x % 16 with | 0 => 181 | 1 => 123 | 2 => 7 | 3 => 119 | 4 => 137 | 5 => 161 | 6 => 48 | 7 => 226 | 8 => 184 | 9 => 31 | 10 => 242 | 11 => 39 | 12 => 104 | 13 => 169 | 14 => 124 | 15 => 208 | _ => 0
  | 3 => match x % 16 with | 0 => 162 | 1 => 21 | 2 => 43 | 3 => 230 | 4 => 16 | 5 => 37 | 6 => 213 | 7 => 194 | 8 => 231 | 9 => 203 | 10 => 53 | 11 => 74 | 12 => 139 | 13 => 213 | 14 => 248 | 15 => 241 | _ => 0
  | 4 => match x % 16 with | 0 => 181 | 1 => 46 | 2 => 154 | 3 => 61 | 4 => 169 | 5 => 238 | 6 => 139 | 7 => 18 | 8 => 109 | 9 => 45 | 10 => 204 | 11 => 50 | 12 => 138 | 13 => 70 | 14 => 118 | 15 => 2 | _ => 0
  | 5 => match x % 16 with | 0 => 184 | 1 => 14 | 2 => 28 | 3 => 134 | 4 => 101 | 5 => 177 | 6 => 94 | 7 => 177 | 8 => 53 | 9 => 156 | 10 => 109 | 11 => 86 | 12 => 208 | 13 => 156 | 14 => 87 | 15 => 105 | _ => 0
  | 6 => match x % 16 with | 0 => 181 | 1 => 11 | 2 => 53 | 3 => 197 | 4 => 158 | 5 => 223 | 6 => 96 | 7 => 210 | 8 => 176 | 9 => 169 | 10 => 79 | 11 => 232 | 12 => 49 | 13 => 133 | 14 => 179 | 15 => 68 | _ => 0
  | 7 => match x % 16 with | 0 => 40 | 1 => 42 | 2 => 180 | 3 => 208 | 4 => 173 | 5 => 29 | 6 => 64 | 7 => 130 | 8 => 184 | 9 => 193 | 10 => 139 | 11 => 29 | 12 => 171 | 13 => 218 | 14 => 187 | 15 => 17 | _ => 0
  | 8 => match x % 16 with | 0 => 198 | 1 => 34 | 2 => 24 | 3 => 180 | 4 => 38 | 5 => 27 | 6 => 91 | 7 => 193 | 8 => 184 | 9 => 229 | 10 => 53 | 11 => 33 | 12 => 207 | 13 => 63 | 14 => 33 | 15 => 35 | _ => 0
  | 9 => match x % 16 with | 0 => 40 | 1 => 120 | 2 => 179 | 3 => 166 | 4 => 63 | 5 => 235 | 6 => 47 | 7 => 191 | 8 => 163 | 9 => 254 | 10 => 47 | 11 => 75 | 12 => 238 | 13 => 220 | 14 => 70 | 15 => 158 | _ => 0
  | 10 => match x % 16 with | 0 => 184 | 1 => 56 | 2 => 82 | 3 => 178 | 4 => 55 | 5 => 253 | 6 => 140 | 7 => 125 | 8 => 216 | 9 => 221 | 10 => 250 | 11 => 240 | 12 => 2 | 13 => 174 | 14 => 140 | 15 => 68 | _ => 0
  | 11 => match x % 16 with | 0 => 53 | 1 => 219 | 2 => 105 | 3 => 147 | 4 => 108 | 5 => 42 | 6 => 140 | 7 => 46 | 8 => 188 | 9 => 138 | 10 => 154 | 11 => 65 | 12 => 65 | 13 => 59 | 14 => 140 | 15 => 114 | _ => 0
  | 12 => match x % 16 with | 0 => 68 | 1 => 144 | 2 => 20 | 3 => 10 | 4 => 42 | 5 => 121 | 6 => 225 | 7 => 249 | 8 => 76 | 9 => 48 | 10 => 243 | 11 => 226 | 12 => 183 | 13 => 126 | 14 => 32 | 15 => 124 | _ => 0
  | 13 => match x % 16 with | 0 => 186 | 1 => 122 | 2 => 53 | 3 => 70 | 4 => 23 | 5 => 141 | 6 => 168 | 7 => 8 | 8 => 184 | 9 => 238 | 10 => 129 | 11 => 106 | 12 => 4 | 13 => 36 | 14 => 110 | 15 => 37 | _ => 0
  | 14 => match x % 16 with | 0 => 40 | 1 => 124 | 2 => 224 | 3 => 2 | 4 => 152 | 5 => 97 | 6 => 12 | 7 => 152 | 8 => 53 | 9 => 81 | 10 => 37 | 11 => 58 | 12 => 226 | 13 => 105 | 14 => 192 | 15 => 48 | _ => 0
  | 15 => match x % 16 with | 0 => 184 | 1 => 180 | 2 => 81 | 3 => 102 | 4 => 116 | 5 => 138 | 6 => 46 | 7 => 113 | 8 => 154 | 9 => 52 | 10 => 54 | 11 => 158 | 12 => 179 | 13 => 72 | 14 => 193 | 15 => 195 | _ => 0
  | _ => 0

structure Spec4 where
  alpha : Nat
  k1 : Nat
  k2 : Nat
  u1 : Nat
  u2 : Nat

structure Spec8 where
  alpha : Nat
  k1 : Nat
  k2 : Nat
  k3 : Nat
  u1 : Nat
  u2 : Nat
  u3 : Nat

def aes2Specs4_b0 : List Spec4 := [
  ⟨5, 107, 156, 220, 218⟩,
  ⟨23, 74, 152, 33, 166⟩,
  ⟨31, 2, 4, 62, 124⟩,
  ⟨36, 44, 154, 71, 152⟩,
  ⟨38, 105, 151, 226, 34⟩,
  ⟨40, 82, 164, 8, 16⟩,
  ⟨42, 36, 145, 159, 96⟩,
  ⟨77, 5, 185, 98, 91⟩,
  ⟨78, 76, 174, 99, 246⟩,
  ⟨84, 98, 166, 26, 46⟩
]
def aes2Specs4_b1 : List Spec4 := [
  ⟨95, 50, 86, 44, 116⟩,
  ⟨109, 51, 79, 50, 67⟩,
  ⟨115, 9, 180, 198, 225⟩,
  ⟨137, 72, 133, 31, 237⟩,
  ⟨140, 26, 197, 23, 42⟩,
  ⟨148, 110, 159, 190, 250⟩,
  ⟨153, 46, 67, 121, 231⟩,
  ⟨154, 55, 93, 78, 140⟩,
  ⟨160, 14, 129, 154, 145⟩,
  ⟨163, 81, 153, 40, 184⟩
]
def aes2Specs4_b2 : List Spec4 := [
  ⟨168, 22, 193, 179, 86⟩,
  ⟨171, 77, 148, 125, 2⟩,
  ⟨183, 23, 104, 173, 252⟩,
  ⟨193, 13, 20, 186, 141⟩,
  ⟨206, 7, 42, 92, 5⟩,
  ⟨209, 121, 128, 19, 143⟩,
  ⟨233, 3, 60, 32, 182⟩,
  ⟨238, 12, 119, 164, 137⟩,
  ⟨246, 27, 203, 9, 176⟩,
  ⟨247, 101, 172, 70, 200⟩
]
def aes2Specs8 : List Spec8 := [
  ⟨30, 1, 52, 70, 30, 110, 133⟩,
  ⟨72, 10, 84, 130, 230, 74, 177⟩,
  ⟨174, 48, 80, 144, 18, 54, 126⟩
]

def sm42Specs4_b0 : List Spec4 := [
  ⟨2, 79, 172, 158, 173⟩,
  ⟨29, 14, 117, 166, 146⟩,
  ⟨33, 5, 139, 165, 230⟩,
  ⟨37, 53, 223, 96, 199⟩,
  ⟨40, 112, 144, 55, 89⟩,
  ⟨42, 113, 181, 253, 133⟩,
  ⟨46, 65, 183, 56, 18⟩,
  ⟨47, 12, 150, 49, 161⟩,
  ⟨48, 38, 201, 129, 131⟩,
  ⟨63, 25, 141, 40, 30⟩,
  ⟨65, 7, 187, 50, 35⟩
]
def sm42Specs4_b1 : List Spec4 := [
  ⟨68, 111, 175, 231, 240⟩,
  ⟨70, 77, 158, 9, 255⟩,
  ⟨81, 27, 233, 191, 250⟩,
  ⟨105, 95, 178, 34, 183⟩,
  ⟨109, 18, 72, 43, 172⟩,
  ⟨124, 46, 207, 223, 123⟩,
  ⟨138, 76, 185, 195, 180⟩,
  ⟨139, 60, 70, 244, 10⟩,
  ⟨152, 3, 228, 93, 1⟩,
  ⟨154, 66, 186, 101, 233⟩,
  ⟨156, 4, 89, 111, 218⟩
]
def sm42Specs4_b2 : List Spec4 := [
  ⟨158, 100, 159, 228, 53⟩,
  ⟨169, 45, 68, 130, 157⟩,
  ⟨177, 2, 85, 151, 235⟩,
  ⟨179, 110, 146, 45, 206⟩,
  ⟨180, 114, 131, 160, 184⟩,
  ⟨181, 32, 64, 121, 242⟩,
  ⟨193, 121, 135, 163, 215⟩,
  ⟨208, 47, 92, 21, 127⟩,
  ⟨213, 11, 54, 3, 61⟩,
  ⟨226, 39, 203, 75, 20⟩,
  ⟨238, 69, 156, 87, 104⟩
]
def sm42Specs8 : List Spec8 := [
  ⟨53, 58, 88, 138, 12, 16, 44⟩,
  ⟨140, 8, 16, 166, 94, 188, 100⟩,
  ⟨184, 40, 80, 136, 39, 78, 187⟩
]

def aes2AlphasLe6 : List Nat := [5, 23, 30, 31, 36, 38, 40, 42, 72, 77, 78, 84, 95, 109, 115, 137, 140, 148, 153, 154, 160, 163, 168, 171, 174, 183, 193, 206, 209, 233, 238, 246, 247]
def sm42AlphasLe6 : List Nat := [2, 29, 33, 37, 40, 42, 46, 47, 48, 53, 63, 65, 68, 70, 81, 105, 109, 124, 138, 139, 140, 152, 154, 156, 158, 169, 177, 179, 180, 181, 184, 193, 208, 213, 226, 238]

def isMin4 (y u1 u2 : Nat) : Bool :=
  let y1 := xor8 y u1
  let y2 := xor8 y u2
  let y3 := xor8 y1 u2
  Nat.ble y y1 && Nat.ble y y2 && Nat.ble y y3

def check4Coset (invFn qFn : Nat → Nat) (u1 u2 y : Nat) : Bool :=
  if isMin4 y u1 u2 then
    let z0 := invFn y
    let z1 := invFn (xor8 y u1)
    let z2 := invFn (xor8 y u2)
    let z3 := invFn (xor8 (xor8 y u1) u2)
    let q1 := qFn (xor8 z1 z0)
    let q2 := qFn (xor8 z2 z0)
    let q3 := qFn (xor8 z3 z0)
    (q1 != q2) || (q1 != q3)
  else true

def verifySpec4 (mulColsFn : Nat → List Nat) (cols : List Nat) (invFn qFn : Nat → Nat) (s : Spec4) : Bool :=
  let diff := xorCols cols (mulColsFn s.alpha)
  (f2RankBit 8 diff == 6) &&
  (applyCols8 diff s.k1 == 0) &&
  (applyCols8 diff s.k2 == 0) &&
  (applyCols8 cols s.k1 == s.u1) &&
  (applyCols8 cols s.k2 == s.u2) &&
  (f2RankBit 8 [s.u1, s.u2] == 2) &&
  allPow2 (check4Coset invFn qFn s.u1 s.u2) 8 0

def isMin8 (y u1 u2 u3 : Nat) : Bool :=
  let y1 := xor8 y u1; let y2 := xor8 y u2; let y3 := xor8 y1 u2
  let y4 := xor8 y u3; let y5 := xor8 y1 u3; let y6 := xor8 y2 u3; let y7 := xor8 y3 u3
  Nat.ble y y1 && Nat.ble y y2 && Nat.ble y y3 && (y ≤ y4) && (y ≤ y5) && (y ≤ y6) && (y ≤ y7)

def noTripleEq : List Nat → Bool
  | [] => true
  | q :: rest =>
      let cnt := rest.foldl (fun acc x => if x == q then acc + 1 else acc) 1
      Nat.blt cnt 3 && noTripleEq rest

def check8Pivot (qFn : Nat → Nat) (z0 : Nat) (zs : List Nat) : Bool :=
  noTripleEq (zs.map fun z => qFn (xor8 z z0))

def check8Coset (invFn qFn : Nat → Nat) (u1 u2 u3 y : Nat) : Bool :=
  if isMin8 y u1 u2 u3 then
    let y1 := xor8 y u1; let y2 := xor8 y u2; let y3 := xor8 y1 u2
    let y4 := xor8 y u3; let y5 := xor8 y1 u3; let y6 := xor8 y2 u3; let y7 := xor8 y3 u3
    let z0 := invFn y;  let z1 := invFn y1; let z2 := invFn y2; let z3 := invFn y3
    let z4 := invFn y4; let z5 := invFn y5; let z6 := invFn y6; let z7 := invFn y7
    check8Pivot qFn z0 [z1, z2, z3, z4, z5, z6, z7] &&
    check8Pivot qFn z1 [z2, z3, z4, z5, z6, z7] &&
    check8Pivot qFn z2 [z3, z4, z5, z6, z7] &&
    check8Pivot qFn z3 [z4, z5, z6, z7] &&
    check8Pivot qFn z4 [z5, z6, z7]
  else true

def verifySpec8 (mulColsFn : Nat → List Nat) (cols : List Nat) (invFn qFn : Nat → Nat) (s : Spec8) : Bool :=
  let diff := xorCols cols (mulColsFn s.alpha)
  (f2RankBit 8 diff == 5) &&
  (applyCols8 diff s.k1 == 0) &&
  (applyCols8 diff s.k2 == 0) &&
  (applyCols8 diff s.k3 == 0) &&
  (applyCols8 cols s.k1 == s.u1) &&
  (applyCols8 cols s.k2 == s.u2) &&
  (applyCols8 cols s.k3 == s.u3) &&
  (f2RankBit 8 [s.u1, s.u2, s.u3] == 3) &&
  allPow2 (check8Coset invFn qFn s.u1 s.u2 s.u3) 8 0

-- Chunked J21 sub-certificates (frees kernel cache per batch)
private theorem aes2_s4_ok_b0 : aes2Specs4_b0.all (verifySpec4 aesMulColsFast aes2BitCols gf256InvNat aes2QuotNat) = true := by decide
private theorem aes2_s4_ok_b1 : aes2Specs4_b1.all (verifySpec4 aesMulColsFast aes2BitCols gf256InvNat aes2QuotNat) = true := by decide
private theorem aes2_s4_ok_b2 : aes2Specs4_b2.all (verifySpec4 aesMulColsFast aes2BitCols gf256InvNat aes2QuotNat) = true := by decide
private theorem aes2_s8_ok    : aes2Specs8.all    (verifySpec8 aesMulColsFast aes2BitCols gf256InvNat aes2QuotNat) = true := by decide

private theorem sm42_s4_ok_b0 : sm42Specs4_b0.all (verifySpec4 sm4MulColsFast sm42BitCols sm4InvNat sm42QuotNat) = true := by decide
private theorem sm42_s4_ok_b1 : sm42Specs4_b1.all (verifySpec4 sm4MulColsFast sm42BitCols sm4InvNat sm42QuotNat) = true := by decide
private theorem sm42_s4_ok_b2 : sm42Specs4_b2.all (verifySpec4 sm4MulColsFast sm42BitCols sm4InvNat sm42QuotNat) = true := by decide
private theorem sm42_s8_ok    : sm42Specs8.all    (verifySpec8 sm4MulColsFast sm42BitCols sm4InvNat sm42QuotNat) = true := by decide

private theorem aes2_specs_cover_alphas :
    aes2AlphasLe6.all (fun a =>
      aes2Specs4_b0.any (fun s => s.alpha == a) ||
      aes2Specs4_b1.any (fun s => s.alpha == a) ||
      aes2Specs4_b2.any (fun s => s.alpha == a) ||
      aes2Specs8.any    (fun s => s.alpha == a)) = true := by decide

private theorem sm42_specs_cover_alphas :
    sm42AlphasLe6.all (fun a =>
      sm42Specs4_b0.any (fun s => s.alpha == a) ||
      sm42Specs4_b1.any (fun s => s.alpha == a) ||
      sm42Specs4_b2.any (fun s => s.alpha == a) ||
      sm42Specs8.any    (fun s => s.alpha == a)) = true := by decide

theorem theorem_J21_2bit_double_affine_zero_leakage :
    -- (1) Full kernel certification of inverse & quotient tables on GF(2^8)
    (∀ x : Fin 256, x.val ≠ 0 → aesMulNat x.val (gf256InvNat x.val) = 1) ∧
    (∀ x : Fin 256, x.val ≠ 0 → sm4MulNat x.val (sm4InvNat x.val) = 1) ∧
    (∀ d : Fin 256, d.val ≠ 0 → aes2QuotNat d.val = aesMulNat (applyCols8 aes2BitCols d.val) (gf256InvNat d.val)) ∧
    (∀ d : Fin 256, d.val ≠ 0 → sm42QuotNat d.val = sm4MulNat (applyCols8 sm42BitCols d.val) (sm4InvNat d.val)) ∧
    -- (2) Invertibility & r_flat = 5 lower bound for both 2-bit witnesses
    (f2RankBit 8 aes2BitCols = 8) ∧
    (∀ α : Fin 256, α.val ≠ 0 → f2RankBit 8 (xorCols aes2BitCols (aesMulColsFast α.val)) ≥ 5) ∧
    (f2RankBit 8 sm42BitCols = 8) ∧
    (∀ α : Fin 256, α.val ≠ 0 → f2RankBit 8 (xorCols sm42BitCols (sm4MulColsFast α.val)) ≥ 5) ∧
    -- (3) Exact completeness of rank ≤ 6 alpha lists (all others have |ker| ≤ 2 < 4)
    (∀ α : Fin 256, α.val ≠ 0 → f2RankBit 8 (xorCols aes2BitCols (aesMulColsFast α.val)) ≤ 6 → α.val ∈ aes2AlphasLe6) ∧
    (∀ α : Fin 256, α.val ≠ 0 → f2RankBit 8 (xorCols sm42BitCols (sm4MulColsFast α.val)) ≤ 6 → α.val ∈ sm42AlphasLe6) ∧
    -- (4) Exact basis + zero size-≥-4 double-affine block certification across ALL rank ≤ 6 subspaces
    (aes2Specs4_b0.all (verifySpec4 aesMulColsFast aes2BitCols gf256InvNat aes2QuotNat) = true ∧
     aes2Specs4_b1.all (verifySpec4 aesMulColsFast aes2BitCols gf256InvNat aes2QuotNat) = true ∧
     aes2Specs4_b2.all (verifySpec4 aesMulColsFast aes2BitCols gf256InvNat aes2QuotNat) = true ∧
     aes2Specs8.all    (verifySpec8 aesMulColsFast aes2BitCols gf256InvNat aes2QuotNat) = true ∧
     aes2AlphasLe6.all (fun a =>
       aes2Specs4_b0.any (fun s => s.alpha == a) ||
       aes2Specs4_b1.any (fun s => s.alpha == a) ||
       aes2Specs4_b2.any (fun s => s.alpha == a) ||
       aes2Specs8.any    (fun s => s.alpha == a)) = true) ∧
    (sm42Specs4_b0.all (verifySpec4 sm4MulColsFast sm42BitCols sm4InvNat sm42QuotNat) = true ∧
     sm42Specs4_b1.all (verifySpec4 sm4MulColsFast sm42BitCols sm4InvNat sm42QuotNat) = true ∧
     sm42Specs4_b2.all (verifySpec4 sm4MulColsFast sm42BitCols sm4InvNat sm42QuotNat) = true ∧
     sm42Specs8.all    (verifySpec8 sm4MulColsFast sm42BitCols sm4InvNat sm42QuotNat) = true ∧
     sm42AlphasLe6.all (fun a =>
       sm42Specs4_b0.any (fun s => s.alpha == a) ||
       sm42Specs4_b1.any (fun s => s.alpha == a) ||
       sm42Specs4_b2.any (fun s => s.alpha == a) ||
       sm42Specs8.any    (fun s => s.alpha == a)) = true) := by
  refine ⟨?_, ?_, ?_, ?_, by decide, ?_, by decide, ?_, ?_, ?_,
          ⟨aes2_s4_ok_b0, aes2_s4_ok_b1, aes2_s4_ok_b2, aes2_s8_ok, aes2_specs_cover_alphas⟩,
          ⟨sm42_s4_ok_b0, sm42_s4_ok_b1, sm42_s4_ok_b2, sm42_s8_ok, sm42_specs_cover_alphas⟩⟩
  · intro x hx
    have hall := allPow2_sound (fun n => (n == 0) || (aesMulNat n (gf256InvNat n) == 1))
      8 0 (by decide) x.val (Nat.zero_le _) x.isLt
    simp only [Bool.or_eq_true, nat_beq_iff] at hall
    rcases hall with h0 | h1
    · exact absurd h0 hx
    · exact h1
  · intro x hx
    have hall := allPow2_sound (fun n => (n == 0) || (sm4MulNat n (sm4InvNat n) == 1))
      8 0 (by decide) x.val (Nat.zero_le _) x.isLt
    simp only [Bool.or_eq_true, nat_beq_iff] at hall
    rcases hall with h0 | h1
    · exact absurd h0 hx
    · exact h1
  · intro d hd
    have hall := allPow2_sound (fun n => (n == 0) || (aes2QuotNat n == aesMulNat (applyCols8 aes2BitCols n) (gf256InvNat n)))
      8 0 (by decide) d.val (Nat.zero_le _) d.isLt
    simp only [Bool.or_eq_true, nat_beq_iff] at hall
    rcases hall with h0 | h1
    · exact absurd h0 hd
    · exact h1
  · intro d hd
    have hall := allPow2_sound (fun n => (n == 0) || (sm42QuotNat n == sm4MulNat (applyCols8 sm42BitCols n) (sm4InvNat n)))
      8 0 (by decide) d.val (Nat.zero_le _) d.isLt
    simp only [Bool.or_eq_true, nat_beq_iff] at hall
    rcases hall with h0 | h1
    · exact absurd h0 hd
    · exact h1
  · intro α hα
    have hall := allPow2_sound
      (fun a => (a == 0) || decide (f2RankBit 8 (xorCols aes2BitCols (aesMulColsFast a)) ≥ 5))
      8 0 (by decide) α.val (Nat.zero_le _) α.isLt
    simp only [Bool.or_eq_true, nat_beq_iff, decide_eq_true_eq] at hall
    rcases hall with h0 | hge
    · exact absurd h0 hα
    · exact hge
  · intro α hα
    have hall := allPow2_sound
      (fun a => (a == 0) || decide (f2RankBit 8 (xorCols sm42BitCols (sm4MulColsFast a)) ≥ 5))
      8 0 (by decide) α.val (Nat.zero_le _) α.isLt
    simp only [Bool.or_eq_true, nat_beq_iff, decide_eq_true_eq] at hall
    rcases hall with h0 | hge
    · exact absurd h0 hα
    · exact hge
  · intro α hα hle
    have hall := allPow2_sound
      (fun a => (a == 0) || decide (f2RankBit 8 (xorCols aes2BitCols (aesMulColsFast a)) > 6) || memNat a aes2AlphasLe6)
      8 0 (by decide) α.val (Nat.zero_le _) α.isLt
    simp only [Bool.or_eq_true, nat_beq_iff, decide_eq_true_eq] at hall
    rcases hall with (h0 | hgt) | hmem
    · exact absurd h0 hα
    · exact absurd hle (Nat.not_le.mpr hgt)
    · exact memNat_mem _ _ hmem
  · intro α hα hle
    have hall := allPow2_sound
      (fun a => (a == 0) || decide (f2RankBit 8 (xorCols sm42BitCols (sm4MulColsFast a)) > 6) || memNat a sm42AlphasLe6)
      8 0 (by decide) α.val (Nat.zero_le _) α.isLt
    simp only [Bool.or_eq_true, nat_beq_iff, decide_eq_true_eq] at hall
    rcases hall with (h0 | hgt) | hmem
    · exact absurd h0 hα
    · exact absurd hle (Nat.not_le.mpr hgt)
    · exact memNat_mem _ _ hmem

/-! ### J22: Single-Affine Leaf Cross-Ratio 4-Tuple Collapse Counts -/

def choose4 (n : Nat) : Nat :=
  if n < 4 then 0 else n * (n - 1) * (n - 2) * (n - 3) / 24

def leafCR4Term (mulColsFn : Nat → List Nat) (cols : List Nat) (a : Nat) : Nat :=
  if a == 0 then 0
  else
    let rk := f2RankBit 8 (xorCols cols (mulColsFn a))
    let dim := 8 - rk
    if dim ≥ 2 then
      let sz := pow2Bit dim
      (256 / sz) * choose4 sz
    else 0

def leafCR4Tuples (mulColsFn : Nat → List Nat) (cols : List Nat) : Nat :=
  sumPow2 (leafCR4Term mulColsFn cols) 8 0

theorem theorem_J22_leaf_cr_reduction_ratios :
    (leafCR4Tuples aesMulColsFast aesCols = 102336) ∧
    (leafCR4Tuples aesMulColsFast aes3BitCols = 2176) ∧
    (leafCR4Tuples sm4MulColsFast sm4Cols = 307136) ∧
    (leafCR4Tuples sm4MulColsFast sm43BitCols = 2112) := by
  exact ⟨by decide, by decide, by decide, by decide⟩

#print axioms theorem_J19_1bit_2bit_noncirculant_ceiling
#print axioms theorem_J20_3bit_single_affine_rflat6_transition
#print axioms theorem_J21_2bit_double_affine_zero_leakage
#print axioms theorem_J22_leaf_cr_reduction_ratios

end TrackJ_MinNC
