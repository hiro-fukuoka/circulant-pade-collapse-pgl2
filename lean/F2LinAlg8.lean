/-
F2LinAlg8.lean
Pure Lean 4.36.0 (zero external dependencies, zero Mathlib, zero `sorry`, zero warnings,
zero `native_decide`, default `maxHeartbeats` & `maxRecDepth`; exact `#print axioms`:
4 theorems `[propext, Quot.sound]`, 3 theorems `[propext, Classical.choice, Quot.sound]`)

Standalone F_2^8 linear algebra foundation bridging computational Gaussian rank
`f2RankBit` to true F_2-kernel cardinality.

Public theorems:
  - `xor8` abelian group of exponent 2 + `< 256` closure
  - Bitwise XOR homomorphisms: `bit_xor_eq`, `xor8_div2`, `mul2_xor`, `mod128_xor`
  - `xtimeStep` & `mulAux` bilinearity over `GF(2)` and `< 256` closure:
      `mulAux_lt256`, `mulAux_xor_left`, `mulAux_xor_right`,
      `mulAux_zero_left`, `mulAux_zero_right`
  - `applyCols8` linearity over `GF(2)` and columnwise XOR:
      `applyCols8_zero`, `applyCols8_xor`, `applyCols8_xorCols`, `applyCols8_lt256`
  - `f2RankBit` rank-nullity (via `List.Nodup` pigeonhole; depends on `[propext, Classical.choice, Quot.sound]`):
      `f2RankBit_exists_witnesses`, `no_four_ker_of_rank_ge_7`
  - `GF(2)`-linear identity basis test on `[0, 256)`: `linear_id_of_basis`
-/

namespace F2LinAlg8

/-! ### Core Primitives -/

def xor8 (a b : Nat) : Nat := a ^^^ b

def xtimeStep (poly a : Nat) : Nat :=
  if a * 2 ≥ 256 then xor8 (a * 2 - 256) poly else a * 2

def mulAux (poly : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, a, b, acc =>
      let acc' := if b % 2 = 1 then xor8 acc a else acc
      mulAux poly k (xtimeStep poly a) (b / 2) acc'

def xorCols (c1 c2 : List Nat) : List Nat :=
  List.zipWith xor8 c1 c2

def applyCols8Go : List Nat → Nat → Nat → Nat → Nat
  | [], _, _, acc => acc
  | c :: rest, shift, x, acc =>
      let acc' := if (x / (2 ^ shift)) % 2 = 1 then xor8 acc c else acc
      applyCols8Go rest (shift + 1) x acc'

def applyCols8 (cols : List Nat) (x : Nat) : Nat :=
  applyCols8Go cols 0 x 0

def f2RankBit : Nat → List Nat → Nat
  | 0, _ => 0
  | b + 1, cols =>
      let mask := 2 ^ b
      match cols.find? (fun c => (c / mask) % 2 == 1) with
      | none => f2RankBit b cols
      | some piv =>
          let rest := cols.map (fun c => if (c / mask) % 2 == 1 then xor8 c piv else c)
          1 + f2RankBit b rest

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

/-! ### 1. `xor8` Group Laws & Bitwise Homomorphisms -/

theorem xor8_comm (a b : Nat) : xor8 a b = xor8 b a := Nat.xor_comm a b
theorem xor8_assoc (a b c : Nat) : xor8 (xor8 a b) c = xor8 a (xor8 b c) := Nat.xor_assoc a b c
theorem xor8_self (a : Nat) : xor8 a a = 0 := Nat.xor_self a
theorem xor8_zero (a : Nat) : xor8 a 0 = a := Nat.xor_zero a
theorem zero_xor8 (a : Nat) : xor8 0 a = a := Nat.zero_xor a

theorem xor8_lt256 {a b : Nat} (ha : a < 256) (hb : b < 256) : xor8 a b < 256 :=
  Nat.xor_lt_two_pow (n := 8) ha hb

theorem xor8_eq_zero_iff (a b : Nat) : xor8 a b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun t => xor8 t b) h
    rw [xor8_assoc, xor8_self, xor8_zero, zero_xor8] at h1
    exact h1
  · intro h
    rw [h, xor8_self]

theorem xor8_cancel_left {a b c : Nat} (h : xor8 c a = xor8 c b) : a = b := by
  have h1 := congrArg (fun t => xor8 c t) h
  rw [← xor8_assoc, ← xor8_assoc, xor8_self, zero_xor8, zero_xor8] at h1
  exact h1

theorem xor8_cancel_right {a b c : Nat} (h : xor8 a c = xor8 b c) : a = b := by
  rw [xor8_comm a c, xor8_comm b c] at h
  exact xor8_cancel_left h

theorem xor8_four (a b c d : Nat) :
    xor8 (xor8 a b) (xor8 c d) = xor8 (xor8 a c) (xor8 b d) := by
  rw [xor8_assoc, ← xor8_assoc b c d, xor8_comm b c, xor8_assoc c b d, ← xor8_assoc]

theorem xor8_ite_eq (u : Nat) (a b : Bool) :
    xor8 (if a then u else 0) (if b then u else 0) = if (a ^^ b) then u else 0 := by
  cases a <;> cases b
  · exact xor8_zero 0
  · exact zero_xor8 u
  · exact xor8_zero u
  · exact xor8_self u

theorem bit_xor_eq (k x y : Nat) :
    decide ((xor8 x y / 2 ^ k) % 2 = 1) =
    (decide ((x / 2 ^ k) % 2 = 1) ^^ decide ((y / 2 ^ k) % 2 = 1)) := by
  rw [xor8, ← Nat.testBit_eq_decide_div_mod_eq,
      ← Nat.testBit_eq_decide_div_mod_eq, ← Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_xor]

theorem xor8_div2 (x y : Nat) : xor8 x y / 2 = xor8 (x / 2) (y / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [xor8, xor8, Nat.testBit_xor,
      Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  have hpow : 2 * 2 ^ i = 2 ^ (i + 1) := by rw [Nat.pow_succ]; omega
  rw [hpow, ← Nat.testBit_eq_decide_div_mod_eq,
      ← Nat.testBit_eq_decide_div_mod_eq, ← Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_xor]

theorem mul2_xor (u v : Nat) : 2 * xor8 u v = xor8 (2 * u) (2 * v) := by
  have h : ∀ t : Nat, 2 * t = t <<< 1 := fun t => by rw [Nat.shiftLeft_eq]; omega
  rw [xor8, xor8, h, h, h, Nat.shiftLeft_xor_distrib]

theorem mod128_xor (a b : Nat) : xor8 a b % 128 = xor8 (a % 128) (b % 128) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h128 : (128 : Nat) = 2 ^ 7 := rfl
  rw [xor8, xor8, h128, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  cases decide (i < 7) <;> rfl

private theorem not_of_decide_false {P : Prop} [Decidable P] (h : decide P = false) : ¬ P := by
  intro hp
  have ht : decide P = true := decide_eq_true_eq.mpr hp
  rw [ht] at h
  cases h

private theorem decide_false_of_not {P : Prop} [Decidable P] (h : ¬ P) : decide P = false := by
  cases hd : decide P
  · rfl
  · exact absurd (decide_eq_true_eq.mp hd) h

/-! ### 2. `xtimeStep` & `mulAux` Bilinearity over `GF(2)` -/

theorem xtimeStep_eq (poly x : Nat) (hx : x < 256) :
    xtimeStep poly x = xor8 (2 * (x % 128)) (if decide ((x / 2 ^ 7) % 2 = 1) then poly else 0) := by
  have h7 : (2 ^ 7 : Nat) = 128 := rfl
  rw [h7]
  simp only [xtimeStep]
  by_cases hge : x ≥ 128
  · have h1 : x * 2 ≥ 256 := by omega
    have h2 : x * 2 - 256 = 2 * (x % 128) := by omega
    have h3 : (x / 128) % 2 = 1 := by omega
    simp only [h1, ↓reduceIte, h2, h3, decide_true]
  · have h1 : ¬ (x * 2 ≥ 256) := by omega
    have h2 : x * 2 = 2 * (x % 128) := by omega
    have h3 : ¬ ((x / 128) % 2 = 1) := by omega
    simp only [h1, ↓reduceIte]
    simp only [h2, h3, decide_false, Bool.false_eq_true, ↓reduceIte, xor8_zero]

theorem xtimeStep_lt256 (poly x : Nat) (hp : poly < 256) (hx : x < 256) :
    xtimeStep poly x < 256 := by
  simp only [xtimeStep]
  split
  · exact xor8_lt256 (by omega) hp
  · omega

theorem xtimeStep_xor (poly a b : Nat) (ha : a < 256) (hb : b < 256) :
    xtimeStep poly (xor8 a b) = xor8 (xtimeStep poly a) (xtimeStep poly b) := by
  have hab : xor8 a b < 256 := xor8_lt256 ha hb
  rw [xtimeStep_eq poly (xor8 a b) hab, xtimeStep_eq poly a ha, xtimeStep_eq poly b hb,
      mod128_xor, mul2_xor, bit_xor_eq 7 a b, xor8_four, xor8_ite_eq]

theorem mulAux_lt256 (poly : Nat) (hp : poly < 256) :
    ∀ k a b acc, a < 256 → acc < 256 → mulAux poly k a b acc < 256
  | 0, _, _, _, _, hacc => hacc
  | k + 1, a, b, acc, ha, hacc => by
      simp only [mulAux]
      apply mulAux_lt256 poly hp k _ _ _ (xtimeStep_lt256 poly a hp ha)
      split
      · exact xor8_lt256 hacc ha
      · exact hacc

theorem mulAux_xor_left (poly : Nat) (hp : poly < 256) :
    ∀ k a1 a2 b acc1 acc2, a1 < 256 → a2 < 256 →
      mulAux poly k (xor8 a1 a2) b (xor8 acc1 acc2) =
      xor8 (mulAux poly k a1 b acc1) (mulAux poly k a2 b acc2)
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, a1, a2, b, acc1, acc2, ha1, ha2 => by
      simp only [mulAux]
      rw [xtimeStep_xor poly a1 a2 ha1 ha2]
      by_cases hb : b % 2 = 1
      · simp only [hb, ↓reduceIte]
        rw [xor8_four]
        exact mulAux_xor_left poly hp k _ _ _ _ _ (xtimeStep_lt256 poly a1 hp ha1) (xtimeStep_lt256 poly a2 hp ha2)
      · simp only [hb, ↓reduceIte]
        exact mulAux_xor_left poly hp k _ _ _ _ _ (xtimeStep_lt256 poly a1 hp ha1) (xtimeStep_lt256 poly a2 hp ha2)

theorem mulAux_xor_right (poly : Nat) :
    ∀ k a b1 b2 acc1 acc2,
      mulAux poly k a (xor8 b1 b2) (xor8 acc1 acc2) =
      xor8 (mulAux poly k a b1 acc1) (mulAux poly k a b2 acc2)
  | 0, _, _, _, _, _ => rfl
  | k + 1, a, b1, b2, acc1, acc2 => by
      simp only [mulAux]
      rw [xor8_div2]
      have hbit := bit_xor_eq 0 b1 b2
      rw [Nat.pow_zero, Nat.div_one, Nat.div_one, Nat.div_one] at hbit
      by_cases h1 : b1 % 2 = 1
      · by_cases h2 : b2 % 2 = 1
        · rw [decide_eq_true_eq.mpr h1, decide_eq_true_eq.mpr h2, Bool.xor_self] at hbit
          have h12 : ¬ (xor8 b1 b2 % 2 = 1) := not_of_decide_false hbit
          simp only [h1, h2, h12, ↓reduceIte]
          have hacc : xor8 acc1 acc2 = xor8 (xor8 acc1 a) (xor8 acc2 a) := by
            rw [xor8_four, xor8_self, xor8_zero]
          rw [hacc]
          exact mulAux_xor_right poly k _ _ _ _ _
        · rw [decide_eq_true_eq.mpr h1, decide_false_of_not h2, Bool.xor_false] at hbit
          have h12 : xor8 b1 b2 % 2 = 1 := decide_eq_true_eq.mp hbit
          simp only [h1, h2, h12, ↓reduceIte]
          have hacc : xor8 (xor8 acc1 acc2) a = xor8 (xor8 acc1 a) acc2 := by
            rw [xor8_assoc, xor8_comm acc2 a, ← xor8_assoc]
          rw [hacc]
          exact mulAux_xor_right poly k _ _ _ _ _
      · by_cases h2 : b2 % 2 = 1
        · rw [decide_false_of_not h1, decide_eq_true_eq.mpr h2, Bool.false_xor] at hbit
          have h12 : xor8 b1 b2 % 2 = 1 := decide_eq_true_eq.mp hbit
          simp only [h1, h2, h12, ↓reduceIte]
          rw [xor8_assoc]
          exact mulAux_xor_right poly k _ _ _ _ _
        · rw [decide_false_of_not h1, decide_false_of_not h2, Bool.false_xor] at hbit
          have h12 : ¬ (xor8 b1 b2 % 2 = 1) := not_of_decide_false hbit
          simp only [h1, h2, h12, ↓reduceIte]
          exact mulAux_xor_right poly k _ _ _ _ _

theorem mulAux_zero_left (poly : Nat) :
    ∀ k b, mulAux poly k 0 b 0 = 0
  | 0, _ => rfl
  | k + 1, b => by
      simp only [mulAux, xtimeStep]
      have h0 : ¬ (0 * 2 ≥ 256) := by omega
      simp only [h0, ↓reduceIte, Nat.zero_mul, xor8_zero]
      split <;> exact mulAux_zero_left poly k (b / 2)

theorem mulAux_zero_right (poly : Nat) :
    ∀ k a, mulAux poly k a 0 0 = 0
  | 0, _ => rfl
  | k + 1, a => by
      simp only [mulAux]
      have h01 : ¬ ((0 : Nat) % 2 = 1) := by omega
      simp only [h01, ↓reduceIte, Nat.zero_div]
      exact mulAux_zero_right poly k (xtimeStep poly a)

/-! ### 3. `applyCols8` Linearity over `GF(2)` -/

theorem applyCols8Go_acc :
    ∀ cols sh x acc, applyCols8Go cols sh x acc = xor8 acc (applyCols8Go cols sh x 0)
  | [], _, _, acc => (xor8_zero acc).symm
  | c :: rest, sh, x, acc => by
      simp only [applyCols8Go]
      by_cases h : (x / 2 ^ sh) % 2 = 1
      · simp only [h, ↓reduceIte]
        rw [zero_xor8, applyCols8Go_acc rest (sh + 1) x (xor8 acc c),
            applyCols8Go_acc rest (sh + 1) x c, xor8_assoc]
      · simp only [h, ↓reduceIte]
        exact applyCols8Go_acc rest (sh + 1) x acc

theorem applyCols8Go_zero :
    ∀ cols sh, applyCols8Go cols sh 0 0 = 0
  | [], _ => rfl
  | _ :: rest, sh => by
      simp only [applyCols8Go]
      have h01 : ¬ ((0 / 2 ^ sh) % 2 = 1) := by rw [Nat.zero_div]; omega
      simp only [h01, ↓reduceIte]
      exact applyCols8Go_zero rest (sh + 1)

theorem applyCols8_zero (cols : List Nat) : applyCols8 cols 0 = 0 :=
  applyCols8Go_zero cols 0

theorem applyCols8Go_xor :
    ∀ cols sh x y,
      applyCols8Go cols sh (xor8 x y) 0 =
      xor8 (applyCols8Go cols sh x 0) (applyCols8Go cols sh y 0)
  | [], _, _, _ => (xor8_zero 0).symm
  | c :: rest, sh, x, y => by
      simp only [applyCols8Go]
      have hbit := bit_xor_eq sh x y
      by_cases h1 : (x / 2 ^ sh) % 2 = 1
      · by_cases h2 : (y / 2 ^ sh) % 2 = 1
        · rw [decide_eq_true_eq.mpr h1, decide_eq_true_eq.mpr h2, Bool.xor_self] at hbit
          have h12 : ¬ ((xor8 x y / 2 ^ sh) % 2 = 1) := not_of_decide_false hbit
          simp only [h1, h2, h12, ↓reduceIte]
          rw [zero_xor8, applyCols8Go_acc rest (sh + 1) x c,
              applyCols8Go_acc rest (sh + 1) y c,
              applyCols8Go_xor rest (sh + 1) x y,
              xor8_four, xor8_self, zero_xor8]
        · rw [decide_eq_true_eq.mpr h1, decide_false_of_not h2, Bool.xor_false] at hbit
          have h12 : (xor8 x y / 2 ^ sh) % 2 = 1 := decide_eq_true_eq.mp hbit
          simp only [h1, h2, h12, ↓reduceIte]
          rw [zero_xor8, applyCols8Go_acc rest (sh + 1) (xor8 x y) c,
              applyCols8Go_acc rest (sh + 1) x c,
              applyCols8Go_xor rest (sh + 1) x y, xor8_assoc]
      · by_cases h2 : (y / 2 ^ sh) % 2 = 1
        · rw [decide_false_of_not h1, decide_eq_true_eq.mpr h2, Bool.false_xor] at hbit
          have h12 : (xor8 x y / 2 ^ sh) % 2 = 1 := decide_eq_true_eq.mp hbit
          simp only [h1, h2, h12, ↓reduceIte]
          rw [zero_xor8, applyCols8Go_acc rest (sh + 1) (xor8 x y) c,
              applyCols8Go_acc rest (sh + 1) y c,
              applyCols8Go_xor rest (sh + 1) x y,
              ← xor8_assoc, xor8_comm c _, xor8_assoc]
        · rw [decide_false_of_not h1, decide_false_of_not h2, Bool.false_xor] at hbit
          have h12 : ¬ ((xor8 x y / 2 ^ sh) % 2 = 1) := not_of_decide_false hbit
          simp only [h1, h2, h12, ↓reduceIte]
          exact applyCols8Go_xor rest (sh + 1) x y

theorem applyCols8_xor (cols : List Nat) (x y : Nat) :
    applyCols8 cols (xor8 x y) = xor8 (applyCols8 cols x) (applyCols8 cols y) :=
  applyCols8Go_xor cols 0 x y

theorem applyCols8Go_zipWith_xor :
    ∀ c1 c2 sh x, c1.length = c2.length →
      applyCols8Go (List.zipWith xor8 c1 c2) sh x 0 =
      xor8 (applyCols8Go c1 sh x 0) (applyCols8Go c2 sh x 0)
  | [], [], _, _, _ => (xor8_zero 0).symm
  | a :: t1, b :: t2, sh, x, hlen => by
      simp only [List.length_cons] at hlen
      simp only [List.zipWith_cons_cons, applyCols8Go]
      by_cases h : (x / 2 ^ sh) % 2 = 1
      · simp only [h, ↓reduceIte]
        rw [zero_xor8, zero_xor8, zero_xor8,
            applyCols8Go_acc _ (sh + 1) x (xor8 a b),
            applyCols8Go_acc t1 (sh + 1) x a,
            applyCols8Go_acc t2 (sh + 1) x b,
            applyCols8Go_zipWith_xor t1 t2 (sh + 1) x (by omega), xor8_four]
      · simp only [h, ↓reduceIte]
        exact applyCols8Go_zipWith_xor t1 t2 (sh + 1) x (by omega)
  | [], _ :: _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, hlen => by simp at hlen

theorem applyCols8_xorCols (c1 c2 : List Nat) (x : Nat) (hlen : c1.length = c2.length) :
    applyCols8 (xorCols c1 c2) x = xor8 (applyCols8 c1 x) (applyCols8 c2 x) :=
  applyCols8Go_zipWith_xor c1 c2 0 x hlen

theorem applyCols8Go_lt256 :
    ∀ cols sh x, (∀ c ∈ cols, c < 256) → applyCols8Go cols sh x 0 < 256
  | [], _, _, _ => by simp only [applyCols8Go]; omega
  | c :: rest, sh, x, hall => by
      have hc : c < 256 := hall c List.mem_cons_self
      have hrest : ∀ r ∈ rest, r < 256 := fun r hr => hall r (List.mem_cons_of_mem _ hr)
      simp only [applyCols8Go]
      by_cases h : (x / 2 ^ sh) % 2 = 1
      · simp only [h, ↓reduceIte]
        rw [zero_xor8, applyCols8Go_acc rest (sh + 1) x c]
        exact xor8_lt256 hc (applyCols8Go_lt256 rest (sh + 1) x hrest)
      · simp only [h, ↓reduceIte]
        exact applyCols8Go_lt256 rest (sh + 1) x hrest

theorem applyCols8_lt256 (cols : List Nat) (x : Nat) (hall : ∀ c ∈ cols, c < 256) :
    applyCols8 cols x < 256 :=
  applyCols8Go_lt256 cols 0 x hall

/-! ### 4. `f2RankBit` Rank-Nullity (`[propext, Classical.choice, Quot.sound]`) -/

private theorem applyCols8Go_bit_zero (b : Nat) :
    ∀ cols sh x, (∀ c ∈ cols, (c / 2 ^ b) % 2 = 0) →
      (applyCols8Go cols sh x 0 / 2 ^ b) % 2 = 0
  | [], _, _, _ => by simp only [applyCols8Go, Nat.zero_div, Nat.zero_mod]
  | c :: rest, sh, x, hall => by
      have hc : (c / 2 ^ b) % 2 = 0 := hall c List.mem_cons_self
      have hrest : ∀ r ∈ rest, (r / 2 ^ b) % 2 = 0 := fun r hr => hall r (List.mem_cons_of_mem _ hr)
      simp only [applyCols8Go]
      by_cases h : (x / 2 ^ sh) % 2 = 1
      · simp only [h, ↓reduceIte]
        rw [zero_xor8, applyCols8Go_acc rest (sh + 1) x c]
        have hr := applyCols8Go_bit_zero b rest (sh + 1) x hrest
        have hbit := bit_xor_eq b c (applyCols8Go rest (sh + 1) x 0)
        have hcf : decide ((c / 2 ^ b) % 2 = 1) = false := by
          rw [hc]; decide
        have hrf : decide ((applyCols8Go rest (sh + 1) x 0 / 2 ^ b) % 2 = 1) = false := by
          rw [hr]; decide
        rw [hcf, hrf, Bool.false_xor] at hbit
        have hne : ¬ ((xor8 c (applyCols8Go rest (sh + 1) x 0) / 2 ^ b) % 2 = 1) :=
          not_of_decide_false hbit
        omega
      · simp only [h, ↓reduceIte]
        exact applyCols8Go_bit_zero b rest (sh + 1) x hrest

private theorem applyCols8Go_pow2_lt :
    ∀ cols sh k, k < sh → applyCols8Go cols sh (2 ^ k) 0 = 0
  | [], _, _, _ => rfl
  | _ :: rest, sh, k, hlt => by
      simp only [applyCols8Go]
      have hpow : 2 ^ k < 2 ^ sh := Nat.pow_lt_pow_right (by omega) hlt
      have hdiv : 2 ^ k / 2 ^ sh = 0 := Nat.div_eq_of_lt hpow
      have h01 : ¬ ((2 ^ k / 2 ^ sh) % 2 = 1) := by rw [hdiv]; omega
      simp only [h01, ↓reduceIte]
      exact applyCols8Go_pow2_lt rest (sh + 1) k (by omega)

private theorem exists_pow2_of_find?_some (pred : Nat → Bool) :
    ∀ cols sh piv, cols.find? pred = some piv →
      ∃ p, p < cols.length ∧ pred piv = true ∧ applyCols8Go cols sh (2 ^ (sh + p)) 0 = piv
  | [], _, _, hf => by simp at hf
  | c :: rest, sh, piv, hf => by
      simp only [List.find?_cons] at hf
      cases hpc : pred c
      · rw [hpc] at hf
        obtain ⟨p, hp, hpp, happ⟩ := exists_pow2_of_find?_some pred rest (sh + 1) piv hf
        refine ⟨p + 1, by simp only [List.length_cons]; omega, hpp, ?_⟩
        simp only [applyCols8Go]
        have hgt : 2 ^ (sh + (p + 1)) = 2 ^ sh * (2 * 2 ^ p) := by
          rw [Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ p) 2]
        have hdiv : (2 ^ (sh + (p + 1)) / 2 ^ sh) % 2 = 0 := by
          rw [hgt, Nat.mul_div_cancel_left _ (Nat.two_pow_pos sh)]; omega
        have hne : ¬ ((2 ^ (sh + (p + 1)) / 2 ^ sh) % 2 = 1) := by omega
        simp only [hne, ↓reduceIte]
        have heq : sh + (p + 1) = sh + 1 + p := by omega
        rw [heq]; exact happ
      · rw [hpc] at hf
        cases hf
        refine ⟨0, by simp only [List.length_cons]; omega, hpc, ?_⟩
        rw [Nat.add_zero]
        simp only [applyCols8Go]
        have hdiv : (2 ^ sh / 2 ^ sh) % 2 = 1 := by
          rw [Nat.div_self (Nat.two_pow_pos sh)]
        simp only [hdiv, ↓reduceIte]
        rw [zero_xor8,
            applyCols8Go_acc rest (sh + 1) (2 ^ sh) c,
            applyCols8Go_pow2_lt rest (sh + 1) sh (by omega), xor8_zero]

private def parBit : List Nat → Nat → Nat → Nat → Bool
  | [], _, _, _ => false
  | c :: rest, sh, b, w =>
      (decide ((w / 2 ^ sh) % 2 = 1) && decide ((c / 2 ^ b) % 2 = 1)) ^^ parBit rest (sh + 1) b w

private theorem applyCols8Go_elim_eq (b piv : Nat) :
    ∀ cols sh w,
      applyCols8Go (cols.map (fun c => if (c / 2 ^ b) % 2 == 1 then xor8 c piv else c)) sh w 0 =
      xor8 (applyCols8Go cols sh w 0) (if parBit cols sh b w then piv else 0)
  | [], _, _ => (xor8_zero 0).symm
  | c :: rest, sh, w => by
      simp only [List.map_cons, applyCols8Go, parBit]
      have ih := applyCols8Go_elim_eq b piv rest (sh + 1) w
      by_cases hw : (w / 2 ^ sh) % 2 = 1
      · simp only [hw, ↓reduceIte, decide_true, Bool.true_and]
        rw [zero_xor8, zero_xor8]
        by_cases hc : (c / 2 ^ b) % 2 = 1
        · simp only [hc, beq_self_eq_true, ↓reduceIte, decide_true]
          rw [applyCols8Go_acc _ (sh + 1) w (xor8 c piv),
              applyCols8Go_acc rest (sh + 1) w c, ih]
          cases parBit rest (sh + 1) b w
          · change xor8 (xor8 c piv) (xor8 (applyCols8Go rest (sh + 1) w 0) 0) =
              xor8 (xor8 c (applyCols8Go rest (sh + 1) w 0)) piv
            rw [xor8_zero, xor8_assoc, xor8_comm piv _, ← xor8_assoc]
          · change xor8 (xor8 c piv) (xor8 (applyCols8Go rest (sh + 1) w 0) piv) =
              xor8 (xor8 c (applyCols8Go rest (sh + 1) w 0)) 0
            rw [xor8_zero, xor8_four, xor8_self, xor8_zero]
        · have hc_beq : ((c / 2 ^ b) % 2 == 1) = false := beq_false_of_ne hc
          simp only [hc_beq, Bool.false_eq_true, ↓reduceIte, hc, decide_false, Bool.false_xor]
          rw [applyCols8Go_acc _ (sh + 1) w c,
              applyCols8Go_acc rest (sh + 1) w c, ih, xor8_assoc]
      · simp only [hw, ↓reduceIte, decide_false, Bool.false_and, Bool.false_xor]
        exact ih

private theorem filter_ne_length_lt {a : Nat} {l : List Nat} (h : a ∈ l) :
    (l.filter (· != a)).length < l.length := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
      simp only [List.filter_cons, List.length_cons]
      by_cases hxa : x = a
      · subst hxa
        have hbf : (x != x) = false := by
          cases hne : (x != x)
          · rfl
          · exact absurd rfl (bne_iff_ne.mp hne)
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hle := List.length_filter_le (· != x) xs
        omega
      · have hbt : (x != a) = true := bne_iff_ne.mpr hxa
        simp only [hbt, ↓reduceIte, List.length_cons]
        have hmem : a ∈ xs := by
          rcases List.mem_cons.mp h with rfl | ht
          · exact absurd rfl hxa
          · exact ht
        have := ih hmem
        omega

theorem nodup_length_le :
    ∀ (l1 l2 : List Nat), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l2, hnd, hsub => by
      simp only [List.nodup_cons] at hnd
      have ha : a ∈ l2 := hsub a List.mem_cons_self
      have hsub' : ∀ x ∈ t, x ∈ l2.filter (· != a) := by
        intro x hx
        apply List.mem_filter.mpr
        refine ⟨hsub x (List.mem_cons_of_mem _ hx), bne_iff_ne.mpr ?_⟩
        intro hxa; subst hxa; exact hnd.1 hx
      have hih := nodup_length_le t (l2.filter (· != a)) hnd.2 hsub'
      have hlt := filter_ne_length_lt ha
      simp only [List.length_cons]
      omega

private theorem nodup_map_inj {f : Nat → Nat} {l : List Nat}
    (hinj : ∀ x y, f x = f y → x = y) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hm
      obtain ⟨x, hx, hfx⟩ := List.mem_map.mp hm
      exact hnd.1 (hinj x a hfx ▸ hx)

private theorem nodup_append_disjoint {l1 l2 : List Nat}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hdisj : ∀ x ∈ l1, x ∉ l2) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => exact h2
  | cons a t ih =>
      simp only [List.nodup_cons] at h1
      simp only [List.cons_append, List.nodup_cons]
      refine ⟨?_, ih h1.2 (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))⟩
      intro hm
      rcases List.mem_append.mp hm with ht | hl2
      · exact h1.1 ht
      · exact hdisj a List.mem_cons_self hl2

private theorem map_map_eq_of_pointwise {f g h : Nat → Nat} (heq : ∀ w, g (f w) = h w) :
    ∀ l : List Nat, (l.map f).map g = l.map h
  | [] => rfl
  | a :: t => by
      simp only [List.map_cons, heq a]
      rw [map_map_eq_of_pointwise heq t]

private theorem map_comm_of_pointwise {f g1 g2 k : Nat → Nat} (heq : ∀ w, g1 (f w) = k (g2 w)) :
    ∀ l : List Nat, (l.map f).map g1 = (l.map g2).map k
  | [] => rfl
  | a :: t => by
      simp only [List.map_cons, heq a]
      rw [map_comm_of_pointwise heq t]

theorem f2RankBit_exists_witnesses :
    ∀ b (cols : List Nat), cols.length = 8 →
      ∃ ws : List Nat, ws.length = 2 ^ (f2RankBit b cols) ∧
        (∀ w ∈ ws, w < 256) ∧ (ws.map (applyCols8 cols)).Nodup
  | 0, cols, _ => by
      refine ⟨[0], by simp [f2RankBit], by simp, by simp⟩
  | b + 1, cols, hlen => by
      simp only [f2RankBit]
      match hf : cols.find? (fun c => (c / 2 ^ b) % 2 == 1) with
      | none =>
          exact f2RankBit_exists_witnesses b cols hlen
      | some piv =>
          obtain ⟨p, hp_lt, hpiv_bit, hpiv_app⟩ := exists_pow2_of_find?_some _ cols 0 piv hf
          rw [Nat.zero_add] at hpiv_app
          have hpiv_b1 : (piv / 2 ^ b) % 2 = 1 := beq_iff_eq.mp hpiv_bit
          have hp8 : p < 8 := by omega
          have hpow_lt : 2 ^ p < 256 := by
            have h28 : (256 : Nat) = 2 ^ 8 := rfl
            rw [h28]; exact Nat.pow_lt_pow_right (by omega) hp8
          let rest := cols.map (fun c => if (c / 2 ^ b) % 2 == 1 then xor8 c piv else c)
          have hrest_len : rest.length = 8 := by simp only [rest, List.length_map, hlen]
          obtain ⟨ws0, hws0_len, hws0_lt, hws0_nd⟩ := f2RankBit_exists_witnesses b rest hrest_len
          let tr : Nat → Nat := fun w => if parBit cols 0 b w then xor8 w (2 ^ p) else w
          have htr_app : ∀ w, applyCols8 cols (tr w) = applyCols8 rest w := by
            intro w
            have he := applyCols8Go_elim_eq b piv cols 0 w
            have he' : applyCols8 rest w = xor8 (applyCols8 cols w) (if parBit cols 0 b w then piv else 0) := he
            rw [he']
            simp only [tr]
            cases parBit cols 0 b w
            · change applyCols8 cols w = xor8 (applyCols8 cols w) 0
              exact (xor8_zero _).symm
            · change applyCols8 cols (xor8 w (2 ^ p)) = xor8 (applyCols8 cols w) piv
              rw [applyCols8_xor, show applyCols8 cols (2 ^ p) = piv from hpiv_app]
          have htr_lt : ∀ w, w < 256 → tr w < 256 := by
            intro w hw
            simp only [tr]
            split
            · exact xor8_lt256 hw hpow_lt
            · exact hw
          have hrest_zero : ∀ c ∈ rest, (c / 2 ^ b) % 2 = 0 := by
            intro c hc
            obtain ⟨c0, _, rfl⟩ := List.mem_map.mp hc
            by_cases hcb : (c0 / 2 ^ b) % 2 = 1
            · have hbeq : ((c0 / 2 ^ b) % 2 == 1) = true := beq_iff_eq.mpr hcb
              simp only [hbeq, ↓reduceIte]
              have hbit := bit_xor_eq b c0 piv
              rw [decide_eq_true_eq.mpr hcb, decide_eq_true_eq.mpr hpiv_b1, Bool.xor_self] at hbit
              have hne : ¬ ((xor8 c0 piv / 2 ^ b) % 2 = 1) := not_of_decide_false hbit
              omega
            · have hbeq : ((c0 / 2 ^ b) % 2 == 1) = false := beq_false_of_ne hcb
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
              omega
          let ws1 := ws0.map tr
          let ws2 := ws1.map (fun w => xor8 w (2 ^ p))
          have hmap1 : ws1.map (applyCols8 cols) = ws0.map (applyCols8 rest) :=
            map_map_eq_of_pointwise htr_app ws0
          have hmap2 : ws2.map (applyCols8 cols) = (ws1.map (applyCols8 cols)).map (fun v => xor8 v piv) :=
            map_comm_of_pointwise (fun w => by
              rw [applyCols8_xor, show applyCols8 cols (2 ^ p) = piv from hpiv_app]) ws1
          have hnd1 : (ws1.map (applyCols8 cols)).Nodup := by rw [hmap1]; exact hws0_nd
          have hnd2 : (ws2.map (applyCols8 cols)).Nodup := by
            rw [hmap2]
            exact nodup_map_inj (fun _ _ h => xor8_cancel_right h) hnd1
          have hdisj : ∀ v ∈ ws1.map (applyCols8 cols), v ∉ ws2.map (applyCols8 cols) := by
            intro v hv1 hv2
            rw [hmap1] at hv1
            obtain ⟨w1, _, rfl⟩ := List.mem_map.mp hv1
            have hb0 : (applyCols8 rest w1 / 2 ^ b) % 2 = 0 :=
              applyCols8Go_bit_zero b rest 0 w1 hrest_zero
            rw [hmap2, hmap1] at hv2
            obtain ⟨v2, hv2m, hveq⟩ := List.mem_map.mp hv2
            obtain ⟨w2, _, rfl⟩ := List.mem_map.mp hv2m
            have hb0' : (applyCols8 rest w2 / 2 ^ b) % 2 = 0 :=
              applyCols8Go_bit_zero b rest 0 w2 hrest_zero
            have hbit := bit_xor_eq b (applyCols8 rest w2) piv
            have hrf : decide ((applyCols8 rest w2 / 2 ^ b) % 2 = 1) = false := by
              rw [hb0']; decide
            rw [hrf, decide_eq_true_eq.mpr hpiv_b1, Bool.false_xor] at hbit
            have hb1 : (xor8 (applyCols8 rest w2) piv / 2 ^ b) % 2 = 1 :=
              decide_eq_true_eq.mp hbit
            rw [hveq] at hb1
            omega
          refine ⟨ws1 ++ ws2, ?_, ?_, ?_⟩
          · simp only [List.length_append, ws1, ws2, List.length_map, hws0_len]
            rw [Nat.add_comm 1 (f2RankBit b rest), Nat.pow_succ, Nat.mul_two]
          · intro w hw
            rcases List.mem_append.mp hw with h1 | h2
            · obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp h1
              exact htr_lt w0 (hws0_lt w0 hw0)
            · obtain ⟨w1, hw1, rfl⟩ := List.mem_map.mp h2
              obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw1
              exact xor8_lt256 (htr_lt w0 (hws0_lt w0 hw0)) hpow_lt
          · rw [List.map_append]
            exact nodup_append_disjoint hnd1 hnd2 hdisj

theorem no_four_ker_of_rank_ge_7 (cols : List Nat) (hlen : cols.length = 8)
    (hrk : f2RankBit 8 cols ≥ 7) (k0 k1 k2 k3 : Fin 256)
    (h01 : k0 ≠ k1) (h02 : k0 ≠ k2) (h03 : k0 ≠ k3)
    (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (hk0 : applyCols8 cols k0.val = 0) (hk1 : applyCols8 cols k1.val = 0)
    (hk2 : applyCols8 cols k2.val = 0) (hk3 : applyCols8 cols k3.val = 0) : False := by
  obtain ⟨ws, hlen_ws, hlt_ws, hnd_img⟩ := f2RankBit_exists_witnesses 8 cols hlen
  have hws_nd : ws.Nodup := by
    have haux : ∀ l : List Nat, (l.map (applyCols8 cols)).Nodup → l.Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a t ih =>
          intro h
          simp only [List.map_cons, List.nodup_cons] at h
          simp only [List.nodup_cons]
          exact ⟨fun hm => h.1 (List.mem_map_of_mem hm), ih h.2⟩
    exact haux ws hnd_img
  have himg_inj : ∀ w1 ∈ ws, ∀ w2 ∈ ws, applyCols8 cols w1 = applyCols8 cols w2 → w1 = w2 := by
    have haux : ∀ l : List Nat, (l.map (applyCols8 cols)).Nodup →
        ∀ w1 ∈ l, ∀ w2 ∈ l, applyCols8 cols w1 = applyCols8 cols w2 → w1 = w2 := by
      intro l
      induction l with
      | nil => intro _ _ h; cases h
      | cons a t ih =>
          intro h w1 hw1 w2 hw2 heq
          simp only [List.map_cons, List.nodup_cons] at h
          rcases List.mem_cons.mp hw1 with rfl | hw1t <;> rcases List.mem_cons.mp hw2 with rfl | hw2t
          · rfl
          · exfalso; exact h.1 (heq ▸ List.mem_map_of_mem hw2t)
          · exfalso; exact h.1 (heq.symm ▸ List.mem_map_of_mem hw1t)
          · exact ih h.2 w1 hw1t w2 hw2t heq
    exact haux ws hnd_img
  have hcoset_disj : ∀ (a b : Fin 256), a ≠ b → applyCols8 cols a.val = 0 → applyCols8 cols b.val = 0 →
      ∀ x ∈ ws.map (fun w => xor8 w a.val), x ∉ ws.map (fun w => xor8 w b.val) := by
    intro a b hab ha hb x hx1 hx2
    obtain ⟨w1, hw1, rfl⟩ := List.mem_map.mp hx1
    obtain ⟨w2, hw2, hxeq⟩ := List.mem_map.mp hx2
    have himg : applyCols8 cols w1 = applyCols8 cols w2 := by
      have h1 : applyCols8 cols (xor8 w1 a.val) = applyCols8 cols (xor8 w2 b.val) :=
        congrArg (applyCols8 cols) hxeq.symm
      rw [applyCols8_xor, applyCols8_xor, ha, hb, xor8_zero, xor8_zero] at h1
      exact h1
    have hw : w1 = w2 := himg_inj w1 hw1 w2 hw2 himg
    subst hw
    have hval : a.val = b.val := xor8_cancel_left hxeq.symm
    exact hab (Fin.ext hval)
  let L0 := ws.map (fun w => xor8 w k0.val)
  let L1 := ws.map (fun w => xor8 w k1.val)
  let L2 := ws.map (fun w => xor8 w k2.val)
  let L3 := ws.map (fun w => xor8 w k3.val)
  have hnd0 : L0.Nodup := nodup_map_inj (fun _ _ h => xor8_cancel_right h) hws_nd
  have hnd1 : L1.Nodup := nodup_map_inj (fun _ _ h => xor8_cancel_right h) hws_nd
  have hnd2 : L2.Nodup := nodup_map_inj (fun _ _ h => xor8_cancel_right h) hws_nd
  have hnd3 : L3.Nodup := nodup_map_inj (fun _ _ h => xor8_cancel_right h) hws_nd
  have hnd23 : (L2 ++ L3).Nodup := nodup_append_disjoint hnd2 hnd3 (hcoset_disj k2 k3 h23 hk2 hk3)
  have hnd123 : (L1 ++ (L2 ++ L3)).Nodup := by
    apply nodup_append_disjoint hnd1 hnd23
    intro x hx hmem
    rcases List.mem_append.mp hmem with h2 | h3
    · exact hcoset_disj k1 k2 h12 hk1 hk2 x hx h2
    · exact hcoset_disj k1 k3 h13 hk1 hk3 x hx h3
  have hndAll : (L0 ++ (L1 ++ (L2 ++ L3))).Nodup := by
    apply nodup_append_disjoint hnd0 hnd123
    intro x hx hmem
    rcases List.mem_append.mp hmem with h1 | h23m
    · exact hcoset_disj k0 k1 h01 hk0 hk1 x hx h1
    · rcases List.mem_append.mp h23m with h2 | h3
      · exact hcoset_disj k0 k2 h02 hk0 hk2 x hx h2
      · exact hcoset_disj k0 k3 h03 hk0 hk3 x hx h3
  have hsub : ∀ x ∈ L0 ++ (L1 ++ (L2 ++ L3)), x ∈ List.range 256 := by
    intro x hx
    apply List.mem_range.mpr
    rcases List.mem_append.mp hx with h0 | h123
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h0; exact xor8_lt256 (hlt_ws w hw) k0.isLt
    · rcases List.mem_append.mp h123 with h1 | h23m
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h1; exact xor8_lt256 (hlt_ws w hw) k1.isLt
      · rcases List.mem_append.mp h23m with h2 | h3
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h2; exact xor8_lt256 (hlt_ws w hw) k2.isLt
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h3; exact xor8_lt256 (hlt_ws w hw) k3.isLt
  have hle := nodup_length_le _ (List.range 256) hndAll hsub
  simp only [List.length_append, List.length_range, L0, L1, L2, L3, List.length_map, hlen_ws] at hle
  have hpow128 : 128 ≤ 2 ^ (f2RankBit 8 cols) := by
    have h27 : (128 : Nat) = 2 ^ 7 := rfl
    rw [h27]; exact Nat.pow_le_pow_right (by omega) hrk
  omega

/-! ### 5. `GF(2)`-Linear Identity Basis Test on `[0, 256)` -/

private theorem nat_eq_id_applyCols8 :
    allPow2 (fun x => applyCols8 [1, 2, 4, 8, 16, 32, 64, 128] x == x) 8 0 = true := by decide

theorem linear_id_of_basis (F : Nat → Nat)
    (h0 : F 0 = 0)
    (hxor : ∀ a b, a < 256 → b < 256 → F (xor8 a b) = xor8 (F a) (F b))
    (hb0 : F 1 = 1) (hb1 : F 2 = 2) (hb2 : F 4 = 4) (hb3 : F 8 = 8)
    (hb4 : F 16 = 16) (hb5 : F 32 = 32) (hb6 : F 64 = 64) (hb7 : F 128 = 128) :
    ∀ x, x < 256 → F x = x := by
  intro x hx
  have hid := Nat.beq_eq.mp (allPow2_sound _ 8 0 nat_eq_id_applyCols8 x (Nat.zero_le _) hx)
  rw [← hid]
  simp only [applyCols8, applyCols8Go]
  have step : ∀ (c a : Nat), c < 256 → a < 256 → F c = c → F a = a →
      ∀ cond : Prop, [Decidable cond] →
      F (if cond then xor8 a c else a) = (if cond then xor8 a c else a) := by
    intro c a hc ha hfc hfa cond _
    split
    · rw [hxor a c ha hc, hfa, hfc]
    · exact hfa
  have hlt : ∀ (c a : Nat), c < 256 → a < 256 →
      ∀ cond : Prop, [Decidable cond] → (if cond then xor8 a c else a) < 256 := by
    intro c a hc ha cond _
    split
    · exact xor8_lt256 ha hc
    · exact ha
  have s0_lt : (if (x / 2 ^ 0) % 2 = 1 then xor8 0 1 else 0) < 256 := hlt 1 0 (by omega) (by omega) _
  have s0_eq : F (if (x / 2 ^ 0) % 2 = 1 then xor8 0 1 else 0) = _ := step 1 0 (by omega) (by omega) hb0 h0 _
  have s1_lt := hlt 2 _ (by omega) s0_lt ((x / 2 ^ (0 + 1)) % 2 = 1)
  have s1_eq := step 2 _ (by omega) s0_lt hb1 s0_eq ((x / 2 ^ (0 + 1)) % 2 = 1)
  have s2_lt := hlt 4 _ (by omega) s1_lt ((x / 2 ^ (0 + 1 + 1)) % 2 = 1)
  have s2_eq := step 4 _ (by omega) s1_lt hb2 s1_eq ((x / 2 ^ (0 + 1 + 1)) % 2 = 1)
  have s3_lt := hlt 8 _ (by omega) s2_lt ((x / 2 ^ (0 + 1 + 1 + 1)) % 2 = 1)
  have s3_eq := step 8 _ (by omega) s2_lt hb3 s2_eq ((x / 2 ^ (0 + 1 + 1 + 1)) % 2 = 1)
  have s4_lt := hlt 16 _ (by omega) s3_lt ((x / 2 ^ (0 + 1 + 1 + 1 + 1)) % 2 = 1)
  have s4_eq := step 16 _ (by omega) s3_lt hb4 s3_eq ((x / 2 ^ (0 + 1 + 1 + 1 + 1)) % 2 = 1)
  have s5_lt := hlt 32 _ (by omega) s4_lt ((x / 2 ^ (0 + 1 + 1 + 1 + 1 + 1)) % 2 = 1)
  have s5_eq := step 32 _ (by omega) s4_lt hb5 s4_eq ((x / 2 ^ (0 + 1 + 1 + 1 + 1 + 1)) % 2 = 1)
  have s6_lt := hlt 64 _ (by omega) s5_lt ((x / 2 ^ (0 + 1 + 1 + 1 + 1 + 1 + 1)) % 2 = 1)
  have s6_eq := step 64 _ (by omega) s5_lt hb6 s5_eq ((x / 2 ^ (0 + 1 + 1 + 1 + 1 + 1 + 1)) % 2 = 1)
  exact step 128 _ (by omega) s6_lt hb7 s6_eq ((x / 2 ^ (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) % 2 = 1)

#print axioms mulAux_xor_left
#print axioms mulAux_xor_right
#print axioms applyCols8_xor
#print axioms applyCols8_xorCols
#print axioms f2RankBit_exists_witnesses
#print axioms no_four_ker_of_rank_ge_7
#print axioms linear_id_of_basis

end F2LinAlg8
