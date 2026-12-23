/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import OuroborosTwoWindow.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# 5-Chart Decimal Automaton, Modulo-`5 · 2^k` Bijection, Perron Tilted Law, & Irreducibility

Formalizes the foundational combinatorial and Markovian infrastructure of Paper 2
(*Two-Window Passage and Correlated 2-Adic Carry Coupling for Decimal Ouroboros*):

1. **Base-10 shortcut map `T10` and 5-chart automaton (`oddDigit`, `evenChart`, `oddChart`):**
   - Exact chart transitions `chartOf (T10 n) = stepChart (chartOf n) (decStepParity n)` and
     odd last-digit identification `n % 10 = oddDigit (chartOf n)`.
2. **Exact `k`-step affine formula & bijection modulo `5 · 2^k`:**
   - `two_pow_mul_iterate_T10`: `2^k * T10^[k] n = decMult k n * n + decOffset k n`.
   - `iterate_T10_add_five_mul_two_pow` and `sibling_T10_parity_flip`: shifting `n ↦ n + 5 · 2^j`
     preserves the chart and first `j` steps while flipping step `j`.
   - `decimal_coding_bijective`: exact bijection `Fin (5 · 2^k) ≃ Fin 5 × (Fin k → Bool)`.
   - `decimal_two_odd_product_nonunique`: from chart `0`, words `011` and `101` both have
     2 odd steps yet distinct products `15 ≠ 45`.
3. **Perron tilted Markov law (`perronProb`, `perronRowSum`):**
   - `perron_prob_sum_one`, `perron_word_weight_lower`,
     `mismatch_prob_ge_of_bias`, and `independent_mismatch_mgf_bound`.
4. **Automaton strong connectivity & diagonal constancy:**
   - `decimal_charts_strongly_connected`: every chart reaches every other chart in `≤ 3` steps.
   - `diagonal_potential_const_of_bellman`: any harmonic/superharmonic chart potential
     `p(c, 0) V(e_c) + p(c, 1) V(o_c) ≤ V(c)` with positive probabilities is constant on `Fin 5`.
-/

@[expose] public section

namespace OuroborosTwoWindow

/-! ## 1. Base-10 Shortcut Map and 5-Chart Automaton -/

theorem oddDigit_odd (c : Fin 5) : oddDigit c % 2 = 1 := by
  fin_cases c <;> decide

theorem oddDigit_pos (c : Fin 5) : 0 < oddDigit c := by
  fin_cases c <;> decide

theorem branchMult_odd (c : Fin 5) (b : Bool) : branchMult c b % 2 = 1 := by
  cases b
  · rfl
  · exact oddDigit_odd c

theorem branchMult_pos (c : Fin 5) (b : Bool) : 0 < branchMult c b := by
  cases b
  · simp [branchMult]
  · exact oddDigit_pos c

theorem oddDigit_eq_mod_ten {n : ℕ} (hodd : n % 2 = 1) :
    n % 10 = oddDigit (chartOf n) := by
  unfold oddDigit chartOf
  dsimp only
  split_ifs <;> omega

theorem two_mul_T10_even {n : ℕ} (heven : n % 2 = 0) :
    2 * T10 n = n := by
  simp only [T10, heven, ↓reduceIte]; omega

theorem two_mul_T10_odd {n : ℕ} (hodd : n % 2 = 1) :
    2 * T10 n = oddDigit (chartOf n) * n + 1 := by
  have hne : n % 2 ≠ 0 := by omega
  have hmod10 := oddDigit_eq_mod_ten hodd
  have hda : oddDigit (chartOf n) % 2 = 1 := oddDigit_odd (chartOf n)
  simp only [T10, hne, ↓reduceIte, hmod10]
  have hev : (oddDigit (chartOf n) * n + 1) % 2 = 0 := by
    have : (oddDigit (chartOf n) * n) % 2 = 1 := by
      rw [Nat.mul_mod, hda, hodd]
    omega
  omega

theorem two_mul_T10_eq (n : ℕ) :
    2 * T10 n = branchMult (chartOf n) (decStepParity n) * n +
      if decStepParity n then 1 else 0 := by
  by_cases h : n % 2 = 0
  · have hp : decStepParity n = false := by simp [decStepParity, h]
    rw [hp]; simp [branchMult, two_mul_T10_even h]
  · have hodd : n % 2 = 1 := by omega
    have hp : decStepParity n = true := by simp [decStepParity, hodd]
    rw [hp]; simp [branchMult, two_mul_T10_odd hodd]

theorem chartOf_T10_even {n : ℕ} (heven : n % 2 = 0) :
    chartOf (T10 n) = evenChart (chartOf n) := by
  have h2 := two_mul_T10_even heven
  ext
  unfold chartOf evenChart
  dsimp only
  omega

theorem chartOf_T10_odd {n : ℕ} (hodd : n % 2 = 1) :
    chartOf (T10 n) = oddChart (chartOf n) := by
  have h2 := two_mul_T10_odd hodd
  ext
  unfold chartOf oddChart
  dsimp only
  have hmul : (oddDigit (chartOf n) * n + 1) % 5 =
      (oddDigit (chartOf n) * (n % 5) + 1) % 5 := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  have h3 : (3 * (2 * T10 n)) % 5 = T10 n % 5 := by omega
  have h3' : (3 * (oddDigit (chartOf n) * n + 1)) % 5 =
      (3 * (oddDigit (chartOf n) * (n % 5) + 1)) % 5 := by
    rw [Nat.mul_mod, hmul, ← Nat.mul_mod]
  rw [← h3, h2, h3']
  rfl

theorem chartOf_T10 (n : ℕ) :
    chartOf (T10 n) = stepChart (chartOf n) (decStepParity n) := by
  by_cases h : n % 2 = 0
  · have hp : decStepParity n = false := by simp [decStepParity, h]
    rw [hp]; exact chartOf_T10_even h
  · have hodd : n % 2 = 1 := by omega
    have hp : decStepParity n = true := by simp [decStepParity, hodd]
    rw [hp]; exact chartOf_T10_odd hodd

/-! ## 2. Exact `k`-Step Affine Formula and Bijection Modulo `5 · 2^k` -/

theorem decMult_odd (k n : ℕ) : decMult k n % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      unfold decMult
      rw [Nat.mul_mod, ih, branchMult_odd]

theorem decMult_pos (k n : ℕ) : 0 < decMult k n := by
  have := decMult_odd k n; omega

/-- **Exact `k`-step decimal affine formula:**
`2^k · T10^[k](n) = decMult k n · n + decOffset k n`. -/
theorem two_pow_mul_iterate_T10 (k n : ℕ) :
    2 ^ k * T10^[k] n = decMult k n * n + decOffset k n := by
  induction k with
  | zero => simp [decMult, decOffset]
  | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ, mul_assoc, two_mul_T10_eq]
      unfold decMult decOffset
      set a := branchMult (chartOf (T10^[k] n)) (decStepParity (T10^[k] n))
      set c := if decStepParity (T10^[k] n) then 1 else 0
      have h1 : 2 ^ k * (a * T10^[k] n + c) = a * (2 ^ k * T10^[k] n) + 2 ^ k * c := by ring
      rw [h1, ih]
      by_cases hp : decStepParity (T10^[k] n) = true
      · simp only [c, hp, ↓reduceIte]; ring
      · simp only [c, hp, Bool.false_eq_true, ↓reduceIte]; ring

theorem chartOf_add_five_mul (n q : ℕ) : chartOf (n + 5 * q) = chartOf n := by
  ext; unfold chartOf; dsimp only; omega

/-- Shifting `n` by `5 · 2^k · q` shifts `T10^[k] n` by `5 · decMult k n · q` while preserving
the chart and first `k` parity bits. -/
theorem iterate_T10_add_five_mul_two_pow (k n q : ℕ) :
    T10^[k] (n + 5 * 2 ^ k * q) = T10^[k] n + 5 * decMult k n * q ∧
    (∀ j : Fin k, decStepParity (T10^[j.val] (n + 5 * 2 ^ k * q)) =
      decStepParity (T10^[j.val] n)) := by
  induction k generalizing q with
  | zero =>
      refine ⟨by simp [decMult], fun j => Fin.elim0 j⟩
  | succ k ih =>
      have hrewrite : n + 5 * 2 ^ (k + 1) * q = n + 5 * 2 ^ k * (2 * q) := by
        rw [pow_succ]; ring
      rw [hrewrite]
      obtain ⟨hiter, hbits⟩ := ih (2 * q)
      have hpar_k : decStepParity (T10^[k] (n + 5 * 2 ^ k * (2 * q))) =
          decStepParity (T10^[k] n) := by
        rw [hiter]
        unfold decStepParity
        have hev : (T10^[k] n + 5 * decMult k n * (2 * q)) % 2 = T10^[k] n % 2 := by
          rw [show 5 * decMult k n * (2 * q) = 2 * (5 * decMult k n * q) by ring]; omega
        rw [hev]
      have hchart_k : chartOf (T10^[k] (n + 5 * 2 ^ k * (2 * q))) = chartOf (T10^[k] n) := by
        rw [hiter]
        have : T10^[k] n + 5 * decMult k n * (2 * q) = T10^[k] n + 5 * (decMult k n * (2 * q)) := by
          ring
        rw [this, chartOf_add_five_mul]
      have hstep : T10^[k + 1] (n + 5 * 2 ^ k * (2 * q)) =
          T10^[k + 1] n + 5 * decMult (k + 1) n * q := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have h2a := two_mul_T10_eq (T10^[k] (n + 5 * 2 ^ k * (2 * q)))
        have h2b := two_mul_T10_eq (T10^[k] n)
        rw [hchart_k, hpar_k, hiter] at h2a
        unfold decMult
        set a := branchMult (chartOf (T10^[k] n)) (decStepParity (T10^[k] n))
        have hlin : a * (T10^[k] n + 5 * decMult k n * (2 * q)) =
            a * T10^[k] n + 2 * (5 * (decMult k n * a) * q) := by ring
        rw [hlin] at h2a
        rw [hiter]
        omega
      refine ⟨hstep, fun j => ?_⟩
      by_cases hjk : j.val < k
      · exact hbits ⟨j.val, hjk⟩
      · have hj_eq : j.val = k := by omega
        rw [hj_eq]
        exact hpar_k

theorem decParityWord_add_five_mul_two_pow (k n q : ℕ) :
    decParityWord k (n + 5 * 2 ^ k * q) = decParityWord k n := by
  funext j
  exact (iterate_T10_add_five_mul_two_pow k n q).2 j

theorem decMult_add_five_mul_two_pow (k n q : ℕ) :
    decMult k (n + 5 * 2 ^ k * q) = decMult k n := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
      have hrewrite : n + 5 * 2 ^ (k + 1) * q = n + 5 * 2 ^ k * (2 * q) := by
        rw [pow_succ]; ring
      rw [hrewrite]
      unfold decMult
      have hiter := (iterate_T10_add_five_mul_two_pow k n (2 * q)).1
      have hchart : chartOf (T10^[k] (n + 5 * 2 ^ k * (2 * q))) = chartOf (T10^[k] n) := by
        rw [hiter, show T10^[k] n + 5 * decMult k n * (2 * q) =
          T10^[k] n + 5 * (decMult k n * (2 * q)) by ring, chartOf_add_five_mul]
      have hpar : decStepParity (T10^[k] (n + 5 * 2 ^ k * (2 * q))) = decStepParity (T10^[k] n) := by
        rw [hiter]; unfold decStepParity
        rw [show 5 * decMult k n * (2 * q) = 2 * (5 * decMult k n * q) by ring]
        have : (T10^[k] n + 2 * (5 * decMult k n * q)) % 2 = T10^[k] n % 2 := by omega
        rw [this]
      rw [ih (2 * q), hchart, hpar]

/-- **Sibling translation parity flip:** shifting `n ↦ n + 5 · 2^j` preserves chart and
steps `0, …, j - 1` and flips step `j` (because `5 · decMult j n` is odd). -/
theorem sibling_T10_parity_flip (j n : ℕ) :
    T10^[j] (n + 5 * 2 ^ j) = T10^[j] n + 5 * decMult j n ∧
    decStepParity (T10^[j] (n + 5 * 2 ^ j)) = !(decStepParity (T10^[j] n)) := by
  have h1 := (iterate_T10_add_five_mul_two_pow j n 1).1
  simp only [mul_one] at h1
  refine ⟨h1, ?_⟩
  rw [h1]
  have hodd := decMult_odd j n
  unfold decStepParity
  by_cases hp : T10^[j] n % 2 = 0
  · have : (T10^[j] n + 5 * decMult j n) % 2 = 1 := by omega
    simp [hp, this]
  · have : (T10^[j] n + 5 * decMult j n) % 2 = 0 := by omega
    have hp1 : T10^[j] n % 2 = 1 := by omega
    simp [hp1, this]

/-- Fixing both `chartOf n` (`n mod 5`) and the length-`k` parity word uniquely determines
`n mod (5 · 2^k)`. -/
theorem mod_five_two_pow_eq_of_chart_and_word {k n₁ n₂ : ℕ}
    (hc : chartOf n₁ = chartOf n₂)
    (hw : decParityWord k n₁ = decParityWord k n₂) :
    n₁ % (5 * 2 ^ k) = n₂ % (5 * 2 ^ k) := by
  have hmod5 : n₁ % 5 = n₂ % 5 := congrArg Fin.val hc
  have hmod2 : ∀ j ≤ k, n₁ % (2 ^ j) = n₂ % (2 ^ j) := by
    intro j hj
    induction j with
    | zero => simp only [pow_zero, Nat.mod_one]
    | succ j ih =>
        have hprev := ih (by omega)
        have h5j : n₁ % (5 * 2 ^ j) = n₂ % (5 * 2 ^ j) := by
          have hcop : Nat.Coprime 5 (2 ^ j) := Nat.Coprime.pow_right j (by decide)
          have hmod_eq : n₁ ≡ n₂ [MOD 5 * 2 ^ j] :=
            (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod5, hprev⟩
          exact hmod_eq
        set r := n₁ % (5 * 2 ^ j)
        have hr2 : r = n₂ % (5 * 2 ^ j) := h5j
        set q₁ := n₁ / (5 * 2 ^ j)
        set q₂ := n₂ / (5 * 2 ^ j)
        have hn1 : n₁ = r + 5 * 2 ^ j * q₁ := by
          dsimp [r, q₁]; rw [add_comm]; exact (Nat.div_add_mod n₁ (5 * 2 ^ j)).symm
        have hn2 : n₂ = r + 5 * 2 ^ j * q₂ := by
          rw [hr2]; dsimp [q₂]; rw [add_comm]; exact (Nat.div_add_mod n₂ (5 * 2 ^ j)).symm
        have hj_eq : decStepParity (T10^[j] n₁) = decStepParity (T10^[j] n₂) :=
          congrFun hw ⟨j, hj⟩
        rw [hn1, hn2] at hj_eq
        have h1 := (iterate_T10_add_five_mul_two_pow j r q₁).1
        have h2 := (iterate_T10_add_five_mul_two_pow j r q₂).1
        rw [h1, h2] at hj_eq
        have hodd := decMult_odd j r
        have h5odd : (5 * decMult j r) % 2 = 1 := by rw [Nat.mul_mod, hodd]
        have hqmod : q₁ % 2 = q₂ % 2 := by
          unfold decStepParity at hj_eq
          have hq1 : (T10^[j] r + 5 * decMult j r * q₁) % 2 = (T10^[j] r % 2 + q₁ % 2) % 2 := by
            rw [Nat.add_mod, Nat.mul_mod (5 * decMult j r), h5odd, one_mul, Nat.mod_mod]
          have hq2 : (T10^[j] r + 5 * decMult j r * q₂) % 2 = (T10^[j] r % 2 + q₂ % 2) % 2 := by
            rw [Nat.add_mod, Nat.mul_mod (5 * decMult j r), h5odd, one_mul, Nat.mod_mod]
          rw [hq1, hq2] at hj_eq
          have hiff : ((T10^[j] r % 2 + q₁ % 2) % 2 = 1) ↔ ((T10^[j] r % 2 + q₂ % 2) % 2 = 1) := by
            constructor <;> intro h
            · have : (((T10^[j] r % 2 + q₁ % 2) % 2 == 1) : Bool) = true := beq_iff_eq.mpr h
              rw [hj_eq] at this; exact beq_iff_eq.mp this
            · have : (((T10^[j] r % 2 + q₂ % 2) % 2 == 1) : Bool) = true := beq_iff_eq.mpr h
              rw [← hj_eq] at this; exact beq_iff_eq.mp this
          omega
        have h5_2j1 : n₁ % (5 * 2 ^ (j + 1)) = n₂ % (5 * 2 ^ (j + 1)) := by
          have hq1_split : q₁ = 2 * (q₁ / 2) + q₁ % 2 := by omega
          have hq2_split : q₂ = 2 * (q₂ / 2) + q₂ % 2 := by omega
          have h1' : n₁ = r + 5 * 2 ^ j * (q₁ % 2) + 5 * 2 ^ (j + 1) * (q₁ / 2) := by
            rw [hn1, pow_succ]
            conv_lhs => rw [hq1_split]
            ring
          have h2' : n₂ = r + 5 * 2 ^ j * (q₂ % 2) + 5 * 2 ^ (j + 1) * (q₂ / 2) := by
            rw [hn2, pow_succ]
            conv_lhs => rw [hq2_split]
            ring
          have hr_lt : r < 5 * 2 ^ j := Nat.mod_lt n₁ (by positivity)
          have hrem_lt : r + 5 * 2 ^ j * (q₁ % 2) < 5 * 2 ^ (j + 1) := by
            have hqle : q₁ % 2 ≤ 1 := by omega
            have hmul : 5 * 2 ^ j * (q₁ % 2) ≤ 5 * 2 ^ j * 1 := Nat.mul_le_mul_left _ hqle
            rw [pow_succ]; omega
          rw [h1', h2', hqmod, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
        have hdvd : 2 ^ (j + 1) ∣ 5 * 2 ^ (j + 1) := ⟨5, by ring⟩
        have hmod_dvd : ∀ m, m % (2 ^ (j + 1)) = (m % (5 * 2 ^ (j + 1))) % (2 ^ (j + 1)) :=
          fun m => (Nat.mod_mod_of_dvd m hdvd).symm
        rw [hmod_dvd n₁, hmod_dvd n₂, h5_2j1]
  have hcop : Nat.Coprime 5 (2 ^ k) := Nat.Coprime.pow_right k (by decide)
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod5, hmod2 k le_rfl⟩

/-- **Exact Base-10 Coding Bijection Modulo `5 · 2^k`:**
The map `x ↦ (chartOf x, decParityWord k x)` is a bijection `Fin (5 · 2^k) ≃ Fin 5 × (Fin k → Bool)`. -/
theorem decimal_coding_bijective (k : ℕ) :
    Function.Bijective (fun x : Fin (5 * 2 ^ k) => (chartOf x.val, decParityWord k x.val)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hc : chartOf x.val = chartOf y.val := congrArg Prod.fst hxy
    have hw : decParityWord k x.val = decParityWord k y.val := congrArg Prod.snd hxy
    have hmod := mod_five_two_pow_eq_of_chart_and_word hc hw
    rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hmod
    exact Fin.ext hmod
  · simp [Fintype.card_fin, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool]

/-! ## 3. Word-Level Automaton Transitions and Product Non-Uniqueness -/

theorem wordMult_pos (c : Fin 5) (w : List Bool) : 0 < wordMult c w := by
  induction w generalizing c with
  | nil => simp [wordMult]
  | cons b bs ih =>
      unfold wordMult
      exact Nat.mul_pos (branchMult_pos c b) (ih (stepChart c b))

theorem wordMult_odd (c : Fin 5) (w : List Bool) : wordMult c w % 2 = 1 := by
  induction w generalizing c with
  | nil => rfl
  | cons b bs ih =>
      unfold wordMult
      rw [Nat.mul_mod, branchMult_odd, ih]

/-- **Base-10 multiplier product non-uniqueness (`decimal-rate/README.md`):**
Unlike classical Collatz (where odd-step count fixes `3^s`), starting from chart `0`, the two
3-bit words `011` and `101` both have 2 odd steps yet distinct products `15 ≠ 45`. -/
theorem decimal_two_odd_product_nonunique :
    wordMult (0 : Fin 5) [false, true, true] = 15 ∧
    wordMult (0 : Fin 5) [true, false, true] = 45 := by
  decide

/-! ## 4. Perron Tilted Markov Law, Telescoping Bounds, & Mismatch MGF -/

theorem perron_rowSum_pos {v : Fin 5 → ℝ} (hv : ∀ c, 0 < v c) (t : ℝ) (c : Fin 5) :
    0 < perronRowSum v t c := by
  unfold perronRowSum
  have ha : (0 : ℝ) < (oddDigit c : ℝ) := Nat.cast_pos.mpr (oddDigit_pos c)
  have h1 : 0 < v (evenChart c) := hv (evenChart c)
  have h2 : 0 < (oddDigit c : ℝ) ^ t * v (oddChart c) :=
    mul_pos (Real.rpow_pos_of_pos ha t) (hv (oddChart c))
  linarith

theorem perron_prob_pos {v : Fin 5 → ℝ} (hv : ∀ c, 0 < v c) (t : ℝ) (c : Fin 5) (b : Bool) :
    0 < perronProb v t c b := by
  unfold perronProb
  have hden := perron_rowSum_pos hv t c
  cases b
  · exact div_pos (hv (evenChart c)) hden
  · have ha : (0 : ℝ) < (oddDigit c : ℝ) := Nat.cast_pos.mpr (oddDigit_pos c)
    exact div_pos (mul_pos (Real.rpow_pos_of_pos ha t) (hv (oddChart c))) hden

/-- **Exact Perron probability normalization `p_0 + p_1 = 1` on every chart.** -/
theorem perron_prob_sum_one {v : Fin 5 → ℝ} (hv : ∀ c, 0 < v c) (t : ℝ) (c : Fin 5) :
    perronProb v t c false + perronProb v t c true = 1 := by
  unfold perronProb
  have hne : perronRowSum v t c ≠ 0 := (perron_rowSum_pos hv t c).ne'
  simp only [Bool.false_eq_true, ↓reduceIte, ← add_div]
  exact div_self hne

/-- **Exact telescoping word-weight lower bound:**
If `∀ c, 2^(-t) · perronRowSum v t c / v c ≤ 2^H` and `0 < vmin ≤ v c ≤ vmax` for every
chart `c`, then every word `w` from chart `c` has Perron probability at least
`(vmin / vmax) · 2^(-H |w|) · (D(w) / 2^|w|)^t`. -/
theorem perron_word_weight_lower {v : Fin 5 → ℝ} {t H vmin vmax : ℝ}
    (hv : ∀ c, 0 < v c) (hmin_pos : 0 < vmin)
    (hbnd : ∀ c, vmin ≤ v c ∧ v c ≤ vmax)
    (hrow : ∀ c, (2 : ℝ) ^ (-t) * perronRowSum v t c / v c ≤ (2 : ℝ) ^ H)
    (c : Fin 5) (w : List Bool) :
    (vmin / vmax) * (2 : ℝ) ^ (-H * (w.length : ℝ)) *
      ((wordMult c w : ℝ) / (2 : ℝ) ^ w.length) ^ t ≤
      lawWordProb (perronProb v t) c w := by
  have haux : ∀ (w : List Bool) (c : Fin 5),
      (v (wordChart c w) / v c) * ((wordMult c w : ℝ) / (2 : ℝ) ^ w.length) ^ t *
        (2 : ℝ) ^ (-H * (w.length : ℝ)) ≤
        lawWordProb (perronProb v t) c w := by
    intro w
    induction w with
    | nil =>
        intro c
        simp [wordChart, wordMult, lawWordProb, div_self (hv c).ne']
    | cons b bs ih =>
        intro c
        set c' := stepChart c b
        have hstep_ratio :
            (v c' / v c) * ((branchMult c b : ℝ) / 2) ^ t * (2 : ℝ) ^ (-H) ≤
              perronProb v t c b := by
          have hvc : 0 < v c := hv c
          have hvc' : 0 < v c' := hv c'
          have hrs : 0 < perronRowSum v t c := perron_rowSum_pos hv t c
          have ha : (0 : ℝ) < (branchMult c b : ℝ) := Nat.cast_pos.mpr (branchMult_pos c b)
          have hpow_eq : ((branchMult c b : ℝ) / 2) ^ t =
              (branchMult c b : ℝ) ^ t * (2 : ℝ) ^ (-t) := by
            rw [Real.div_rpow ha.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          have hnum_eq : (branchMult c b : ℝ) ^ t * v c' =
              if b then (oddDigit c : ℝ) ^ t * v (oddChart c) else v (evenChart c) := by
            cases b
            · simp [c', stepChart, branchMult]
            · simp [c', stepChart, branchMult]
          have h2H_pos : (0 : ℝ) < (2 : ℝ) ^ H := Real.rpow_pos_of_pos (by norm_num) H
          have hrow_c := hrow c
          have hrow_mul : (2 : ℝ) ^ (-t) * perronRowSum v t c ≤ v c * (2 : ℝ) ^ H := by
            rwa [div_le_iff₀ hvc, mul_comm ((2 : ℝ) ^ H)] at hrow_c
          have h2neg : (2 : ℝ) ^ (-H) = ((2 : ℝ) ^ H)⁻¹ := Real.rpow_neg (by norm_num) H
          unfold perronProb
          rw [← hnum_eq, hpow_eq, h2neg]
          rw [le_div_iff₀ hrs]
          have halg : v c' / v c * ((branchMult c b : ℝ) ^ t * (2 : ℝ) ^ (-t)) * ((2 : ℝ) ^ H)⁻¹ *
              perronRowSum v t c =
              ((branchMult c b : ℝ) ^ t * v c') *
                (((2 : ℝ) ^ (-t) * perronRowSum v t c) / (v c * (2 : ℝ) ^ H)) := by
            field_simp [hvc.ne', h2H_pos.ne']
          rw [halg]
          have hle1 : ((2 : ℝ) ^ (-t) * perronRowSum v t c) / (v c * (2 : ℝ) ^ H) ≤ 1 :=
            (div_le_one (mul_pos hvc h2H_pos)).mpr hrow_mul
          have hcoeff_pos : 0 ≤ (branchMult c b : ℝ) ^ t * v c' :=
            mul_nonneg (Real.rpow_nonneg ha.le t) hvc'.le
          calc ((branchMult c b : ℝ) ^ t * v c') *
                (((2 : ℝ) ^ (-t) * perronRowSum v t c) / (v c * (2 : ℝ) ^ H))
              ≤ ((branchMult c b : ℝ) ^ t * v c') * 1 := mul_le_mul_of_nonneg_left hle1 hcoeff_pos
            _ = (branchMult c b : ℝ) ^ t * v c' := mul_one _
        have hrec := ih c'
        have hstep_nonneg : 0 ≤ (v c' / v c) * ((branchMult c b : ℝ) / 2) ^ t * (2 : ℝ) ^ (-H) := by
          have ha : (0 : ℝ) < (branchMult c b : ℝ) := Nat.cast_pos.mpr (branchMult_pos c b)
          exact mul_nonneg (mul_nonneg (div_nonneg (hv c').le (hv c).le)
            (Real.rpow_nonneg (div_nonneg ha.le (by norm_num)) t))
            (Real.rpow_nonneg (by norm_num) (-H))
        have hrec_nonneg : 0 ≤ (v (wordChart c' bs) / v c') *
            ((wordMult c' bs : ℝ) / (2 : ℝ) ^ bs.length) ^ t *
            (2 : ℝ) ^ (-H * (bs.length : ℝ)) := by
          have hm : (0 : ℝ) < (wordMult c' bs : ℝ) := Nat.cast_pos.mpr (wordMult_pos c' bs)
          exact mul_nonneg (mul_nonneg (div_nonneg (hv _).le (hv c').le)
            (Real.rpow_nonneg (div_nonneg hm.le (by positivity)) t))
            (Real.rpow_nonneg (by norm_num) _)
        have hprod := mul_le_mul hstep_ratio hrec hrec_nonneg (perron_prob_pos hv t c b).le
        have hcomb :
            ((v c' / v c) * ((branchMult c b : ℝ) / 2) ^ t * (2 : ℝ) ^ (-H)) *
              ((v (wordChart c' bs) / v c') *
                ((wordMult c' bs : ℝ) / (2 : ℝ) ^ bs.length) ^ t *
                (2 : ℝ) ^ (-H * (bs.length : ℝ))) =
            (v (wordChart c (b :: bs)) / v c) *
              ((wordMult c (b :: bs) : ℝ) / (2 : ℝ) ^ (b :: bs).length) ^ t *
              (2 : ℝ) ^ (-H * ((b :: bs).length : ℝ)) := by
          simp only [wordChart, wordMult, List.length_cons, Nat.cast_add, Nat.cast_one,
            Nat.cast_mul, pow_succ]
          have ha : (0 : ℝ) < (branchMult c b : ℝ) := Nat.cast_pos.mpr (branchMult_pos c b)
          have hm : (0 : ℝ) < (wordMult c' bs : ℝ) := Nat.cast_pos.mpr (wordMult_pos c' bs)
          have hpow1 : ((branchMult c b : ℝ) / 2) ^ t *
              ((wordMult c' bs : ℝ) / (2 : ℝ) ^ bs.length) ^ t =
              (((branchMult c b : ℝ) * (wordMult c' bs : ℝ)) / ((2 : ℝ) ^ bs.length * 2)) ^ t := by
            rw [← Real.mul_rpow (div_nonneg ha.le (by norm_num))
              (div_nonneg hm.le (by positivity))]
            congr 1; ring
          have hpow2 : (2 : ℝ) ^ (-H) * (2 : ℝ) ^ (-H * (bs.length : ℝ)) =
              (2 : ℝ) ^ (-H * ((bs.length : ℝ) + 1)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
          have hvc_div : v c' / v c * (v (wordChart c' bs) / v c') =
              v (wordChart c' bs) / v c := by
            field_simp [(hv c').ne', (hv c).ne']
          calc ((v c' / v c) * ((branchMult c b : ℝ) / 2) ^ t * (2 : ℝ) ^ (-H)) *
                ((v (wordChart c' bs) / v c') *
                  ((wordMult c' bs : ℝ) / (2 : ℝ) ^ bs.length) ^ t *
                  (2 : ℝ) ^ (-H * (bs.length : ℝ)))
              = (v c' / v c * (v (wordChart c' bs) / v c')) *
                  (((branchMult c b : ℝ) / 2) ^ t *
                    ((wordMult c' bs : ℝ) / (2 : ℝ) ^ bs.length) ^ t) *
                  ((2 : ℝ) ^ (-H) * (2 : ℝ) ^ (-H * (bs.length : ℝ))) := by ring
            _ = _ := by rw [hvc_div, hpow1, hpow2]
        rw [← hcomb]; exact hprod
  have h1 := haux w c
  have hvmax_pos : 0 < vmax := lt_of_lt_of_le hmin_pos ((hbnd c).1.trans (hbnd c).2)
  have hratio : vmin / vmax ≤ v (wordChart c w) / v c := by
    rw [div_le_div_iff₀ hvmax_pos (hv c)]
    exact mul_le_mul (hbnd (wordChart c w)).1 (hbnd c).2 (hv c).le (hv (wordChart c w)).le
  have hfac_nonneg : 0 ≤ (2 : ℝ) ^ (-H * (w.length : ℝ)) *
      ((wordMult c w : ℝ) / (2 : ℝ) ^ w.length) ^ t := by
    have hm : (0 : ℝ) < (wordMult c w : ℝ) := Nat.cast_pos.mpr (wordMult_pos c w)
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (div_nonneg hm.le (by positivity)) t)
  calc (vmin / vmax) * (2 : ℝ) ^ (-H * (w.length : ℝ)) *
          ((wordMult c w : ℝ) / (2 : ℝ) ^ w.length) ^ t
      = (vmin / vmax) * ((2 : ℝ) ^ (-H * (w.length : ℝ)) *
          ((wordMult c w : ℝ) / (2 : ℝ) ^ w.length) ^ t) := by ring
    _ ≤ (v (wordChart c w) / v c) * ((2 : ℝ) ^ (-H * (w.length : ℝ)) *
          ((wordMult c w : ℝ) / (2 : ℝ) ^ w.length) ^ t) :=
        mul_le_mul_of_nonneg_right hratio hfac_nonneg
    _ = (v (wordChart c w) / v c) * ((wordMult c w : ℝ) / (2 : ℝ) ^ w.length) ^ t *
          (2 : ℝ) ^ (-H * (w.length : ℝ)) := by ring
    _ ≤ lawWordProb (perronProb v t) c w := h1

/-- **Independent mismatch probability lower bound from bias bound `|2p - 1| ≤ b`:**
`p₁(1 - p₂) + (1 - p₁)p₂ = (1 - (2p₁ - 1)(2p₂ - 1)) / 2 ≥ (1 - b^2) / 2`. -/
theorem mismatch_prob_ge_of_bias {p₁ p₂ b : ℝ} (hb : 0 ≤ b)
    (h1 : |2 * p₁ - 1| ≤ b) (h2 : |2 * p₂ - 1| ≤ b) :
    (1 - b ^ 2) / 2 ≤ p₁ * (1 - p₂) + (1 - p₁) * p₂ := by
  have hident : p₁ * (1 - p₂) + (1 - p₁) * p₂ = (1 - (2 * p₁ - 1) * (2 * p₂ - 1)) / 2 := by ring
  rw [hident]
  have hprod : (2 * p₁ - 1) * (2 * p₂ - 1) ≤ b ^ 2 := by
    calc (2 * p₁ - 1) * (2 * p₂ - 1) ≤ |(2 * p₁ - 1) * (2 * p₂ - 1)| := le_abs_self _
      _ = |2 * p₁ - 1| * |2 * p₂ - 1| := abs_mul _ _
      _ ≤ b * b := mul_le_mul h1 h2 (abs_nonneg _) hb
      _ = b ^ 2 := (sq b).symm
  linarith

/-- **Inductive independent mismatch MGF bound (Lemma 19, `lem:mismatch-mgf`):**
If every chart has `p_0, p_1 ≥ 0`, `p_0 + p_1 = 1` and `|2 p_1 - 1| ≤ b`, then for every
`w ∈ [0, 1]`, `pairedMismatchMGF P w L c₁ c₂ ≤ (1 - μ + μ w)^L` where `μ = (1 - b^2) / 2`. -/
theorem independent_mismatch_mgf_bound {P : Fin 5 → Bool → ℝ} {b w : ℝ}
    (hpos : ∀ c a, 0 ≤ P c a)
    (hsum : ∀ c, P c false + P c true = 1)
    (hb : 0 ≤ b)
    (hbias : ∀ c, |2 * P c true - 1| ≤ b)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (L : ℕ) (c₁ c₂ : Fin 5) :
    pairedMismatchMGF P w L c₁ c₂ ≤ (1 - ((1 - b ^ 2) / 2) + ((1 - b ^ 2) / 2) * w) ^ L := by
  set μ := (1 - b ^ 2) / 2
  induction L generalizing c₁ c₂ with
  | zero => simp [pairedMismatchMGF]
  | succ L ih =>
      unfold pairedMismatchMGF
      have h00 := ih (evenChart c₁) (evenChart c₂)
      have h11 := ih (oddChart c₁) (oddChart c₂)
      have h01 := ih (evenChart c₁) (oddChart c₂)
      have h10 := ih (oddChart c₁) (evenChart c₂)
      have hm00 : P c₁ false * P c₂ false * pairedMismatchMGF P w L (evenChart c₁) (evenChart c₂) ≤
          P c₁ false * P c₂ false * (1 - μ + μ * w) ^ L :=
        mul_le_mul_of_nonneg_left h00 (mul_nonneg (hpos _ _) (hpos _ _))
      have hm11 : P c₁ true * P c₂ true * pairedMismatchMGF P w L (oddChart c₁) (oddChart c₂) ≤
          P c₁ true * P c₂ true * (1 - μ + μ * w) ^ L :=
        mul_le_mul_of_nonneg_left h11 (mul_nonneg (hpos _ _) (hpos _ _))
      have hm01 : P c₁ false * P c₂ true * pairedMismatchMGF P w L (evenChart c₁) (oddChart c₂) ≤
          P c₁ false * P c₂ true * (1 - μ + μ * w) ^ L :=
        mul_le_mul_of_nonneg_left h01 (mul_nonneg (hpos _ _) (hpos _ _))
      have hm10 : P c₁ true * P c₂ false * pairedMismatchMGF P w L (oddChart c₁) (evenChart c₂) ≤
          P c₁ true * P c₂ false * (1 - μ + μ * w) ^ L :=
        mul_le_mul_of_nonneg_left h10 (mul_nonneg (hpos _ _) (hpos _ _))
      have hstep :
          P c₁ false * P c₂ false * pairedMismatchMGF P w L (evenChart c₁) (evenChart c₂) +
          P c₁ true * P c₂ true * pairedMismatchMGF P w L (oddChart c₁) (oddChart c₂) +
          w * (P c₁ false * P c₂ true * pairedMismatchMGF P w L (evenChart c₁) (oddChart c₂) +
               P c₁ true * P c₂ false * pairedMismatchMGF P w L (oddChart c₁) (evenChart c₂)) ≤
          ((P c₁ false * P c₂ false + P c₁ true * P c₂ true) +
            w * (P c₁ false * P c₂ true + P c₁ true * P c₂ false)) * (1 - μ + μ * w) ^ L := by
        have hw_comb := mul_le_mul_of_nonneg_left (add_le_add hm01 hm10) hw0
        linarith
      have hp1f : P c₁ false = 1 - P c₁ true := by linarith [hsum c₁]
      have hp2f : P c₂ false = 1 - P c₂ true := by linarith [hsum c₂]
      set q := P c₁ false * P c₂ true + P c₁ true * P c₂ false
      have hq_ge : μ ≤ q := by
        have h := mismatch_prob_ge_of_bias hb (hbias c₁) (hbias c₂)
        have hq_eq : q = P c₁ true * (1 - P c₂ true) + (1 - P c₁ true) * P c₂ true := by
          dsimp [q]; rw [hp1f, hp2f]; ring
        dsimp [μ]; linarith
      have hsum_pair : (P c₁ false * P c₂ false + P c₁ true * P c₂ true) + q = 1 := by
        dsimp [q]; rw [hp1f, hp2f]; ring
      have hcoeff_le : (P c₁ false * P c₂ false + P c₁ true * P c₂ true) + w * q ≤ 1 - μ + μ * w := by
        have hdiff : 0 ≤ (q - μ) * (1 - w) := mul_nonneg (by linarith) (by linarith)
        linarith
      have hbase_nonneg : 0 ≤ 1 - μ + μ * w := by
        have h1 : 0 ≤ P c₁ false * P c₂ false + P c₁ true * P c₂ true :=
          add_nonneg (mul_nonneg (hpos _ _) (hpos _ _)) (mul_nonneg (hpos _ _) (hpos _ _))
        have h2 : 0 ≤ w * q :=
          mul_nonneg hw0 (add_nonneg (mul_nonneg (hpos _ _) (hpos _ _))
            (mul_nonneg (hpos _ _) (hpos _ _)))
        linarith
      have hpow_nonneg : 0 ≤ (1 - μ + μ * w) ^ L := pow_nonneg hbase_nonneg L
      have hmul := mul_le_mul_of_nonneg_right hcoeff_le hpow_nonneg
      rw [pow_succ']
      exact hstep.trans hmul

/-! ## 5. Chart-Automaton Strong Connectivity and Diagonal Potential Constancy -/

/-- Every chart `c₁ : Fin 5` reaches every chart `c₂ : Fin 5` in at most 3 steps of the
5-chart decimal automaton (Paper 2 Section 2). -/
theorem decimal_charts_strongly_connected (c₁ c₂ : Fin 5) :
    ∃ w : List Bool, w.length ≤ 3 ∧ wordChart c₁ w = c₂ := by
  fin_cases c₁ <;> fin_cases c₂
  · exact ⟨[], by decide, by decide⟩
  · exact ⟨[true, false, true], by decide, by decide⟩
  · exact ⟨[true, false, false], by decide, by decide⟩
  · exact ⟨[true], by decide, by decide⟩
  · exact ⟨[true, false], by decide, by decide⟩
  · exact ⟨[false, true], by decide, by decide⟩
  · exact ⟨[], by decide, by decide⟩
  · exact ⟨[false, false, false], by decide, by decide⟩
  · exact ⟨[false], by decide, by decide⟩
  · exact ⟨[false, false], by decide, by decide⟩
  · exact ⟨[true], by decide, by decide⟩
  · exact ⟨[false], by decide, by decide⟩
  · exact ⟨[], by decide, by decide⟩
  · exact ⟨[false, false], by decide, by decide⟩
  · exact ⟨[false, false, false], by decide, by decide⟩
  · exact ⟨[true], by decide, by decide⟩
  · exact ⟨[false, true], by decide, by decide⟩
  · exact ⟨[false, false], by decide, by decide⟩
  · exact ⟨[], by decide, by decide⟩
  · exact ⟨[false], by decide, by decide⟩
  · exact ⟨[false, true], by decide, by decide⟩
  · exact ⟨[true], by decide, by decide⟩
  · exact ⟨[false], by decide, by decide⟩
  · exact ⟨[true, false], by decide, by decide⟩
  · exact ⟨[], by decide, by decide⟩

/-- **Irreducibility diagonal-constancy theorem (Paper 2 Section 3.3):**
If `P(c, 0), P(c, 1) > 0` with `P(c, 0) + P(c, 1) = 1`, and a potential `V : Fin 5 → ℝ`
satisfies `P(c, 0) V(evenChart c) + P(c, 1) V(oddChart c) ≤ V c` on every chart `c`, then
`V` is constant across all five charts. -/
theorem diagonal_potential_const_of_bellman {P : Fin 5 → Bool → ℝ} {V : Fin 5 → ℝ}
    (hpos : ∀ c b, 0 < P c b)
    (hsum : ∀ c, P c false + P c true = 1)
    (hbell : ∀ c, P c false * V (evenChart c) + P c true * V (oddChart c) ≤ V c) :
    ∀ c₁ c₂ : Fin 5, V c₁ = V c₂ := by
  obtain ⟨cMin, _, hcMin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin 5)) V Finset.univ_nonempty
  have hmin : ∀ c : Fin 5, V cMin ≤ V c := fun c => hcMin c (Finset.mem_univ c)
  have hprop : ∀ c : Fin 5, V c = V cMin → ∀ b : Bool, V (stepChart c b) = V cMin := by
    intro c hc b
    have he := hmin (evenChart c)
    have ho := hmin (oddChart c)
    have h1 := hbell c
    rw [hc] at h1
    have hpe := hpos c false
    have hpo := hpos c true
    have hcomb : P c false * (V (evenChart c) - V cMin) +
        P c true * (V (oddChart c) - V cMin) ≤ 0 := by
      have hs := hsum c
      have heq : P c false * (V (evenChart c) - V cMin) + P c true * (V (oddChart c) - V cMin) =
          (P c false * V (evenChart c) + P c true * V (oddChart c)) -
            (P c false + P c true) * V cMin := by ring
      rw [heq, hs, one_mul]
      linarith
    have hterm_e : 0 ≤ P c false * (V (evenChart c) - V cMin) :=
      mul_nonneg hpe.le (by linarith)
    have hterm_o : 0 ≤ P c true * (V (oddChart c) - V cMin) :=
      mul_nonneg hpo.le (by linarith)
    cases b
    · have : P c false * (V (evenChart c) - V cMin) = 0 := by linarith
      have : V (evenChart c) - V cMin = 0 := (mul_eq_zero.mp this).resolve_left hpe.ne'
      simp [stepChart]; linarith
    · have : P c true * (V (oddChart c) - V cMin) = 0 := by linarith
      have : V (oddChart c) - V cMin = 0 := (mul_eq_zero.mp this).resolve_left hpo.ne'
      simp [stepChart]; linarith
  have hpath : ∀ w : List Bool, ∀ c : Fin 5, V c = V cMin → V (wordChart c w) = V cMin := by
    intro w
    induction w with
    | nil => intro c hc; exact hc
    | cons b bs ih =>
        intro c hc
        exact ih (stepChart c b) (hprop c hc b)
  have hall : ∀ c : Fin 5, V c = V cMin := by
    intro c
    obtain ⟨w, _, hw⟩ := decimal_charts_strongly_connected cMin c
    rw [← hw]
    exact hpath w cMin rfl
  intro c₁ c₂
  rw [hall c₁, hall c₂]

end OuroborosTwoWindow
