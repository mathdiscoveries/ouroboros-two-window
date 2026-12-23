/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import OuroborosTwoWindow.ChartCoding
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# 60-State Decimal Carry Automaton, Affine Swap Invariance, & `z = 1.002064` Certificate

Formalizes the core carry-coupling engine of Paper 2 (Theorem 8, Lemma 17,
Lemma 18, and Theorem 9):

1. **Exact 2-adic affine-step and swap invariance in `ℤ`:**
   - `odd_sq_mod_four`: every odd integer satisfies `a^2 ≡ 1 (mod 4)`.
   - `affine_step_carry_transition`: given `D · y = M · x + E` with odd `D, M`, odd branch
     multipliers `A, B`, and `2 x' = A x + a`, `2 y' = B y + b` (`b ≡ a + E (mod 2)`), the
     child relation `D' · y' = M' · x' + E'` has odd `D', M'`, exact integer offset `E'`,
     tracked slope `s' = (M' D') mod 4 = (s B A) mod 4`, and tracked offset parity
     `(E' D') mod 2 = ((B o + b - s' a) / 2) mod 2`, where `o = (E D) mod 4 ∈ {f, f + 2}` is the
     parent lift; the parity depends on `s`, `o` and the branch data `A, B, a, b`.
   - `swap_carry_state_invariant`: swapping `(x, y)` leaves both tracked residues `(s, f)`
     identically unchanged.
2. **Suffix-tilt (`u = 3/25`) probability brackets (`digitPow3_25_bounds`, `suffixProb_le_hi15`):**
   - Pure-`Nat` `25`-th power checks (`decide +kernel`) enclosing `a_c^{3/25}` and bounding all
     10 Perron edge probabilities from above at scale `10^{15}`.
3. **Pure-kernel 120-row carry-coupling certificate (`carry_all_rows_ok`, `carry_bellman_real_row`):**
   - Exact verification of all 5 identity rows (`i = j, s = 1, o = 0`) and all 115 strict
     Bellman rows at `z = 1.002064` with ZERO `native_decide`.
4. **Inductive paired-tree mismatch bound (`carry_paired_tree_bound`):**
   - Under the fixed suffix test-vector law `suffixProb := perronProb suffixVecR (3 / 25)`, for
     every depth `L`, every initial carry state `(i, j, s, f)`, and every shared-carry lift policy
     `tree : CarryTree L` (one shared high lift bit `oHigh` per parent node), the mismatch-weighted
     geometric-mean path sum satisfies `carryTreeSum i j s f tree ≤ V_max / V_min`
     (`1006667557482 / 982341012346`), yielding `O((1.002064)^{-h})` decay for paired suffixes
     with at least `h` mismatches.
-/

@[expose] public section

namespace OuroborosTwoWindow

/-! ## 1. Exact Integer Affine-Step Transition & Swap Invariance -/

theorem odd_sq_mod_four {a : ℤ} (ha : a % 2 = 1) : (a * a) % 4 = 1 := by
  have h : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases h with h1 | h3
  · rw [Int.mul_emod, h1]; decide
  · rw [Int.mul_emod, h3]; decide

theorem parent_lift_in_pair {E D : ℤ} (hD : D % 2 = 1) :
    (E * D) % 4 = E % 2 ∨ (E * D) % 4 = E % 2 + 2 := by
  have hmod2 : (E * D) % 2 = E % 2 := by
    rw [Int.mul_emod, hD, mul_one, Int.emod_emod]
  omega

/-- **Swap invariance of tracked carry residues (Theorem 8 swap invariance, `thm:carry-law`):**
Swapping `x` and `y` transforms `D · y = M · x + E` into `M · x = D · y + (-E)`, leaving
both tracked residues `s = (M · D) mod 4` and `f = E mod 2` identically invariant. -/
theorem swap_carry_state_invariant (D M E x y : ℤ) (hrel : D * y = M * x + E) :
    M * x = D * y + (-E) ∧
    (D * M) % 4 = (M * D) % 4 ∧
    (-E) % 2 = E % 2 := by
  refine ⟨by linarith, by rw [mul_comm], by omega⟩

/-- **Exact 2-adic affine-step carry transition in `ℤ`:**
If `D · y = M · x + E` (`D, M` odd), `2 x' = A x + a`, `2 y' = B y + b` (`A, B` odd,
`b ≡ a + E (mod 2)`), then `D' = D A`, `M' = M B`, `E' = (A B E + D A b - M B a) / 2`
satisfies exact integrality, `D' · y' = M' · x' + E'`, and the exact mod-4 / mod-2
automaton transition laws in terms of `s = (M D) mod 4`, parent lift `o = (E D) mod 4` and `A, B, a, b`. -/
theorem affine_step_carry_transition {D M E x y x' y' A B a b : ℤ}
    (hD : D % 2 = 1) (hM : M % 2 = 1) (hA : A % 2 = 1) (hB : B % 2 = 1)
    (hrel : D * y = M * x + E)
    (hx : 2 * x' = A * x + a) (hy : 2 * y' = B * y + b)
    (hb : b % 2 = (a + E) % 2) :
    let D' : ℤ := D * A
    let M' : ℤ := M * B
    let num : ℤ := A * B * E + D * A * b - M * B * a
    let E' : ℤ := num / 2
    let s : ℤ := (M * D) % 4
    let o : ℤ := (E * D) % 4
    let s' : ℤ := (s * B * A) % 4
    D' % 2 = 1 ∧ M' % 2 = 1 ∧ num % 2 = 0 ∧
    D' * y' = M' * x' + E' ∧
    (M' * D') % 4 = s' ∧
    (B * o + b - s' * a) % 2 = 0 ∧
    (E' * D') % 2 = ((B * o + b - s' * a) / 2) % 2 := by
  intro D' M' num E' s o s'
  have hD' : D' % 2 = 1 := by dsimp [D']; rw [Int.mul_emod, hD, hA]; norm_num
  have hM' : M' % 2 = 1 := by dsimp [M']; rw [Int.mul_emod, hM, hB]; norm_num
  have hnum_even : num % 2 = 0 := by
    have h1 : (A * B * E) % 2 = E % 2 := by
      rw [Int.mul_emod (A * B), Int.mul_emod A, hA, hB]; omega
    have h2 : (D * A * b) % 2 = b % 2 := by
      rw [Int.mul_emod (D * A), Int.mul_emod D, hD, hA]; omega
    have h3 : (M * B * a) % 2 = a % 2 := by
      rw [Int.mul_emod (M * B), Int.mul_emod M, hM, hB]; omega
    dsimp [num]
    omega
  have hrel' : D' * y' = M' * x' + E' := by
    have h2E' : 2 * E' = num := by dsimp [E']; omega
    have h2eq : 2 * (D' * y') = 2 * (M' * x' + E') := by
      calc 2 * (D' * y') = D * A * (2 * y') := by dsimp [D']; ring
        _ = D * A * (B * y + b) := by rw [hy]
        _ = A * B * (D * y) + D * A * b := by ring
        _ = A * B * (M * x + E) + D * A * b := by rw [hrel]
        _ = M * B * (A * x + a) + num := by dsimp [num]; ring
        _ = M * B * (2 * x') + 2 * E' := by rw [← hx, h2E']
        _ = 2 * (M' * x' + E') := by dsimp [M']; ring
    linarith
  have hs'_eq : (M' * D') % 4 = s' := by
    dsimp [M', D', s', s]
    have hcomm : M * B * (D * A) = (M * D) * B * A := by ring
    rw [hcomm]
    simp [Int.mul_emod]
  have hshift_mod4 : (2 * (E' * D')) % 4 = (B * o + b - s' * a) % 4 := by
    have h2E' : 2 * E' = num := by dsimp [E']; omega
    have hprod : 2 * (E' * D') = (A * A) * B * (E * D) + (D' * D') * b - (M' * D') * a := by
      calc 2 * (E' * D') = (2 * E') * D' := by ring
        _ = num * (D * A) := by rw [h2E']
        _ = (A * A) * B * (E * D) + (D' * D') * b - (M' * D') * a := by dsimp [num, D', M']; ring
    rw [hprod]
    have hAA : (A * A) % 4 = 1 := odd_sq_mod_four hA
    have hDD : (D' * D') % 4 = 1 := odd_sq_mod_four hD'
    have hterm1 : ((A * A) * B * (E * D)) % 4 = (B * o) % 4 := by
      dsimp [o]
      have h1 : ((A * A) * B) % 4 = B % 4 := by
        rw [Int.mul_emod, hAA, one_mul, Int.emod_emod]
      rw [Int.mul_emod ((A * A) * B), h1, Int.mul_emod B, Int.emod_emod]
    have hterm2 : ((D' * D') * b) % 4 = b % 4 := by
      rw [Int.mul_emod, hDD, one_mul, Int.emod_emod]
    have hterm3 : ((M' * D') * a) % 4 = (s' * a) % 4 := by
      simp [Int.mul_emod, hs'_eq]
    omega
  have hshift_even : (B * o + b - s' * a) % 2 = 0 := by
    have : (2 * (E' * D')) % 4 = 0 ∨ (2 * (E' * D')) % 4 = 2 := by omega
    omega
  have hnext_f : (E' * D') % 2 = ((B * o + b - s' * a) / 2) % 2 := by
    omega
  exact ⟨hD', hM', hnum_even, hrel', hs'_eq, hshift_even, hnext_f⟩

/-! ## 2. Suffix-Tilt (`u = 3 / 25`) Perron Law & Pure-`Nat` Brackets -/

theorem suffixVec_pos (c : Fin 5) : 0 < suffixVecR c := by
  unfold suffixVecR suffixVec
  fin_cases c <;> norm_num

/-- Certified `10^{15}`-scaled lower/upper brackets for `(oddDigit c)^{3/25}`. -/
def digitPowLo15 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 1213043571172630
  | 1 => 1000000000000000
  | 2 => 1263024470253641
  | 3 => 1140918311614753
  | _ => 1301694593777858

def digitPowHi15 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 1213043571172631
  | 1 => 1000000000000001
  | 2 => 1263024470253642
  | 3 => 1140918311614754
  | _ => 1301694593777859

/-- Pure-`Nat` `25`-th power verification of all 5 `(oddDigit c)^{3/25}` brackets. -/
theorem digitPow3_25_nat_ok (c : Fin 5) :
    (digitPowLo15 c) ^ 25 ≤ (oddDigit c) ^ 3 * (10 ^ 15) ^ 25 ∧
    (oddDigit c) ^ 3 * (10 ^ 15) ^ 25 ≤ (digitPowHi15 c) ^ 25 := by
  fin_cases c <;> constructor <;> decide +kernel

/-- Real-valued `(oddDigit c)^{3/25}` bracket lifted from `digitPow3_25_nat_ok`. -/
theorem digitPow3_25_bounds (c : Fin 5) :
    (digitPowLo15 c : ℝ) / 10 ^ 15 ≤ (oddDigit c : ℝ) ^ (3 / 25 : ℝ) ∧
    (oddDigit c : ℝ) ^ (3 / 25 : ℝ) ≤ (digitPowHi15 c : ℝ) / 10 ^ 15 := by
  have hnat := digitPow3_25_nat_ok c
  have ha_pos : (0 : ℝ) < (oddDigit c : ℝ) := Nat.cast_pos.mpr (oddDigit_pos c)
  have hpow25 : ((oddDigit c : ℝ) ^ (3 / 25 : ℝ)) ^ (25 : ℕ) = (oddDigit c : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast ((oddDigit c : ℝ) ^ (3 / 25 : ℝ)) 25,
      ← Real.rpow_mul ha_pos.le]
    norm_num
  have hlo25 : ((digitPowLo15 c : ℝ) / 10 ^ 15) ^ (25 : ℕ) ≤
      ((oddDigit c : ℝ) ^ (3 / 25 : ℝ)) ^ (25 : ℕ) := by
    rw [hpow25, div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast hnat.1
  have hhi25 : ((oddDigit c : ℝ) ^ (3 / 25 : ℝ)) ^ (25 : ℕ) ≤
      ((digitPowHi15 c : ℝ) / 10 ^ 15) ^ (25 : ℕ) := by
    rw [hpow25, div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast hnat.2
  have hr_nonneg : 0 ≤ (oddDigit c : ℝ) ^ (3 / 25 : ℝ) := Real.rpow_nonneg ha_pos.le _
  constructor
  · exact le_of_pow_le_pow_left₀ (by decide : 25 ≠ 0) hr_nonneg hlo25
  · exact le_of_pow_le_pow_left₀ (by decide : 25 ≠ 0) (by positivity) hhi25

/-- Certified `10^{15}`-scaled upper bounds on all 10 suffix-tilt edge probabilities. -/
def suffixProbHi15 (c : Fin 5) (b : Bool) : ℕ :=
  match c.val, b with
  | 0, false => 461726715524731
  | 0, true  => 538273284475270
  | 1, false => 538273284475271
  | 1, true  => 461726715524731
  | 2, false => 394928530976203
  | 2, true  => 605071469023798
  | 3, false => 451851622763636
  | 3, true  => 548148377236366
  | _, false => 473176135175434
  | _, true  => 526823864824567

private theorem suffixProb_hi15_nat_ok (c : Fin 5) :
    suffixVec (evenChart c) * 10 ^ 15 * 10 ^ 15 ≤
      suffixProbHi15 c false * (suffixVec (evenChart c) * 10 ^ 15 +
        digitPowLo15 c * suffixVec (oddChart c)) ∧
    digitPowHi15 c * suffixVec (oddChart c) * 10 ^ 15 ≤
      suffixProbHi15 c true * (suffixVec (evenChart c) * 10 ^ 15 +
        digitPowHi15 c * suffixVec (oddChart c)) := by
  fin_cases c <;> constructor <;> decide +kernel

/-- Real-valued upper bound `suffixProb c b ≤ suffixProbHi15 c b / 10^{15}` for all 10 edges. -/
theorem suffixProb_le_hi15 (c : Fin 5) (b : Bool) :
    suffixProb c b ≤ (suffixProbHi15 c b : ℝ) / 10 ^ 15 := by
  have hdig := digitPow3_25_bounds c
  have hnat := suffixProb_hi15_nat_ok c
  have hve : 0 < suffixVecR (evenChart c) := suffixVec_pos (evenChart c)
  have hvo : 0 < suffixVecR (oddChart c) := suffixVec_pos (oddChart c)
  have hrs : 0 < perronRowSum suffixVecR (3 / 25 : ℝ) c :=
    perron_rowSum_pos suffixVec_pos (3 / 25 : ℝ) c
  unfold suffixProb perronProb
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hden_ge : suffixVecR (evenChart c) +
        ((digitPowLo15 c : ℝ) / 10 ^ 15) * suffixVecR (oddChart c) ≤
        perronRowSum suffixVecR (3 / 25 : ℝ) c := by
      unfold perronRowSum
      have := mul_le_mul_of_nonneg_right hdig.1 hvo.le
      linarith
    have hden_pos : 0 < suffixVecR (evenChart c) +
        ((digitPowLo15 c : ℝ) / 10 ^ 15) * suffixVecR (oddChart c) := by positivity
    have hstep1 : suffixVecR (evenChart c) / perronRowSum suffixVecR (3 / 25 : ℝ) c ≤
        suffixVecR (evenChart c) / (suffixVecR (evenChart c) +
          ((digitPowLo15 c : ℝ) / 10 ^ 15) * suffixVecR (oddChart c)) :=
      div_le_div_of_nonneg_left hve.le hden_pos hden_ge
    have hstep2 : suffixVecR (evenChart c) / (suffixVecR (evenChart c) +
        ((digitPowLo15 c : ℝ) / 10 ^ 15) * suffixVecR (oddChart c)) ≤
        (suffixProbHi15 c false : ℝ) / 10 ^ 15 := by
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      have hr : ((suffixVec (evenChart c) * 10 ^ 15 * 10 ^ 15 : ℕ) : ℝ) ≤
          ((suffixProbHi15 c false * (suffixVec (evenChart c) * 10 ^ 15 +
            digitPowLo15 c * suffixVec (oddChart c)) : ℕ) : ℝ) := by
        exact_mod_cast hnat.1
      unfold suffixVecR
      push_cast at hr
      have hscale : (0 : ℝ) < (10 ^ 15 : ℝ) := by positivity
      have hmul : (suffixVec (evenChart c) : ℝ) * 10 ^ 15 * 10 ^ 15 ≤
          (suffixProbHi15 c false : ℝ) *
            ((suffixVec (evenChart c) : ℝ) + (digitPowLo15 c : ℝ) / 10 ^ 15 *
              (suffixVec (oddChart c) : ℝ)) * 10 ^ 15 := by
        calc (suffixVec (evenChart c) : ℝ) * 10 ^ 15 * 10 ^ 15
            ≤ (suffixProbHi15 c false : ℝ) *
                ((suffixVec (evenChart c) : ℝ) * 10 ^ 15 +
                  (digitPowLo15 c : ℝ) * (suffixVec (oddChart c) : ℝ)) := by
                norm_num; exact hr
          _ = _ := by field_simp [hscale.ne']
      exact le_of_mul_le_mul_right hmul hscale
    exact hstep1.trans hstep2
  · simp only [↓reduceIte]
    have h1 : (oddDigit c : ℝ) ^ (3 / 25 : ℝ) * suffixVecR (oddChart c) /
        perronRowSum suffixVecR (3 / 25 : ℝ) c ≤
        ((digitPowHi15 c : ℝ) / 10 ^ 15 * suffixVecR (oddChart c)) /
        (suffixVecR (evenChart c) + (digitPowHi15 c : ℝ) / 10 ^ 15 * suffixVecR (oddChart c)) := by
      have hden_pos : 0 < suffixVecR (evenChart c) +
          (digitPowHi15 c : ℝ) / 10 ^ 15 * suffixVecR (oddChart c) := by positivity
      rw [div_le_div_iff₀ hrs hden_pos]
      unfold perronRowSum
      have hdiff : ((oddDigit c : ℝ) ^ (3 / 25 : ℝ) * suffixVecR (oddChart c)) *
          (suffixVecR (evenChart c) + (digitPowHi15 c : ℝ) / 10 ^ 15 * suffixVecR (oddChart c)) -
          ((digitPowHi15 c : ℝ) / 10 ^ 15 * suffixVecR (oddChart c)) *
          (suffixVecR (evenChart c) + (oddDigit c : ℝ) ^ (3 / 25 : ℝ) * suffixVecR (oddChart c)) =
          suffixVecR (evenChart c) * suffixVecR (oddChart c) *
            ((oddDigit c : ℝ) ^ (3 / 25 : ℝ) - (digitPowHi15 c : ℝ) / 10 ^ 15) := by ring
      have hle0 : suffixVecR (evenChart c) * suffixVecR (oddChart c) *
            ((oddDigit c : ℝ) ^ (3 / 25 : ℝ) - (digitPowHi15 c : ℝ) / 10 ^ 15) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hve.le hvo.le) (by linarith [hdig.2])
      linarith
    have hden_pos : 0 < suffixVecR (evenChart c) +
        (digitPowHi15 c : ℝ) / 10 ^ 15 * suffixVecR (oddChart c) := by positivity
    have h2 : ((digitPowHi15 c : ℝ) / 10 ^ 15 * suffixVecR (oddChart c)) /
        (suffixVecR (evenChart c) + (digitPowHi15 c : ℝ) / 10 ^ 15 * suffixVecR (oddChart c)) ≤
        (suffixProbHi15 c true : ℝ) / 10 ^ 15 := by
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      have hr : ((digitPowHi15 c * suffixVec (oddChart c) * 10 ^ 15 : ℕ) : ℝ) ≤
          ((suffixProbHi15 c true * (suffixVec (evenChart c) * 10 ^ 15 +
            digitPowHi15 c * suffixVec (oddChart c)) : ℕ) : ℝ) := by
        exact_mod_cast hnat.2
      unfold suffixVecR
      push_cast at hr
      have hscale : (0 : ℝ) < (10 ^ 15 : ℝ) := by positivity
      have hmul : ((digitPowHi15 c : ℝ) / 10 ^ 15 * (suffixVec (oddChart c) : ℝ) * 10 ^ 15) *
          10 ^ 15 ≤ ((suffixProbHi15 c true : ℝ) *
            ((suffixVec (evenChart c) : ℝ) +
              (digitPowHi15 c : ℝ) / 10 ^ 15 * (suffixVec (oddChart c) : ℝ))) * 10 ^ 15 := by
        calc ((digitPowHi15 c : ℝ) / 10 ^ 15 * (suffixVec (oddChart c) : ℝ) * 10 ^ 15) * 10 ^ 15
            = (digitPowHi15 c : ℝ) * (suffixVec (oddChart c) : ℝ) * 10 ^ 15 := by
                field_simp [hscale.ne']
          _ ≤ (suffixProbHi15 c true : ℝ) *
                ((suffixVec (evenChart c) : ℝ) * 10 ^ 15 +
                  (digitPowHi15 c : ℝ) * (suffixVec (oddChart c) : ℝ)) := by
                norm_num; exact hr
          _ = _ := by field_simp [hscale.ne']
      exact le_of_mul_le_mul_right hmul hscale
    exact h1.trans h2

/-- Certified row ratio upper bound `perronRowSum suffixVecR (3/25) c / suffixVecR c < 21657832792 / 10^10`
for all 5 charts (used in `Certificates.lean` to prove `log_2(rowRatio) - 3/25 < 0.994888886`). -/
theorem suffix_row_ratio_lt (c : Fin 5) :
    perronRowSum suffixVecR (3 / 25 : ℝ) c / suffixVecR c < 21657832792 / 10 ^ 10 := by
  have hnat : (suffixVec (evenChart c) * 10 ^ 15 + digitPowHi15 c * suffixVec (oddChart c)) *
      10 ^ 10 < 21657832792 * (suffixVec c * 10 ^ 15) := by
    fin_cases c <;> decide +kernel
  have hdig := (digitPow3_25_bounds c).2
  have hvc := suffixVec_pos c
  have hvo := suffixVec_pos (oddChart c)
  rw [div_lt_iff₀ hvc]
  unfold perronRowSum
  have h1 : suffixVecR (evenChart c) + (oddDigit c : ℝ) ^ (3 / 25 : ℝ) * suffixVecR (oddChart c) ≤
      suffixVecR (evenChart c) + (digitPowHi15 c : ℝ) / 10 ^ 15 * suffixVecR (oddChart c) := by
    have := mul_le_mul_of_nonneg_right hdig hvo.le; linarith
  have hr : ((suffixVec (evenChart c) * 10 ^ 15 + digitPowHi15 c * suffixVec (oddChart c)) *
      10 ^ 10 : ℝ) < ((21657832792 * (suffixVec c * 10 ^ 15) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  unfold suffixVecR at h1 ⊢
  push_cast at hr
  have hscale : (0 : ℝ) < (10 ^ 15 * 10 ^ 10 : ℝ) := by positivity
  have h2 : (suffixVec (evenChart c) : ℝ) +
      (digitPowHi15 c : ℝ) / 10 ^ 15 * (suffixVec (oddChart c) : ℝ) <
      21657832792 / 10 ^ 10 * (suffixVec c : ℝ) := by
    have hmul : ((suffixVec (evenChart c) : ℝ) +
        (digitPowHi15 c : ℝ) / 10 ^ 15 * (suffixVec (oddChart c) : ℝ)) * (10 ^ 15 * 10 ^ 10) <
        (21657832792 / 10 ^ 10 * (suffixVec c : ℝ)) * (10 ^ 15 * 10 ^ 10) := by
      have hl : ((suffixVec (evenChart c) : ℝ) +
          (digitPowHi15 c : ℝ) / 10 ^ 15 * (suffixVec (oddChart c) : ℝ)) * (10 ^ 15 * 10 ^ 10) =
          ((suffixVec (evenChart c) : ℝ) * 10 ^ 15 +
            (digitPowHi15 c : ℝ) * (suffixVec (oddChart c) : ℝ)) * 10 ^ 10 := by ring
      have hr' : (21657832792 / 10 ^ 10 * (suffixVec c : ℝ)) * (10 ^ 15 * 10 ^ 10) =
          21657832792 * ((suffixVec c : ℝ) * 10 ^ 15) := by ring
      rw [hl, hr']; norm_num at hr ⊢; exact hr
    exact lt_of_mul_lt_mul_right hmul hscale.le
  exact lt_of_le_of_lt h1 h2

/-! ## 3. 60-State Carry Automaton & Pure-Kernel `z = 1.002064` Certificate -/

theorem pairIdx_symm (i j : Fin 5) : pairIdx i j = pairIdx j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem carryPotential_bounds (p : Fin 15) (s f : Bool) :
    carryVMin ≤ carryPotential p s f ∧ carryPotential p s f ≤ carryVMax := by
  fin_cases p <;> cases s <;> cases f <;> constructor <;> decide

theorem carryPotential_diag_id (i : Fin 5) :
    carryPotential (pairIdx i i) false false = 1000000000000 := by
  fin_cases i <;> rfl

def carryMarkNum (flip : Bool) : ℕ :=
  if flip then 1002064 else 1000000

/-- Check one carry row `(i, j, sIsThree, flip, oHigh)`:
exact identity when `i = j ∧ ¬sIsThree ∧ ¬flip ∧ ¬oHigh`, strict `Nat` inequality otherwise. -/
def checkCarryRow (i j : Fin 5) (sIsThree flip oHigh : Bool) : Bool :=
  let parent := carryPotential (pairIdx i j) sIsThree flip
  let b0 := xor false flip
  let b1 := xor true flip
  let c0 := carryPotential (pairIdx (stepChart i false) (stepChart j b0))
      (carryNextS i j sIsThree flip false) (carryNextF i j sIsThree flip oHigh false)
  let c1 := carryPotential (pairIdx (stepChart i true) (stepChart j b1))
      (carryNextS i j sIsThree flip true) (carryNextF i j sIsThree flip oHigh true)
  if i = j ∧ !sIsThree ∧ !flip ∧ !oHigh then
    decide (c0 = parent ∧ c1 = parent)
  else
    let gm0 := Nat.sqrt (suffixProbHi15 i false * suffixProbHi15 j b0) + 1
    let gm1 := Nat.sqrt (suffixProbHi15 i true * suffixProbHi15 j b1) + 1
    decide (carryMarkNum flip * (gm0 * c0 + gm1 * c1) < parent * 1000000 * 10 ^ 15)

/-- **Pure-Kernel Verification of All 120 Carry-Coupling Rows (`5` identities + `115` strict rows):**
Checked over all ordered `(i, j) : Fin 5 × Fin 5` (200 ordered rows; the 60 states with `i ≤ j`, two parent
lifts each, give the 120 unordered rows) by pure-`Nat` `decide +kernel` with ZERO `native_decide`. -/
theorem carry_all_rows_ok :
    ∀ (i j : Fin 5) (sIsThree flip oHigh : Bool),
      checkCarryRow i j sIsThree flip oHigh = true := by
  decide +kernel

/-- Exact count of unordered rows: 5 identity rows + 115 strict rows = 120 total. -/
theorem carry_row_count_115_strict_5_identity :
    let all := (List.finRange 5).flatMap fun i =>
      (List.finRange 5).filter (fun j => i.val ≤ j.val) |>.flatMap fun j =>
        [false, true].flatMap fun s =>
          [false, true].flatMap fun f =>
            [false, true].map fun oH => (i, j, s, f, oH)
    all.length = 120 ∧
    (all.filter fun (i, j, s, f, oH) => i = j && !s && !f && !oH).length = 5 ∧
    (all.filter fun (i, j, s, f, oH) => !(i = j && !s && !f && !oH)).length = 115 := by
  decide +kernel

/-- **Real-Valued Carry-Coupling Bellman Inequality (`z = 1.002064`):**
For EVERY state `(i, j, sIsThree, flip)` and EVERY shared parent lift `oHigh : Bool`:
`z^flip · ∑_{a ∈ {false, true}} √(p_{i,a} · p_{j,a⊕flip}) · V(child_a) ≤ V(parent)`. -/
theorem carry_bellman_real_row (i j : Fin 5) (sIsThree flip oHigh : Bool) :
    (if flip then (1002064 / 10 ^ 6 : ℝ) else 1) *
      (Real.sqrt (suffixProb i false * suffixProb j (xor false flip)) *
        (carryPotential (pairIdx (stepChart i false) (stepChart j (xor false flip)))
          (carryNextS i j sIsThree flip false) (carryNextF i j sIsThree flip oHigh false) : ℝ) +
       Real.sqrt (suffixProb i true * suffixProb j (xor true flip)) *
        (carryPotential (pairIdx (stepChart i true) (stepChart j (xor true flip)))
          (carryNextS i j sIsThree flip true) (carryNextF i j sIsThree flip oHigh true) : ℝ)) ≤
      (carryPotential (pairIdx i j) sIsThree flip : ℝ) := by
  have hok := carry_all_rows_ok i j sIsThree flip oHigh
  unfold checkCarryRow at hok
  dsimp only at hok
  split_ifs at hok with hid
  · simp only [decide_eq_true_eq] at hok
    obtain ⟨hij, hs, hf, _⟩ := hid
    have hf' : flip = false := by cases flip <;> simp_all
    subst hij; subst hf'
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Bool.xor_false] at hok ⊢
    rw [hok.1, hok.2]
    have hpe : 0 ≤ suffixProb i false := (perron_prob_pos suffixVec_pos _ i false).le
    have hpo : 0 ≤ suffixProb i true := (perron_prob_pos suffixVec_pos _ i true).le
    rw [Real.sqrt_mul_self hpe, Real.sqrt_mul_self hpo]
    have hsum : suffixProb i false + suffixProb i true = 1 :=
      perron_prob_sum_one suffixVec_pos (3 / 25 : ℝ) i
    apply le_of_eq
    calc suffixProb i false * (carryPotential (pairIdx i i) sIsThree false : ℝ) +
          suffixProb i true * (carryPotential (pairIdx i i) sIsThree false : ℝ)
        = (suffixProb i false + suffixProb i true) *
            (carryPotential (pairIdx i i) sIsThree false : ℝ) := by ring
      _ = (carryPotential (pairIdx i i) sIsThree false : ℝ) := by rw [hsum, one_mul]
  · simp only [decide_eq_true_eq] at hok
    have hgm_bound : ∀ a : Bool,
        Real.sqrt (suffixProb i a * suffixProb j (xor a flip)) ≤
          ((Nat.sqrt (suffixProbHi15 i a * suffixProbHi15 j (xor a flip)) + 1 : ℕ) : ℝ) / 10 ^ 15 := by
      intro a
      have h1 := suffixProb_le_hi15 i a
      have h2 := suffixProb_le_hi15 j (xor a flip)
      have hp1 : 0 ≤ suffixProb i a := (perron_prob_pos suffixVec_pos _ i a).le
      have hp2 : 0 ≤ suffixProb j (xor a flip) := (perron_prob_pos suffixVec_pos _ j _).le
      have hprod : suffixProb i a * suffixProb j (xor a flip) ≤
          ((suffixProbHi15 i a : ℝ) / 10 ^ 15) * ((suffixProbHi15 j (xor a flip) : ℝ) / 10 ^ 15) :=
        mul_le_mul h1 h2 hp2 (by positivity)
      have hlt_sq : suffixProbHi15 i a * suffixProbHi15 j (xor a flip) <
          (Nat.sqrt (suffixProbHi15 i a * suffixProbHi15 j (xor a flip)) + 1) ^ 2 := by
        rw [sq]; exact Nat.lt_succ_sqrt _
      have hsq_le : ((suffixProbHi15 i a : ℝ) / 10 ^ 15) *
          ((suffixProbHi15 j (xor a flip) : ℝ) / 10 ^ 15) ≤
          (((Nat.sqrt (suffixProbHi15 i a * suffixProbHi15 j (xor a flip)) + 1 : ℕ) : ℝ) / 10 ^ 15) ^ 2 := by
        rw [div_pow, div_mul_div_comm, ← sq]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast hlt_sq.le
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hprod.trans hsq_le⟩
    have hg0 := hgm_bound false
    have hg1 := hgm_bound true
    set c0 := carryPotential (pairIdx (stepChart i false) (stepChart j (xor false flip)))
        (carryNextS i j sIsThree flip false) (carryNextF i j sIsThree flip oHigh false)
    set c1 := carryPotential (pairIdx (stepChart i true) (stepChart j (xor true flip)))
        (carryNextS i j sIsThree flip true) (carryNextF i j sIsThree flip oHigh true)
    set gm0 := Nat.sqrt (suffixProbHi15 i false * suffixProbHi15 j (xor false flip)) + 1
    set gm1 := Nat.sqrt (suffixProbHi15 i true * suffixProbHi15 j (xor true flip)) + 1
    set parent := carryPotential (pairIdx i j) sIsThree flip
    have hsum_le :
        Real.sqrt (suffixProb i false * suffixProb j (xor false flip)) * (c0 : ℝ) +
        Real.sqrt (suffixProb i true * suffixProb j (xor true flip)) * (c1 : ℝ) ≤
        ((gm0 : ℝ) / 10 ^ 15) * (c0 : ℝ) + ((gm1 : ℝ) / 10 ^ 15) * (c1 : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_right hg0 (Nat.cast_nonneg c0))
        (mul_le_mul_of_nonneg_right hg1 (Nat.cast_nonneg c1))
    have hmark_pos : (0 : ℝ) ≤ if flip then (1002064 / 10 ^ 6 : ℝ) else 1 := by
      cases flip <;> norm_num
    have h1 := mul_le_mul_of_nonneg_left hsum_le hmark_pos
    have h2 : (if flip then (1002064 / 10 ^ 6 : ℝ) else 1) *
        (((gm0 : ℝ) / 10 ^ 15) * (c0 : ℝ) + ((gm1 : ℝ) / 10 ^ 15) * (c1 : ℝ)) < (parent : ℝ) := by
      have hr : ((carryMarkNum flip * (gm0 * c0 + gm1 * c1) : ℕ) : ℝ) <
          ((parent * 1000000 * 10 ^ 15 : ℕ) : ℝ) := by
        exact_mod_cast hok
      have hscale : (0 : ℝ) < (1000000 * 10 ^ 15 : ℝ) := by positivity
      cases flip
      · simp only [carryMarkNum, Bool.false_eq_true, ↓reduceIte, one_mul] at hr ⊢
        push_cast at hr
        have hmul : (((gm0 : ℝ) / 10 ^ 15) * (c0 : ℝ) + ((gm1 : ℝ) / 10 ^ 15) * (c1 : ℝ)) *
            (1000000 * 10 ^ 15) < (parent : ℝ) * (1000000 * 10 ^ 15) := by
          have hl : (((gm0 : ℝ) / 10 ^ 15) * (c0 : ℝ) + ((gm1 : ℝ) / 10 ^ 15) * (c1 : ℝ)) *
              (1000000 * 10 ^ 15) = 1000000 * ((gm0 : ℝ) * (c0 : ℝ) + (gm1 : ℝ) * (c1 : ℝ)) := by
            ring
          rw [hl]; linarith
        exact lt_of_mul_lt_mul_right hmul hscale.le
      · simp only [carryMarkNum, ↓reduceIte] at hr ⊢
        push_cast at hr
        have hmul : ((1002064 / 10 ^ 6 : ℝ) *
            (((gm0 : ℝ) / 10 ^ 15) * (c0 : ℝ) + ((gm1 : ℝ) / 10 ^ 15) * (c1 : ℝ))) *
            (1000000 * 10 ^ 15) < (parent : ℝ) * (1000000 * 10 ^ 15) := by
          have hl : ((1002064 / 10 ^ 6 : ℝ) *
              (((gm0 : ℝ) / 10 ^ 15) * (c0 : ℝ) + ((gm1 : ℝ) / 10 ^ 15) * (c1 : ℝ))) *
              (1000000 * 10 ^ 15) = 1002064 * ((gm0 : ℝ) * (c0 : ℝ) + (gm1 : ℝ) * (c1 : ℝ)) := by
            ring
          rw [hl]; linarith
        exact lt_of_mul_lt_mul_right hmul hscale.le
    exact h1.trans h2.le

/-! ## 4. Inductive Paired-Tree Mismatch Bound -/

/-- **Inductive Paired-Tree Carry Bound (Theorem 9, `thm:carry-tree`):**
Under the fixed suffix test-vector law `suffixProb := perronProb suffixVecR (3 / 25)`, for EVERY
depth `L`, EVERY initial carry state `(i, j, s, f)`, and EVERY shared-carry lift tree
`tree : CarryTree L` (one shared high lift bit `oHigh` per parent node):
`carryTreeSum i j s f tree ≤ V(i, j, s, f) / V_min ≤ V_max / V_min`. -/
theorem carry_paired_tree_bound {L : ℕ} (i j : Fin 5) (s f : Bool) (tree : CarryTree L) :
    carryTreeSum i j s f tree ≤ (carryPotential (pairIdx i j) s f : ℝ) / (carryVMin : ℝ) := by
  have hvmin_pos : (0 : ℝ) < (carryVMin : ℝ) := by unfold carryVMin; norm_num
  induction tree generalizing i j s f with
  | leaf =>
      unfold carryTreeSum
      rw [one_le_div hvmin_pos]
      exact_mod_cast (carryPotential_bounds (pairIdx i j) s f).1
  | @node L oH l r ihl ihr =>
      unfold carryTreeSum
      have hl := ihl (stepChart i false) (stepChart j (xor false f))
          (carryNextS i j s f false) (carryNextF i j s f oH false)
      have hr := ihr (stepChart i true) (stepChart j (xor true f))
          (carryNextS i j s f true) (carryNextF i j s f oH true)
      have hmark_nonneg : (0 : ℝ) ≤ if f then (1002064 / 10 ^ 6 : ℝ) else 1 := by
        cases f <;> norm_num
      have hcomb := mul_le_mul_of_nonneg_left
        (add_le_add
          (mul_le_mul_of_nonneg_left hl
            (Real.sqrt_nonneg (suffixProb i false * suffixProb j (xor false f))))
          (mul_le_mul_of_nonneg_left hr
            (Real.sqrt_nonneg (suffixProb i true * suffixProb j (xor true f)))))
        hmark_nonneg
      have hpull :
          (if f then (1002064 / 10 ^ 6 : ℝ) else 1) *
            (Real.sqrt (suffixProb i false * suffixProb j (xor false f)) *
              ((carryPotential (pairIdx (stepChart i false) (stepChart j (xor false f)))
                (carryNextS i j s f false) (carryNextF i j s f oH false) : ℝ) / (carryVMin : ℝ)) +
             Real.sqrt (suffixProb i true * suffixProb j (xor true f)) *
              ((carryPotential (pairIdx (stepChart i true) (stepChart j (xor true f)))
                (carryNextS i j s f true) (carryNextF i j s f oH true) : ℝ) / (carryVMin : ℝ))) =
          ((if f then (1002064 / 10 ^ 6 : ℝ) else 1) *
            (Real.sqrt (suffixProb i false * suffixProb j (xor false f)) *
              (carryPotential (pairIdx (stepChart i false) (stepChart j (xor false f)))
                (carryNextS i j s f false) (carryNextF i j s f oH false) : ℝ) +
             Real.sqrt (suffixProb i true * suffixProb j (xor true f)) *
              (carryPotential (pairIdx (stepChart i true) (stepChart j (xor true f)))
                (carryNextS i j s f true) (carryNextF i j s f oH true) : ℝ))) / (carryVMin : ℝ) := by
        ring
      have hrow := carry_bellman_real_row i j s f oH
      exact hcomb.trans (by rw [hpull]; exact div_le_div_of_nonneg_right hrow hvmin_pos.le)

/-- Uniform constant bound `carryTreeSum ≤ V_max / V_min < 103 / 100` under the fixed suffix
test-vector law `suffixProb := perronProb suffixVecR (3 / 25)`, independent of depth `L`, state,
and shared-carry lift tree `tree : CarryTree L` (one shared high lift bit per parent node). -/
theorem carry_paired_tree_uniform_const {L : ℕ} (i j : Fin 5) (s f : Bool) (tree : CarryTree L) :
    carryTreeSum i j s f tree ≤ (carryVMax : ℝ) / (carryVMin : ℝ) ∧
    (carryVMax : ℝ) / (carryVMin : ℝ) < 103 / 100 := by
  have h1 := carry_paired_tree_bound i j s f tree
  have hvmin_pos : (0 : ℝ) < (carryVMin : ℝ) := by unfold carryVMin; norm_num
  have h2 : (carryPotential (pairIdx i j) s f : ℝ) / (carryVMin : ℝ) ≤
      (carryVMax : ℝ) / (carryVMin : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast (carryPotential_bounds (pairIdx i j) s f).2)
      hvmin_pos.le
  refine ⟨h1.trans h2, ?_⟩
  unfold carryVMax carryVMin
  norm_num

end OuroborosTwoWindow
