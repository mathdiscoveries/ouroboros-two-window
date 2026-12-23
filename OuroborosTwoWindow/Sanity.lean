/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import OuroborosTwoWindow

import Mathlib.Tactic

/-!
# Definition Sanity & Hypothesis-Satisfiability Witnesses (`OuroborosTwoWindow.Sanity`)

Provides:
1. Canonical hypothesis-satisfiability witness theorems (`∃ b₁, …, ∃ bₙ, True`) for the 29 compared theorems in
   `Challenge.lean` that have binders other than the external hypothesis `SchlickeweiFivePlaceSubspace`, which is
   tracked under `external_hypotheses` in `fidelity.json` and is the only binder of `ouroboros_two_window_main`
   (for the infeasibility theorem `bellman_dual_infeasible_100088820`, the witness also omits
   `hfeas`, exhibiting an admissible `z ≥ 100088820 / 10 ^ 8` and positive candidate potential
   `V > 0` before the feasibility constraint whose impossibility is the theorem's conclusion).
2. Affirmative AND negative (`¬`, `≠`, or `→ False`) named theorems for every testable public
   `def`/`inductive` on the Trusted Definition Surface of `Challenge.lean` (53/53 testable
   definitions, including Lean's equation-compiler auxiliary `CarryTree.brecOn.go`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero `example`, standard axioms only.
-/

public section

namespace OuroborosTwoWindow.Sanity

open OuroborosTwoWindow

/-! ## 1. Hypothesis-Satisfiability Witnesses for Binder-Bearing Compared Theorems (29) -/

theorem two_pow_mul_iterate_T10_nonvacuous :
    ∃ (k n : ℕ), True :=
  ⟨0, 0, trivial⟩

theorem decOffset_div_decMult_eq_sum_nonvacuous :
    ∃ (k n : ℕ), True :=
  ⟨0, 0, trivial⟩

theorem sibling_T10_parity_flip_nonvacuous :
    ∃ (j n : ℕ), True :=
  ⟨0, 0, trivial⟩

theorem decimal_coding_bijective_nonvacuous :
    ∃ (k : ℕ), True :=
  ⟨0, trivial⟩

theorem intercept_bound_of_mult_floor_nonvacuous :
    ∃ (n j : ℕ) (ε : ℝ) (_ : 0 < ε)
      (_ : ∀ r ≤ j, (2 : ℝ) ^ ((1 - ε) * (r : ℝ)) ≤ (decMult r n : ℝ)), True :=
  ⟨1, 0, 1, zero_lt_one, fun r hr => by
    have hr0 : r = 0 := Nat.le_zero.mp hr
    subst hr0; simp [decMult], trivial⟩

theorem mult_floor_of_never_drops_nonvacuous :
    ∃ (n j : ℕ) (ε : ℝ) (_ : 1 ≤ n) (_ : 0 < ε)
      (_ : ((2 : ℝ) ^ ε - 1)⁻¹ ≤ (n : ℝ))
      (_ : ∀ r ≤ j, n ≤ T10^[r] n) (r : ℕ) (_ : r ≤ j), True :=
  ⟨1, 0, 1, le_rfl, zero_lt_one, by rw [Real.rpow_one]; norm_num, fun r hr => by
    have hr0 : r = 0 := Nat.le_zero.mp hr
    subst hr0; simp, 0, le_rfl, trivial⟩

theorem perron_prob_sum_one_nonvacuous :
    ∃ (v : Fin 5 → ℝ) (_ : ∀ c, 0 < v c) (t : ℝ) (c : Fin 5), True :=
  ⟨fun _ => 1, fun _ => zero_lt_one, 0, 0, trivial⟩

theorem perron_word_weight_lower_nonvacuous :
    ∃ (v : Fin 5 → ℝ) (t H vmin vmax : ℝ) (_ : ∀ c, 0 < v c) (_ : 0 < vmin)
      (_ : ∀ c, vmin ≤ v c ∧ v c ≤ vmax)
      (_ : ∀ c, (2 : ℝ) ^ (-t) * perronRowSum v t c / v c ≤ (2 : ℝ) ^ H)
      (c : Fin 5) (w : List Bool), True :=
  ⟨fun _ => 1, 0, 1, 1, 1, fun _ => zero_lt_one, zero_lt_one, fun _ => ⟨le_rfl, le_rfl⟩,
    fun _ => by simp only [perronRowSum, neg_zero, Real.rpow_zero, Real.rpow_one]; norm_num,
    0, [], trivial⟩

theorem decimal_charts_strongly_connected_nonvacuous :
    ∃ (c₁ c₂ : Fin 5), True :=
  ⟨0, 0, trivial⟩

theorem diagonal_potential_const_of_bellman_nonvacuous :
    ∃ (P : Fin 5 → Bool → ℝ) (V : Fin 5 → ℝ) (_ : ∀ c b, 0 < P c b)
      (_ : ∀ c, P c false + P c true = 1)
      (_ : ∀ c, P c false * V (evenChart c) + P c true * V (oddChart c) ≤ V c)
      (c₁ c₂ : Fin 5), True :=
  ⟨fun _ _ => 1 / 2, fun _ => 0, fun _ _ => by norm_num, fun _ => by norm_num,
    fun _ => by norm_num, 0, 0, trivial⟩

theorem perron_symmetry_p0_p1_eq_one_nonvacuous :
    ∃ (v : Fin 5 → ℝ) (t ρ : ℝ) (_ : ∀ c, 0 < v c) (_ : 0 < ρ)
      (_ : ∀ c, (1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * perronRowSum v t c = ρ * v c), True :=
  ⟨fun _ => 1, 0, 1, fun _ => zero_lt_one, zero_lt_one,
    fun _ => by simp only [perronRowSum, neg_zero, Real.rpow_zero]; norm_num, trivial⟩

theorem perronRadius_le_of_vec_nonvacuous :
    ∃ (t R : ℝ) (v : Fin 5 → ℝ) (_ : ∀ c, 0 < v c)
      (_ : ∀ c, (1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * perronRowSum v t c ≤ R * v c), True :=
  ⟨0, 1, fun _ => 1, fun _ => zero_lt_one,
    fun _ => by simp only [perronRowSum, neg_zero, Real.rpow_zero]; norm_num, trivial⟩

theorem le_perronRadius_of_vec_nonvacuous :
    ∃ (t L : ℝ) (v : Fin 5 → ℝ) (_ : ∀ c, 0 < v c)
      (_ : ∀ c, L * v c ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * perronRowSum v t c), True :=
  ⟨0, 1, fun _ => 1, fun _ => zero_lt_one,
    fun _ => by simp only [perronRowSum, neg_zero, Real.rpow_zero]; norm_num, trivial⟩

theorem perronRadius_convex_nonvacuous :
    ∃ (t₁ t₂ w : ℝ) (_ : 0 ≤ w) (_ : w ≤ 1), True :=
  ⟨0, 0, 0, le_rfl, zero_le_one, trivial⟩

theorem bellman_base_odds_bounds_nonvacuous :
    ∃ (c : Fin 5), True :=
  ⟨0, trivial⟩

theorem bellman_primal_100088819_nonvacuous :
    ∃ (i j : Fin 5) (m : Bool), True :=
  ⟨0, 0, false, trivial⟩

theorem bellman_dual_infeasible_100088820_nonvacuous :
    ∃ (z : ℝ) (_ : (100088820 / 10 ^ 8 : ℝ) ≤ z) (V : Fin 5 → Fin 5 → ℝ)
      (_ : ∀ i j, 0 < V i j), True :=
  ⟨100088820 / 10 ^ 8, le_rfl, fun _ _ => 1, fun _ _ => zero_lt_one, trivial⟩

theorem swap_carry_state_invariant_nonvacuous :
    ∃ (D M E x y : ℤ) (_ : D * y = M * x + E), True :=
  ⟨0, 0, 0, 0, 0, by decide, trivial⟩

theorem affine_step_carry_transition_nonvacuous :
    ∃ (D M E x y x' y' A B a b : ℤ)
      (_ : D % 2 = 1) (_ : M % 2 = 1) (_ : A % 2 = 1) (_ : B % 2 = 1)
      (_ : D * y = M * x + E) (_ : 2 * x' = A * x + a) (_ : 2 * y' = B * y + b)
      (_ : b % 2 = (a + E) % 2), True :=
  ⟨1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, trivial⟩

theorem suffix_tilt_pressure_cert_nonvacuous :
    ∃ (c : Fin 5), True :=
  ⟨0, trivial⟩

theorem carry_bellman_real_row_nonvacuous :
    ∃ (i j : Fin 5) (sIsThree flip oHigh : Bool), True :=
  ⟨0, 0, false, false, false, trivial⟩

theorem carry_paired_tree_uniform_const_nonvacuous :
    ∃ (L : ℕ) (i j : Fin 5) (s f : Bool) (_ : CarryTree L), True :=
  ⟨0, 0, 0, false, false, CarryTree.leaf, trivial⟩

theorem independent_mismatch_mgf_bound_nonvacuous :
    ∃ (P : Fin 5 → Bool → ℝ) (b w : ℝ) (_ : ∀ c a, 0 ≤ P c a)
      (_ : ∀ c, P c false + P c true = 1) (_ : 0 ≤ b)
      (_ : ∀ c, |2 * P c true - 1| ≤ b) (_ : 0 ≤ w) (_ : w ≤ 1)
      (L : ℕ) (c₁ c₂ : Fin 5), True :=
  ⟨fun _ _ => 1 / 2, 0, 0, fun _ _ => by norm_num, fun _ => by norm_num, le_rfl,
    fun _ => by norm_num, le_rfl, zero_le_one, 0, 0, 0, trivial⟩

theorem paired_product_0052334_uniform_saving_nonvacuous :
    ∃ (δ d_r : ℝ) (_ : -(1 / 10 ^ 9 : ℝ) ≤ δ) (_ : -(1 / 10 ^ 9 : ℝ) ≤ d_r), True :=
  ⟨0, 0, by norm_num, by norm_num, trivial⟩

theorem five_place_wrap_separation_nonvacuous :
    ∃ (τ ε η σ C : ℝ) (_ : 0 < τ) (_ : τ < 1) (_ : 0 < ε) (_ : 0 < η) (_ : 0 < σ)
      (_ : τ + η + ε + σ < 1) (_ : 1 ≤ C), True :=
  ⟨1 / 2, 1 / 10, 1 / 10, 1 / 10, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, le_rfl, trivial⟩

theorem two_pow_mul_iterate_Tc_nonvacuous :
    ∃ (c : ℕ) (_ : c % 10 = 1) (k n : ℕ), True :=
  ⟨1, rfl, 0, 0, trivial⟩

theorem Tc_coding_bijective_nonvacuous :
    ∃ (c : ℕ) (_ : c % 10 = 1) (k : ℕ), True :=
  ⟨1, rfl, 0, trivial⟩

theorem Tc_affine_step_carry_transition_nonvacuous :
    ∃ (c D M E x y x' y' A B a b : ℤ)
      (_ : c % 2 = 1) (_ : D % 2 = 1) (_ : M % 2 = 1) (_ : A % 2 = 1) (_ : B % 2 = 1)
      (_ : D * y = M * x + c * E) (_ : 2 * x' = A * x + c * a) (_ : 2 * y' = B * y + c * b),
      True :=
  ⟨1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, trivial⟩

theorem ouroboros_Tc_two_window_bound_nonvacuous :
    ∃ (c : ℕ) (_ : c % 10 = 1), True :=
  ⟨1, rfl, trivial⟩

/-! ## 2. Affirmative & Negative Sanity Tests for All 53 Testable Public Definitions -/

theorem sanity_oddDigit_aff : oddDigit 0 = 5 := rfl
theorem sanity_oddDigit_neg : oddDigit 0 ≠ 1 := by decide

theorem sanity_evenChart_aff : evenChart 1 = 3 := rfl
theorem sanity_evenChart_neg : evenChart 1 ≠ 1 := by decide

theorem sanity_oddChart_aff : oddChart 0 = 3 := rfl
theorem sanity_oddChart_neg : oddChart 0 ≠ 0 := by decide

theorem sanity_stepChart_aff : stepChart 0 false = 0 := rfl
theorem sanity_stepChart_neg : stepChart 0 true ≠ 0 := by decide

theorem sanity_branchMult_aff : branchMult 0 true = 5 := rfl
theorem sanity_branchMult_neg : branchMult 0 false ≠ 5 := by decide

theorem sanity_chartOf_aff : chartOf 7 = 2 := rfl
theorem sanity_chartOf_neg : chartOf 7 ≠ 0 := by decide

theorem sanity_T10_aff : T10 5 = 13 := rfl
theorem sanity_T10_neg : T10 5 ≠ 5 := by decide

theorem sanity_decStepParity_aff : decStepParity 5 = true := rfl
theorem sanity_decStepParity_neg : decStepParity 4 ≠ true := by decide

theorem sanity_decParityWord_aff : decParityWord 2 5 0 = true := rfl
theorem sanity_decParityWord_neg : decParityWord 2 4 0 ≠ true := by decide

theorem sanity_decMult_aff : decMult 1 5 = 5 := rfl
theorem sanity_decMult_neg : decMult 1 4 ≠ 5 := by decide

theorem sanity_decOffset_aff : decOffset 1 5 = 1 := rfl
theorem sanity_decOffset_neg : decOffset 1 4 ≠ 1 := by decide

theorem sanity_wordChart_aff : wordChart 0 [true] = 3 := rfl
theorem sanity_wordChart_neg : wordChart 0 [true] ≠ 0 := by decide

theorem sanity_wordMult_aff : wordMult 0 [true] = 5 := rfl
theorem sanity_wordMult_neg : wordMult 0 [false] ≠ 5 := by decide

theorem sanity_perronRowSum_aff : perronRowSum (fun _ => 1) 0 0 = 2 := by
  simp only [perronRowSum, Real.rpow_zero]; norm_num
theorem sanity_perronRowSum_neg : perronRowSum (fun _ => 1) 0 0 ≠ 1 := by
  simp only [perronRowSum, Real.rpow_zero]; norm_num

theorem sanity_perronProb_aff : perronProb (fun _ => 1) 0 0 false = 1 / 2 := by
  simp only [perronProb, perronRowSum, Bool.false_eq_true, ↓reduceIte, Real.rpow_zero]; norm_num
theorem sanity_perronProb_neg : perronProb (fun _ => 1) 0 0 false ≠ 1 := by
  simp only [perronProb, perronRowSum, Bool.false_eq_true, ↓reduceIte, Real.rpow_zero]; norm_num

theorem sanity_lawWordProb_aff : lawWordProb (fun _ _ => 1 / 2) 0 [false] = 1 / 2 := by
  simp [lawWordProb]
theorem sanity_lawWordProb_neg : lawWordProb (fun _ _ => 1 / 2) 0 [false] ≠ 1 := by
  simp [lawWordProb]

theorem sanity_pairedMismatchMGF_aff : pairedMismatchMGF (fun _ _ => 1 / 2) 0 1 0 0 = 1 / 2 := by
  simp [pairedMismatchMGF]; norm_num
theorem sanity_pairedMismatchMGF_neg : pairedMismatchMGF (fun _ _ => 1 / 2) 0 1 0 0 ≠ 1 := by
  simp [pairedMismatchMGF]; norm_num

theorem sanity_suffixVec_aff : suffixVec 0 = 100000000000000 := rfl
theorem sanity_suffixVec_neg : suffixVec 0 ≠ 0 := by decide

theorem sanity_suffixVecR_aff : suffixVecR 0 = 100000000000000 := by
  change ((suffixVec 0 : ℕ) : ℝ) = 100000000000000
  rw [sanity_suffixVec_aff]; norm_num
theorem sanity_suffixVecR_neg : suffixVecR 0 ≠ 0 := by
  rw [sanity_suffixVecR_aff]; norm_num

theorem sanity_suffixProb_aff : 0 < suffixProb 0 false :=
  perron_prob_pos suffixVec_pos (3 / 25 : ℝ) 0 false
theorem sanity_suffixProb_neg : suffixProb 0 false ≠ 0 :=
  (perron_prob_pos suffixVec_pos (3 / 25 : ℝ) 0 false).ne'

theorem sanity_pairIdx_aff : pairIdx 0 0 = 0 := rfl
theorem sanity_pairIdx_neg : pairIdx 0 1 ≠ 0 := by decide

theorem sanity_carryPotential_aff : carryPotential 0 false false = 1000000000000 := rfl
theorem sanity_carryPotential_neg : carryPotential 0 false false ≠ 0 := by decide

theorem sanity_carryVMin_aff : carryVMin = 982341012346 := rfl
theorem sanity_carryVMin_neg : carryVMin ≠ 0 := by decide

theorem sanity_carryVMax_aff : carryVMax = 1006667557482 := rfl
theorem sanity_carryVMax_neg : carryVMax ≠ 0 := by decide

theorem sanity_carryNextS_aff : carryNextS 0 0 false false false = false := rfl
theorem sanity_carryNextS_neg : carryNextS 0 0 false false false ≠ true := by decide

theorem sanity_carryNextF_aff : carryNextF 0 0 false false false false = false := rfl
theorem sanity_carryNextF_neg : carryNextF 0 0 false false false false ≠ true := by decide

theorem sanity_CarryTree_aff : Nonempty (CarryTree 0) :=
  ⟨CarryTree.leaf⟩
theorem sanity_CarryTree_neg :
    CarryTree.node false CarryTree.leaf CarryTree.leaf ≠
      CarryTree.node true CarryTree.leaf CarryTree.leaf := by
  intro h
  cases h

theorem sanity_CarryTree_brecOn_go_aff :
    (OuroborosTwoWindow.CarryTree.brecOn.go (motive := fun _ _ => ℕ)
      CarryTree.leaf (fun _ _ _ => (1 : ℕ))).1 = 1 :=
  rfl
theorem sanity_CarryTree_brecOn_go_neg :
    (OuroborosTwoWindow.CarryTree.brecOn.go (motive := fun _ _ => ℕ)
      CarryTree.leaf (fun _ _ _ => (1 : ℕ))).1 ≠ 0 := by
  rw [sanity_CarryTree_brecOn_go_aff]
  exact Nat.one_ne_zero

theorem sanity_carryTreeSum_aff : carryTreeSum 0 0 false false CarryTree.leaf = 1 := rfl
theorem sanity_carryTreeSum_neg : carryTreeSum 0 0 false false CarryTree.leaf ≠ 0 := by
  rw [sanity_carryTreeSum_aff]; norm_num

theorem sanity_baseVec_aff : baseVec 0 = 1000000000000000000 := rfl
theorem sanity_baseVec_neg : baseVec 0 ≠ 0 := by decide

theorem sanity_baseVecR_aff : baseVecR 0 = 1000000000000000000 := by
  change ((baseVec 0 : ℕ) : ℝ) = 1000000000000000000
  rw [sanity_baseVec_aff]; norm_num
theorem sanity_baseVecR_neg : baseVecR 0 ≠ 0 := by
  rw [sanity_baseVecR_aff]; norm_num

theorem sanity_baseProb_aff : 0 < baseProb 0 false :=
  perron_prob_pos baseVec_pos (122 / 1129 : ℝ) 0 false
theorem sanity_baseProb_neg : baseProb 0 false ≠ 0 :=
  (perron_prob_pos baseVec_pos (122 / 1129 : ℝ) 0 false).ne'

theorem sanity_refinedRowRatioNum_aff :
    refinedRowRatioNum = 471195504462776601760919106403375529 := rfl
theorem sanity_refinedRowRatioNum_neg : refinedRowRatioNum ≠ 0 := by decide

theorem sanity_refinedRowRatioDen_aff :
    refinedRowRatioDen = 472887959161064230500000000000000000 := rfl
theorem sanity_refinedRowRatioDen_neg : refinedRowRatioDen ≠ 0 := by decide

theorem sanity_baseOddLower12_aff : baseOddLower12 0 = 534416317135 := rfl
theorem sanity_baseOddLower12_neg : baseOddLower12 0 ≠ 0 := by decide

theorem sanity_baseBranchLo12_aff : baseBranchLo12 0 true = 534416317135 := rfl
theorem sanity_baseBranchLo12_neg : baseBranchLo12 0 true ≠ 0 := by decide

theorem sanity_baseBranchHi12_aff : baseBranchHi12 0 true = 534416317136 := rfl
theorem sanity_baseBranchHi12_neg : baseBranchHi12 0 true ≠ 0 := by decide

theorem sanity_bellmanPrimalPot_aff : bellmanPrimalPot 0 = 1000000000000 := rfl
theorem sanity_bellmanPrimalPot_neg : bellmanPrimalPot 0 ≠ 0 := by decide

theorem sanity_perronRadius_aff : perronRadius 0 = 1 := by
  apply le_antisymm
  · exact perronRadius_le_of_vec (v := fun _ => 1) (fun _ => zero_lt_one)
      (fun _ => by simp only [perronRowSum, neg_zero, Real.rpow_zero]; norm_num)
  · exact le_perronRadius_of_vec (v := fun _ => 1) (fun _ => zero_lt_one)
      (fun _ => by simp only [perronRowSum, neg_zero, Real.rpow_zero]; norm_num)
theorem sanity_perronRadius_neg : perronRadius 0 ≠ 0 :=
  (perronRadius_pos 0).ne'

theorem sanity_sigma10_aff : 0 < sigma10 := by
  linarith [sigma10_three_point_bracket.1]
theorem sanity_sigma10_neg : sigma10 ≠ 0 :=
  ne_of_gt sanity_sigma10_aff

theorem sanity_binEntropy_aff : binEntropy (1 / 2) = 1 := by
  unfold binEntropy
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h2 : -Real.logb 2 (1 / 2 : ℝ) = 1 := by
    unfold Real.logb
    rw [← neg_div, ← Real.log_inv, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
    exact div_self (Real.log_pos (by norm_num)).ne'
  rw [h1, h2]
  ring
theorem sanity_binEntropy_neg : binEntropy (1 / 2) ≠ 0 := by
  rw [sanity_binEntropy_aff]; norm_num

theorem sanity_Tc_aff : Tc 21 21 = 21 := rfl
theorem sanity_Tc_neg : Tc 21 1 ≠ 1 := by decide

theorem sanity_decParityWordC_aff : decParityWordC 21 1 1 0 = true := rfl
theorem sanity_decParityWordC_neg : decParityWordC 21 1 2 0 ≠ true := by decide

theorem sanity_decMultC_aff : decMultC 21 1 5 = 5 := rfl
theorem sanity_decMultC_neg : decMultC 21 1 4 ≠ 5 := by decide

theorem sanity_decOffsetC_aff : decOffsetC 21 1 5 = 1 := rfl
theorem sanity_decOffsetC_neg : decOffsetC 21 1 4 ≠ 1 := by decide

theorem sanity_padicAbs_aff : padicAbs 2 0 = 0 := by
  simp [padicAbs]
theorem sanity_padicAbs_neg : padicAbs 2 1 ≠ 0 := by
  unfold padicAbs
  simp only [show (1 : ℤ) ≠ 0 by decide, ↓reduceIte]
  exact (inv_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) _)).ne'

theorem sanity_fivePlaceProduct_aff : fivePlaceProduct 1 1 = 0 := by
  simp [fivePlaceProduct]
theorem sanity_fivePlaceProduct_neg : fivePlaceProduct 2 1 ≠ 0 := by
  have hpos : ∀ p : ℕ, 0 < p → 0 < padicAbs p 2 := by
    intro p hp
    unfold padicAbs
    simp only [show (2 : ℤ) ≠ 0 by decide, ↓reduceIte]
    have hpr : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    exact inv_pos.mpr (pow_pos hpr _)
  have h2 := hpos 2 (by decide)
  have h3 := hpos 3 (by decide)
  have h5 := hpos 5 (by decide)
  have h7 := hpos 7 (by decide)
  unfold fivePlaceProduct
  have hval : 0 < |((2 : ℤ) : ℝ) - ((1 : ℤ) : ℝ)| * |((1 : ℤ) : ℝ)| *
      padicAbs 2 ((2 : ℤ) * 1) * padicAbs 3 ((2 : ℤ) * 1) *
      padicAbs 5 ((2 : ℤ) * 1) * padicAbs 7 ((2 : ℤ) * 1) := by
    rw [show |((2 : ℤ) : ℝ) - ((1 : ℤ) : ℝ)| * |((1 : ℤ) : ℝ)| = 1 by norm_num,
      one_mul, show (2 : ℤ) * 1 = 2 by decide]
    exact mul_pos (mul_pos (mul_pos h2 h3) h5) h7
  exact hval.ne'

theorem sanity_IsSmooth357_aff : IsSmooth357 1 :=
  ⟨by decide, fun _ hp hd => absurd (Nat.le_of_dvd (by decide) hd) (not_le_of_gt hp.one_lt)⟩
theorem sanity_IsSmooth357_neg : ¬ IsSmooth357 2 := by
  intro h
  rcases h.2 2 Nat.prime_two dvd_rfl with h3 | h5 | h7 <;> omega

theorem sanity_shellSurvivorsC_aff : 1 ∈ shellSurvivorsC 1 0 := by
  unfold shellSurvivorsC
  refine (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mpr
    ⟨Finset.mem_Ico.mpr ⟨by decide, by decide⟩, ?_⟩
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  simp [decMultC]
theorem sanity_shellSurvivorsC_neg : ¬ (0 ∈ shellSurvivorsC 1 0) := by
  unfold shellSurvivorsC
  intro h
  exact absurd (Finset.mem_Ico.mp ((@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp h).1).1 (by decide)

theorem sanity_shellSurvivors_aff : 1 ∈ shellSurvivors 0 :=
  sanity_shellSurvivorsC_aff
theorem sanity_shellSurvivors_neg : ¬ (0 ∈ shellSurvivors 0) :=
  sanity_shellSurvivorsC_neg

theorem sanity_NeverDropsC_aff : NeverDropsC 1 1 := by
  intro j
  have hfix : ∀ k : ℕ, (Tc 1)^[k] 1 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
  rw [hfix j]
theorem sanity_NeverDropsC_neg : ¬ NeverDropsC 1 2 := by
  intro h
  have h1 := h 1
  have hv : (Tc 1)^[1] 2 = 1 := rfl
  omega

theorem sanity_N_Tc_aff : N_Tc 1 1 = 1 := by
  unfold N_Tc
  let : DecidablePred (NeverDropsC 1) := Classical.decPred (NeverDropsC 1)
  simp only [Finset.Icc_self]
  rw [Finset.filter_singleton, ite_eq_left sanity_NeverDropsC_aff, Finset.card_singleton]
theorem sanity_N_Tc_neg : N_Tc 1 1 ≠ 0 := by
  rw [sanity_N_Tc_aff]; decide

theorem sanity_N_T_aff : N_T 1 = 1 :=
  sanity_N_Tc_aff
theorem sanity_N_T_neg : N_T 1 ≠ 0 :=
  sanity_N_Tc_neg

end OuroborosTwoWindow.Sanity
