/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import OuroborosTwoWindow

/-!
# OuroborosTwoWindow Axiom Verification Entrypoint

Prints the axiom footprint of the 100 theorems listed below from `OuroborosTwoWindow`
across all five library modules (`ChartCoding`, `CarryAutomaton`, `Certificates`,
`PerronAndScales`, `TwoWindowMain`). Every theorem must rely solely on standard Lean 4
axioms `{propext, Classical.choice, Quot.sound}` (`0 sorry`, `0 admit`, `0 native_decide`).
-/

-- ChartCoding.lean (32 theorems)
#print axioms OuroborosTwoWindow.oddDigit_odd
#print axioms OuroborosTwoWindow.oddDigit_pos
#print axioms OuroborosTwoWindow.branchMult_odd
#print axioms OuroborosTwoWindow.branchMult_pos
#print axioms OuroborosTwoWindow.oddDigit_eq_mod_ten
#print axioms OuroborosTwoWindow.two_mul_T10_even
#print axioms OuroborosTwoWindow.two_mul_T10_odd
#print axioms OuroborosTwoWindow.two_mul_T10_eq
#print axioms OuroborosTwoWindow.chartOf_T10_even
#print axioms OuroborosTwoWindow.chartOf_T10_odd
#print axioms OuroborosTwoWindow.chartOf_T10
#print axioms OuroborosTwoWindow.decMult_odd
#print axioms OuroborosTwoWindow.decMult_pos
#print axioms OuroborosTwoWindow.two_pow_mul_iterate_T10
#print axioms OuroborosTwoWindow.chartOf_add_five_mul
#print axioms OuroborosTwoWindow.iterate_T10_add_five_mul_two_pow
#print axioms OuroborosTwoWindow.decParityWord_add_five_mul_two_pow
#print axioms OuroborosTwoWindow.decMult_add_five_mul_two_pow
#print axioms OuroborosTwoWindow.sibling_T10_parity_flip
#print axioms OuroborosTwoWindow.mod_five_two_pow_eq_of_chart_and_word
#print axioms OuroborosTwoWindow.decimal_coding_bijective
#print axioms OuroborosTwoWindow.wordMult_pos
#print axioms OuroborosTwoWindow.wordMult_odd
#print axioms OuroborosTwoWindow.decimal_two_odd_product_nonunique
#print axioms OuroborosTwoWindow.perron_rowSum_pos
#print axioms OuroborosTwoWindow.perron_prob_pos
#print axioms OuroborosTwoWindow.perron_prob_sum_one
#print axioms OuroborosTwoWindow.perron_word_weight_lower
#print axioms OuroborosTwoWindow.mismatch_prob_ge_of_bias
#print axioms OuroborosTwoWindow.independent_mismatch_mgf_bound
#print axioms OuroborosTwoWindow.decimal_charts_strongly_connected
#print axioms OuroborosTwoWindow.diagonal_potential_const_of_bellman

-- CarryAutomaton.lean (17 theorems)
#print axioms OuroborosTwoWindow.odd_sq_mod_four
#print axioms OuroborosTwoWindow.parent_lift_in_pair
#print axioms OuroborosTwoWindow.swap_carry_state_invariant
#print axioms OuroborosTwoWindow.affine_step_carry_transition
#print axioms OuroborosTwoWindow.suffixVec_pos
#print axioms OuroborosTwoWindow.digitPow3_25_nat_ok
#print axioms OuroborosTwoWindow.digitPow3_25_bounds
#print axioms OuroborosTwoWindow.suffixProb_le_hi15
#print axioms OuroborosTwoWindow.suffix_row_ratio_lt
#print axioms OuroborosTwoWindow.pairIdx_symm
#print axioms OuroborosTwoWindow.carryPotential_bounds
#print axioms OuroborosTwoWindow.carryPotential_diag_id
#print axioms OuroborosTwoWindow.carry_all_rows_ok
#print axioms OuroborosTwoWindow.carry_row_count_115_strict_5_identity
#print axioms OuroborosTwoWindow.carry_bellman_real_row
#print axioms OuroborosTwoWindow.carry_paired_tree_bound
#print axioms OuroborosTwoWindow.carry_paired_tree_uniform_const

-- Certificates.lean (19 theorems)
#print axioms OuroborosTwoWindow.dec_log_atanh5_bounds
#print axioms OuroborosTwoWindow.dec_log_gt_of_nat
#print axioms OuroborosTwoWindow.dec_log_lt_of_nat
#print axioms OuroborosTwoWindow.dec_log_two_15d
#print axioms OuroborosTwoWindow.dec_logb2_gt_of_nat
#print axioms OuroborosTwoWindow.dec_logb2_lt_of_nat
#print axioms OuroborosTwoWindow.suffix_tilt_pressure_cert
#print axioms OuroborosTwoWindow.baseVec_pos
#print axioms OuroborosTwoWindow.base_ceil18_pow1129_ok
#print axioms OuroborosTwoWindow.base_ceil18_real_le
#print axioms OuroborosTwoWindow.one_window_pressure_00517263295017
#print axioms OuroborosTwoWindow.base_odds_pow1129_ok
#print axioms OuroborosTwoWindow.bellman_base_odds_bounds
#print axioms OuroborosTwoWindow.bellman_primal_rows_ok
#print axioms OuroborosTwoWindow.bellman_primal_100088819
#print axioms OuroborosTwoWindow.dual_coeffs_all_pos
#print axioms OuroborosTwoWindow.bellman_dual_infeasible_100088820
#print axioms OuroborosTwoWindow.paired_product_log_bounds
#print axioms OuroborosTwoWindow.paired_product_0052334_uniform_saving

-- PerronAndScales.lean (29 theorems)
#print axioms OuroborosTwoWindow.decOffset_div_decMult_eq_sum
#print axioms OuroborosTwoWindow.intercept_bound_of_mult_floor
#print axioms OuroborosTwoWindow.mult_floor_of_never_drops
#print axioms OuroborosTwoWindow.perron_symmetry_p0_p1_eq_one
#print axioms OuroborosTwoWindow.perronRadius_le_of_vec
#print axioms OuroborosTwoWindow.le_perronRadius_of_vec
#print axioms OuroborosTwoWindow.perronRadius_pos
#print axioms OuroborosTwoWindow.perronRadius_eq_of_eigenvector
#print axioms OuroborosTwoWindow.perronRadius_log_convex
#print axioms OuroborosTwoWindow.perronRadius_convex
#print axioms OuroborosTwoWindow.prime_logs_23d
#print axioms OuroborosTwoWindow.sigma10_three_point_bracket
#print axioms OuroborosTwoWindow.chart_only_slice_ceiling
#print axioms OuroborosTwoWindow.subspace_scale_benchmarks
#print axioms OuroborosTwoWindow.Tc_one_eq_T10
#print axioms OuroborosTwoWindow.decMultC_one_eq_decMult
#print axioms OuroborosTwoWindow.decOffsetC_one_eq_decOffset
#print axioms OuroborosTwoWindow.decParityWordC_one_eq
#print axioms OuroborosTwoWindow.two_mul_Tc_eq
#print axioms OuroborosTwoWindow.chartOf_Tc
#print axioms OuroborosTwoWindow.decMultC_odd
#print axioms OuroborosTwoWindow.decMultC_pos
#print axioms OuroborosTwoWindow.two_pow_mul_iterate_Tc
#print axioms OuroborosTwoWindow.iterate_Tc_add_five_mul_two_pow
#print axioms OuroborosTwoWindow.Tc_mod_five_two_pow_eq
#print axioms OuroborosTwoWindow.Tc_coding_bijective
#print axioms OuroborosTwoWindow.Tc_mult_floor_of_never_drops
#print axioms OuroborosTwoWindow.Tc_affine_step_carry_transition
#print axioms OuroborosTwoWindow.Tc_explicit_cycles

-- TwoWindowMain.lean (3 theorems)
#print axioms OuroborosTwoWindow.five_place_wrap_separation
#print axioms OuroborosTwoWindow.ouroboros_Tc_two_window_bound
#print axioms OuroborosTwoWindow.ouroboros_two_window_main
