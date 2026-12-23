/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import OuroborosTwoWindow.CarryAutomaton
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Pure-Kernel Pressure, Bellman Bracket, & `0.0052334` Paired-Product Certificates for Paper 2

Verifies the core pressure, Bellman bracket, and `0.0052334` paired-product certificate theorems of
Paper 2 (*Two-Window Passage and Correlated 2-Adic Carry Coupling for Decimal Ouroboros*) inside the
Lean 4 kernel with ZERO `sorry` and ZERO `native_decide` (the optimized three-point pressure bracket,
scale benchmarks, `T_c` transfer, and asymptotic counting bounds live in `PerronAndScales.lean` and
`TwoWindowMain.lean`):

1. **Self-contained 5-term `atanh` calculus log enclosures (`dec_log_atanh5_bounds`, `dec_log_two_15d`):**
   - Proves `693147180559922 / 10^{15} < Real.log 2 < 693147180559953 / 10^{15}` via
     `2 = (10/9)^3 · (9/8)^3 · (128/125)`.
   - Proves `suffix_tilt_pressure_cert`: at suffix tilt `u = 3/25`, every chart satisfies
     `2^{-u} · perronRowSum suffixVecR (3/25) c / suffixVecR c < 2^{0.994888886}` (equivalently
     `(M_u v)_c / v_c < 2^{-0.005111114}` for the normalized transfer matrix `M_u`).
2. **One-window refined pressure certificate (`one_window_pressure_00517263295017`):**
   - Pure-`Nat` `1129`-th power checks verifying all 5 ceilings at `t = 122/1129`; scaled `Nat` comparisons giving all 5 Perron
     row ratios `≤ R_* = 471195504462776601760919106403375529 / 472887959161064230500000000000000000`;
     and an `atanh` logarithm bound giving `-Real.logb 2 R_* > 0.00517263295017`.
   - Also certifies the numerical lower-bound expressions `1 - Real.logb 2 (1 + (19/100)^r)`
     exceeding `0.9981` at `r = 4` and `0.99993` at `r = 6` (scalar inequalities directly,
     without defining a multi-copy atom dimension bridge in Lean).
3. **Exact two-sided 15-state Bellman bounds for `baseProb := perronProb baseVecR (122/1129)` (feasible at `1.00088819`, infeasible for `z ≥ 1.00088820`, so `1.00088819 ≤ z_*(baseProb) ≤ 1.00088820` and every feasible `z < 1.00088820`):**
   - `bellman_base_odds_bounds`: exact `1129`-th power odds enclosure on all 5 charts, plus
     `|2 · baseProb c true - 1| < 19 / 100`.
   - `bellman_primal_100088819`: explicit 15-state positive symmetric potential certified on all
     rows (`≤` in the compared statement; stricter off-diagonal slack in `bellman_primal_rows_ok`).
   - `bellman_dual_infeasible_100088820`: unconditional proof via symmetrization,
     `diagonal_potential_const_of_bellman`, and the 11-row positive dual obstruction that NO
     positive potential `V : Fin 5 → Fin 5 → ℝ` is feasible at any `z ≥ 1.00088820`.
4. **Uniform `0.0052334` paired-product saving inequalities, scalar (`paired_product_0052334_uniform_saving`):**
   - Certifies all three real-logarithm bounds (`log_2(1.002064) > 0.00297465`,
     `0.03948828 < -log_2(0.973) < 0.03948830`, `-log_2(1 - μ(1 - 0.973)) > 0.01889650`),
     the positive `d_r`-slope, piecewise affinity/concavity in `δ`, all three vertices
     `δ ∈ {-10^{-9}, 0, 0.0005627}`, and `θ + g > 0.0052334 + 10^{-8}`
     for all real `(δ, d_r)` with `δ ≥ -10^{-9}` and `d_r ≥ -10^{-9}`.
-/

@[expose] public section

namespace OuroborosTwoWindow

/-! ## 1. Self-Contained 5-Term `atanh` Real-Logarithm Enclosures -/

def decAtanh5LoNum (u w : ℕ) : ℕ :=
  2 * (315 * u * w ^ 8 + 105 * u ^ 3 * w ^ 6 + 63 * u ^ 5 * w ^ 4 +
    45 * u ^ 7 * w ^ 2 + 35 * u ^ 9)

def decAtanh5Den (w : ℕ) : ℕ :=
  315 * w ^ 9

def decAtanh5HiNum (u w : ℕ) : ℕ :=
  11 * (w * w - u * u) * decAtanh5LoNum u w + 630 * u ^ 11

def decAtanh5HiDen (u w : ℕ) : ℕ :=
  3465 * w ^ 9 * (w * w - u * u)

private noncomputable def atanhPart5 (z : ℝ) : ℝ :=
  2 * (z + z ^ 3 / 3 + z ^ 5 / 5 + z ^ 7 / 7 + z ^ 9 / 9)

private lemma hasDerivAt_atanhPart5 (t : ℝ) :
    HasDerivAt atanhPart5 (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8)) t := by
  unfold atanhPart5
  have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) t := by
    have h := (hasDerivAt_pow 3 t).div_const 3
    have hs : ((3 : ℕ) : ℝ) * t ^ 2 / 3 = t ^ 2 := by push_cast; ring
    rwa [hs] at h
  have h5 : HasDerivAt (fun x : ℝ => x ^ 5 / 5) (t ^ 4) t := by
    have h := (hasDerivAt_pow 5 t).div_const 5
    have hs : ((5 : ℕ) : ℝ) * t ^ 4 / 5 = t ^ 4 := by push_cast; ring
    rwa [hs] at h
  have h7 : HasDerivAt (fun x : ℝ => x ^ 7 / 7) (t ^ 6) t := by
    have h := (hasDerivAt_pow 7 t).div_const 7
    have hs : ((7 : ℕ) : ℝ) * t ^ 6 / 7 = t ^ 6 := by push_cast; ring
    rwa [hs] at h
  have h9 : HasDerivAt (fun x : ℝ => x ^ 9 / 9) (t ^ 8) t := by
    have h := (hasDerivAt_pow 9 t).div_const 9
    have hs : ((9 : ℕ) : ℝ) * t ^ 8 / 9 = t ^ 8 := by push_cast; ring
    rwa [hs] at h
  exact ((((h1.add h3).add h5).add h7).add h9).const_mul 2

private lemma hasDerivAt_log_atanh5_diff {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt (fun x : ℝ => Real.log (1 + x) - Real.log (1 - x) - atanhPart5 x)
      (2 * t ^ 10 / (1 - t ^ 2)) t := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
  have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have hl1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := h1.log (by linarith)
  have hl2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - t)) t := h2.log (by linarith)
  have hsub := (hl1.sub hl2).sub (hasDerivAt_atanhPart5 t)
  have hne1 : 1 + t ≠ 0 := by linarith
  have hne2 : 1 - t ≠ 0 := by linarith
  have hne3 : 1 - t ^ 2 ≠ 0 := by
    have hmul : (1 - t) * (1 + t) = 1 - t ^ 2 := by ring
    rw [← hmul]; exact mul_ne_zero hne2 hne1
  have halg : 1 / (1 + t) - -1 / (1 - t) - 2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8) =
      2 * t ^ 10 / (1 - t ^ 2) := by
    field_simp [hne1, hne2, hne3]; ring
  rwa [halg] at hsub

/-- Pure-calculus 5-term `atanh` enclosure for `Real.log (a / b)` (`0 < b ≤ a`). -/
theorem dec_log_atanh5_bounds {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) :
    (decAtanh5LoNum (a - b) (a + b) : ℝ) / (decAtanh5Den (a + b) : ℝ) ≤
      Real.log ((a : ℝ) / (b : ℝ)) ∧
    Real.log ((a : ℝ) / (b : ℝ)) ≤
      (decAtanh5HiNum (a - b) (a + b) : ℝ) / (decAtanh5HiDen (a - b) (a + b) : ℝ) := by
  have hbr : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have har : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
  set u := a - b
  set w := a + b
  have hu_cast : (u : ℝ) = (a : ℝ) - (b : ℝ) := Nat.cast_sub hba
  have hw_cast : (w : ℝ) = (a : ℝ) + (b : ℝ) := Nat.cast_add a b
  have hw_pos : (0 : ℝ) < (w : ℝ) := by rw [hw_cast]; linarith
  set z : ℝ := (u : ℝ) / (w : ℝ)
  have hz0 : 0 ≤ z := div_nonneg (Nat.cast_nonneg u) hw_pos.le
  have hz1 : z < 1 := by
    dsimp [z]; rw [div_lt_one hw_pos, hu_cast, hw_cast]; linarith
  have hlogv : Real.log ((a : ℝ) / (b : ℝ)) = Real.log (1 + z) - Real.log (1 - z) := by
    have h1 : 1 + z = 2 * (a : ℝ) / (w : ℝ) := by
      dsimp [z]; rw [hu_cast, hw_cast]; field_simp [hw_pos.ne']; ring
    have h2 : 1 - z = 2 * (b : ℝ) / (w : ℝ) := by
      dsimp [z]; rw [hu_cast, hw_cast]; field_simp [hw_pos.ne']; ring
    have hv_eq : (a : ℝ) / (b : ℝ) = (1 + z) / (1 - z) := by
      rw [h1, h2]; field_simp [hw_pos.ne', hbr.ne']
    conv_lhs => rw [hv_eq]
    exact Real.log_div (by linarith) (by linarith)
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - atanhPart5 t
  have hf0 : f 0 = 0 := by simp [f, atanhPart5]
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) z, HasDerivAt f (2 * t ^ 10 / (1 - t ^ 2)) t := by
    intro t ⟨ht0, htz⟩
    exact hasDerivAt_log_atanh5_diff (by linarith) (lt_of_le_of_lt htz hz1)
  have hf_mono : MonotoneOn f (Set.Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem : t ∈ Set.Icc (0 : ℝ) z := interior_subset ht
      rw [(hf_deriv t hmem).deriv]
      have ht1 : t < 1 := lt_of_le_of_lt hmem.2 hz1
      have hden : 0 < 1 - t ^ 2 := by
        have hmul : 0 < (1 - t) * (1 + t) := mul_pos (by linarith) (by linarith [hmem.1])
        linarith [show (1 - t) * (1 + t) = 1 - t ^ 2 by ring]
      exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hmem.1 _)) hden.le
  have h1z2 : 0 < 1 - z ^ 2 := by
    have hmul : 0 < (1 - z) * (1 + z) := mul_pos (by linarith) (by linarith)
    linarith [show (1 - z) * (1 + z) = 1 - z ^ 2 by ring]
  let g : ℝ → ℝ := fun t => 2 * t ^ 11 / (11 * (1 - z ^ 2)) - f t
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) z,
      HasDerivAt g (2 * t ^ 10 / (1 - z ^ 2) - 2 * t ^ 10 / (1 - t ^ 2)) t := by
    intro t ht
    have hfirst : HasDerivAt (fun x : ℝ => 2 * x ^ 11 / (11 * (1 - z ^ 2)))
        (2 * t ^ 10 / (1 - z ^ 2)) t := by
      have h1 := ((hasDerivAt_pow 11 t).const_mul 2).div_const (11 * (1 - z ^ 2))
      have halg : 2 * (((11 : ℕ) : ℝ) * t ^ 10) / (11 * (1 - z ^ 2)) =
          2 * t ^ 10 / (1 - z ^ 2) := by push_cast; field_simp [h1z2.ne']
      rwa [halg] at h1
    exact hfirst.sub (hf_deriv t ht)
  have hg_mono : MonotoneOn g (Set.Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
    · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem : t ∈ Set.Icc (0 : ℝ) z := interior_subset ht
      rw [(hg_deriv t hmem).deriv]
      have hden_le : 1 - z ^ 2 ≤ 1 - t ^ 2 := by
        have hmul : 0 ≤ (z - t) * (z + t) := mul_nonneg (by linarith [hmem.2]) (by linarith [hmem.1])
        linarith [show (1 - t ^ 2) - (1 - z ^ 2) = (z - t) * (z + t) by ring]
      have hdiv : 2 * t ^ 10 / (1 - t ^ 2) ≤ 2 * t ^ 10 / (1 - z ^ 2) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (pow_nonneg hmem.1 _)) h1z2 hden_le
      linarith
  have huw_lt : u * u < w * w := Nat.mul_lt_mul'' (by omega) (by omega)
  have hwu_cast : ((w * w - u * u : ℕ) : ℝ) = (w : ℝ) ^ 2 - (u : ℝ) ^ 2 := by
    rw [Nat.cast_sub huw_lt.le]; push_cast; ring
  have hwu_pos : (0 : ℝ) < (w : ℝ) ^ 2 - (u : ℝ) ^ 2 := by
    rw [← hwu_cast]; exact_mod_cast (Nat.sub_pos_of_lt huw_lt)
  have hpart : atanhPart5 z = (decAtanh5LoNum u w : ℝ) / (decAtanh5Den w : ℝ) := by
    unfold atanhPart5 decAtanh5LoNum decAtanh5Den
    dsimp [z]; push_cast; field_simp [hw_pos.ne']; ring
  have hup : atanhPart5 z + 2 * z ^ 11 / (11 * (1 - z ^ 2)) =
      (decAtanh5HiNum u w : ℝ) / (decAtanh5HiDen u w : ℝ) := by
    rw [hpart]
    unfold decAtanh5HiNum decAtanh5HiDen decAtanh5Den
    dsimp [z]; push_cast; rw [hwu_cast]
    have h1z : 1 - ((u : ℝ) / (w : ℝ)) ^ 2 = ((w : ℝ) ^ 2 - (u : ℝ) ^ 2) / (w : ℝ) ^ 2 := by
      field_simp [hw_pos.ne']
    rw [h1z]; field_simp [hw_pos.ne', hwu_pos.ne']; ring
  have hlo : atanhPart5 z ≤ Real.log ((a : ℝ) / (b : ℝ)) := by
    have := hf_mono (Set.left_mem_Icc.mpr hz0) (Set.right_mem_Icc.mpr hz0) hz0
    rw [hf0] at this; dsimp [f] at this; linarith [hlogv]
  have hhi : Real.log ((a : ℝ) / (b : ℝ)) ≤ atanhPart5 z + 2 * z ^ 11 / (11 * (1 - z ^ 2)) := by
    have := hg_mono (Set.left_mem_Icc.mpr hz0) (Set.right_mem_Icc.mpr hz0) hz0
    rw [hg0] at this; dsimp [g, f] at this; linarith [hlogv]
  rw [hpart] at hlo
  rw [hup] at hhi
  exact ⟨hlo, hhi⟩

theorem dec_log_gt_of_nat {a b num den : ℕ} (hb : 0 < b) (hba : b ≤ a) (hden : 0 < den)
    (hnat : num * decAtanh5Den (a + b) < decAtanh5LoNum (a - b) (a + b) * den) :
    (num : ℝ) / (den : ℝ) < Real.log ((a : ℝ) / (b : ℝ)) := by
  have h := (dec_log_atanh5_bounds hb hba).1
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hw_pos : (0 : ℝ) < (decAtanh5Den (a + b) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
  have hlt : (num : ℝ) / (den : ℝ) < (decAtanh5LoNum (a - b) (a + b) : ℝ) / (decAtanh5Den (a + b) : ℝ) := by
    rw [div_lt_div_iff₀ hden_pos hw_pos]; exact_mod_cast hnat
  exact lt_of_lt_of_le hlt h

theorem dec_log_lt_of_nat {a b num den : ℕ} (hb : 0 < b) (hba : b ≤ a) (hden : 0 < den)
    (hnat : decAtanh5HiNum (a - b) (a + b) * den < num * decAtanh5HiDen (a - b) (a + b)) :
    Real.log ((a : ℝ) / (b : ℝ)) < (num : ℝ) / (den : ℝ) := by
  have h := (dec_log_atanh5_bounds hb hba).2
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hup_pos : (0 : ℝ) < (decAtanh5HiDen (a - b) (a + b) : ℝ) := by
    unfold decAtanh5HiDen
    have h1 : 0 < a + b := by omega
    have h2 : (a - b) * (a - b) < (a + b) * (a + b) := Nat.mul_lt_mul'' (by omega) (by omega)
    have h3 : 0 < (a + b) * (a + b) - (a - b) * (a - b) := Nat.sub_pos_of_lt h2
    positivity
  have hlt : (decAtanh5HiNum (a - b) (a + b) : ℝ) / (decAtanh5HiDen (a - b) (a + b) : ℝ) <
      (num : ℝ) / (den : ℝ) := by
    rw [div_lt_div_iff₀ hup_pos hden_pos]; exact_mod_cast hnat
  exact lt_of_le_of_lt h hlt

/-- 15-digit enclosure for `Real.log 2` via `2 = (10/9)^3 · (9/8)^3 · (128/125)`. -/
theorem dec_log_two_15d :
    (693147180559922 : ℝ) / 10 ^ 15 < Real.log 2 ∧
    Real.log 2 < (693147180559953 : ℝ) / 10 ^ 15 := by
  have h1lo := dec_log_gt_of_nat (a := 10) (b := 9) (num := 105360515657824) (den := 10 ^ 15)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h1hi := dec_log_lt_of_nat (a := 10) (b := 9) (num := 105360515657827) (den := 10 ^ 15)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h2lo := dec_log_gt_of_nat (a := 9) (b := 8) (num := 117783035656378) (den := 10 ^ 15)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h2hi := dec_log_lt_of_nat (a := 9) (b := 8) (num := 117783035656385) (den := 10 ^ 15)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h3lo := dec_log_gt_of_nat (a := 128) (b := 125) (num := 23716526617316) (den := 10 ^ 15)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h3hi := dec_log_lt_of_nat (a := 128) (b := 125) (num := 23716526617317) (den := 10 ^ 15)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have hdecomp : Real.log 2 = 3 * Real.log ((10 : ℝ) / 9) + 3 * Real.log ((9 : ℝ) / 8) +
      Real.log ((128 : ℝ) / 125) := by
    have hp1 : (3 : ℝ) * Real.log ((10 : ℝ) / 9) = Real.log (((10 : ℝ) / 9) ^ (3 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    have hp2 : (3 : ℝ) * Real.log ((9 : ℝ) / 8) = Real.log (((9 : ℝ) / 8) ^ (3 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    rw [hp1, hp2, ← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    norm_num
  rw [hdecomp]
  norm_num at h1lo h1hi h2lo h2hi h3lo h3hi ⊢
  constructor
  · linarith only [h1lo, h2lo, h3lo]
  · linarith only [h1hi, h2hi, h3hi]

/-- Pure-`Nat` soundness for `num / den < Real.logb 2 (a / b)` (`0 < b ≤ a`). -/
theorem dec_logb2_gt_of_nat {a b num den : ℕ} (hb : 0 < b) (hba : b ≤ a) (hden : 0 < den)
    (hnat : num * decAtanh5Den (a + b) * 693147180559953 <
      decAtanh5LoNum (a - b) (a + b) * (den * 10 ^ 15)) :
    (num : ℝ) / (den : ℝ) < Real.logb 2 ((a : ℝ) / (b : ℝ)) := by
  have hlog := (dec_log_atanh5_bounds hb hba).1
  have hln2 := dec_log_two_15d.2
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hw_pos : (0 : ℝ) < (decAtanh5Den (a + b) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
  unfold Real.logb
  rw [lt_div_iff₀ hln2_pos]
  have h1 : (num : ℝ) / (den : ℝ) * Real.log 2 ≤
      (num : ℝ) / (den : ℝ) * ((693147180559953 : ℝ) / 10 ^ 15) :=
    mul_le_mul_of_nonneg_left hln2.le (by positivity)
  have h2 : (num : ℝ) / (den : ℝ) * ((693147180559953 : ℝ) / 10 ^ 15) <
      (decAtanh5LoNum (a - b) (a + b) : ℝ) / (decAtanh5Den (a + b) : ℝ) := by
    rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) hw_pos]
    have hr : ((num * decAtanh5Den (a + b) * 693147180559953 : ℕ) : ℝ) <
        ((decAtanh5LoNum (a - b) (a + b) * (den * 10 ^ 15) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hr; linarith only [hr]
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hlog)

/-- Pure-`Nat` soundness for `Real.logb 2 (a / b) < num / den` (`0 < b ≤ a`). -/
theorem dec_logb2_lt_of_nat {a b num den : ℕ} (hb : 0 < b) (hba : b ≤ a) (hden : 0 < den)
    (hnat : decAtanh5HiNum (a - b) (a + b) * (den * 10 ^ 15) <
      num * decAtanh5HiDen (a - b) (a + b) * 693147180559922) :
    Real.logb 2 ((a : ℝ) / (b : ℝ)) < (num : ℝ) / (den : ℝ) := by
  have hlog := (dec_log_atanh5_bounds hb hba).2
  have hln2 := dec_log_two_15d.1
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hup_pos : (0 : ℝ) < (decAtanh5HiDen (a - b) (a + b) : ℝ) := by
    unfold decAtanh5HiDen
    have h1 : 0 < a + b := by omega
    have h2 : (a - b) * (a - b) < (a + b) * (a + b) := Nat.mul_lt_mul'' (by omega) (by omega)
    have h3 : 0 < (a + b) * (a + b) - (a - b) * (a - b) := Nat.sub_pos_of_lt h2
    positivity
  unfold Real.logb
  rw [div_lt_iff₀ hln2_pos]
  have h1 : (decAtanh5HiNum (a - b) (a + b) : ℝ) / (decAtanh5HiDen (a - b) (a + b) : ℝ) <
      (num : ℝ) / (den : ℝ) * ((693147180559922 : ℝ) / 10 ^ 15) := by
    rw [div_mul_div_comm, div_lt_div_iff₀ hup_pos (by positivity)]
    have hr : ((decAtanh5HiNum (a - b) (a + b) * (den * 10 ^ 15) : ℕ) : ℝ) <
        ((num * decAtanh5HiDen (a - b) (a + b) * 693147180559922 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hr; linarith only [hr]
  have h2 : (num : ℝ) / (den : ℝ) * ((693147180559922 : ℝ) / 10 ^ 15) ≤
      (num : ℝ) / (den : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hln2.le (by positivity)
  exact lt_of_le_of_lt hlog (lt_of_lt_of_le h1 h2)

/-- **Suffix-tilt (`u = 3/25`) uniform pressure certificate (Lemma 17, `lem:suffix-pressure`):**
On all five charts, `2^{-3/25} · perronRowSum suffixVecR (3/25) c / suffixVecR c < 2^{0.994888886}`. -/
theorem suffix_tilt_pressure_cert (c : Fin 5) :
    (2 : ℝ) ^ (-(3 / 25 : ℝ)) * (perronRowSum suffixVecR (3 / 25 : ℝ) c / suffixVecR c) <
      (2 : ℝ) ^ (994888886 / 10 ^ 9 : ℝ) := by
  have hrow := suffix_row_ratio_lt c
  have hlog := dec_logb2_lt_of_nat (a := 21657832792) (b := 20000000000)
    (num := 114888886) (den := 10 ^ 9) (by decide) (by decide) (by decide) (by decide +kernel)
  have hlog2_full : Real.logb 2 ((21657832792 : ℝ) / 10 ^ 10) < 1114888886 / 10 ^ 9 := by
    have hsplit : (21657832792 : ℝ) / 10 ^ 10 = 2 * ((21657832792 : ℝ) / 20000000000) := by norm_num
    rw [hsplit, Real.logb_mul (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)]
    norm_num at hlog ⊢; linarith only [hlog]
  have hpow_lt : (21657832792 : ℝ) / 10 ^ 10 < (2 : ℝ) ^ (1114888886 / 10 ^ 9 : ℝ) := by
    have h1 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlog2_full
    rwa [Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)] at h1
  have hprod_lt : perronRowSum suffixVecR (3 / 25 : ℝ) c / suffixVecR c <
      (2 : ℝ) ^ (1114888886 / 10 ^ 9 : ℝ) := lt_trans hrow hpow_lt
  have hmul := mul_lt_mul_of_pos_left hprod_lt
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(3 / 25 : ℝ)))
  have hcomb : (2 : ℝ) ^ (-(3 / 25 : ℝ)) * (2 : ℝ) ^ (1114888886 / 10 ^ 9 : ℝ) =
      (2 : ℝ) ^ (994888886 / 10 ^ 9 : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; norm_num
  rwa [hcomb] at hmul

/-! ## 2. One-Window Refined Pressure Certificate (`0.00517263295017`) at `t = 122 / 1129` -/

theorem baseVec_pos (c : Fin 5) : 0 < baseVecR c := by
  unfold baseVecR baseVec; fin_cases c <;> norm_num

/-- Ceilings of `10^{18} · (a_c / 2)^{122 / 1129}` from `decimal-rate/check.py`. -/
def baseCeil18 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 1104082405244618874
  | 1 => 927834739993681335
  | 2 => 1144964755004829548
  | 3 => 1044788688447971187
  | _ => 1176484729938292259

/-- Pure-`Nat` `1129`-th power verification of all 5 ceilings `(a_c / 2)^{122 / 1129} ≤ baseCeil18 c / 10^{18}`. -/
theorem base_ceil18_pow1129_ok (c : Fin 5) :
    2 ^ 122 * (baseCeil18 c - 1) ^ 1129 < (10 ^ 18) ^ 1129 * (oddDigit c) ^ 122 ∧
    (10 ^ 18) ^ 1129 * (oddDigit c) ^ 122 ≤ 2 ^ 122 * (baseCeil18 c) ^ 1129 := by
  fin_cases c <;> constructor <;> decide +kernel

/-- Real-valued bound `(a_c / 2)^{122 / 1129} ≤ baseCeil18 c / 10^{18}` for all 5 charts. -/
theorem base_ceil18_real_le (c : Fin 5) :
    ((oddDigit c : ℝ) / 2) ^ (122 / 1129 : ℝ) ≤ (baseCeil18 c : ℝ) / 10 ^ 18 := by
  have hnat := (base_ceil18_pow1129_ok c).2
  have ha_pos : (0 : ℝ) < (oddDigit c : ℝ) := Nat.cast_pos.mpr (oddDigit_pos c)
  have hpow : (((oddDigit c : ℝ) / 2) ^ (122 / 1129 : ℝ)) ^ (1129 : ℕ) =
      ((oddDigit c : ℝ) / 2) ^ (122 : ℕ) := by
    rw [← Real.rpow_natCast _ 1129, ← Real.rpow_mul (by positivity)]
    norm_num
  have hle : (((oddDigit c : ℝ) / 2) ^ (122 / 1129 : ℝ)) ^ (1129 : ℕ) ≤
      ((baseCeil18 c : ℝ) / 10 ^ 18) ^ (1129 : ℕ) := by
    rw [hpow, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hr : (((10 ^ 18) ^ 1129 * (oddDigit c) ^ 122 : ℕ) : ℝ) ≤
        ((2 ^ 122 * (baseCeil18 c) ^ 1129 : ℕ) : ℝ) := by exact_mod_cast hnat
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hr
    rw [mul_comm ((oddDigit c : ℝ) ^ 122), mul_comm ((baseCeil18 c : ℝ) ^ 1129)]
    exact hr
  exact le_of_pow_le_pow_left₀ (by decide : 1129 ≠ 0) (by positivity) hle

/-- **One-Window Refined Pressure Certificate (`0.00517263295017`, `decimal-rate/check.py`):**
On all five charts at `t = 122 / 1129`:
1. `(2 : ℝ) ^ (-(122 / 1129)) · perronRowSum baseVecR (122 / 1129) c / (2 · baseVecR c) ≤ R_*`,
2. `-Real.logb 2 R_* > 517263295017 / 10^{14}`,
3. Numerical lower-bound certificates `1 - Real.logb 2 (1 + (19 / 100)^r)` exceeding `0.9981`
   at `r = 4` and `0.99993` at `r = 6` (certifying the scalar lower-bound expressions directly,
   without defining a separate multi-copy atom dimension object in Lean). -/
theorem one_window_pressure_00517263295017 :
    (∀ c : Fin 5,
      (2 : ℝ) ^ (-(122 / 1129 : ℝ)) * perronRowSum baseVecR (122 / 1129 : ℝ) c /
        (2 * baseVecR c) ≤ (refinedRowRatioNum : ℝ) / (refinedRowRatioDen : ℝ)) ∧
    (517263295017 : ℝ) / 10 ^ 14 <
      -Real.logb 2 ((refinedRowRatioNum : ℝ) / (refinedRowRatioDen : ℝ)) ∧
    (9981 : ℝ) / 10000 < 1 - Real.logb 2 (1 + ((19 : ℝ) / 100) ^ 4) ∧
    (99993 : ℝ) / 100000 < 1 - Real.logb 2 (1 + ((19 : ℝ) / 100) ^ 6) := by
  have hrow_all : ∀ c : Fin 5,
      (2 : ℝ) ^ (-(122 / 1129 : ℝ)) * perronRowSum baseVecR (122 / 1129 : ℝ) c /
        (2 * baseVecR c) ≤ (refinedRowRatioNum : ℝ) / (refinedRowRatioDen : ℝ) := by
    intro c
    have hnat : (baseCeil18 ⟨1, by decide⟩ * baseVec (evenChart c) +
        baseCeil18 c * baseVec (oddChart c)) * refinedRowRatioDen ≤
        refinedRowRatioNum * (2 * 10 ^ 18 * baseVec c) := by
      fin_cases c <;> decide +kernel
    have hce1 := base_ceil18_real_le ⟨1, by decide⟩
    have hce1' : (2 : ℝ) ^ (-(122 / 1129 : ℝ)) ≤ (baseCeil18 ⟨1, by decide⟩ : ℝ) / 10 ^ 18 := by
      have h1 : ((oddDigit ⟨1, by decide⟩ : ℝ) / 2) = (2 : ℝ)⁻¹ := by
        unfold oddDigit; norm_num
      rw [h1, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num)] at hce1
      exact hce1
    have hcec := base_ceil18_real_le c
    have hcec' : (2 : ℝ) ^ (-(122 / 1129 : ℝ)) * (oddDigit c : ℝ) ^ (122 / 1129 : ℝ) ≤
        (baseCeil18 c : ℝ) / 10 ^ 18 := by
      have ha : (0 : ℝ) < (oddDigit c : ℝ) := Nat.cast_pos.mpr (oddDigit_pos c)
      have heq : (2 : ℝ) ^ (-(122 / 1129 : ℝ)) * (oddDigit c : ℝ) ^ (122 / 1129 : ℝ) =
          ((oddDigit c : ℝ) / 2) ^ (122 / 1129 : ℝ) := by
        rw [Real.div_rpow ha.le (by norm_num),
          Real.rpow_neg (by norm_num), mul_comm, ← div_eq_mul_inv]
      rw [heq]; exact hcec
    have hve := baseVec_pos (evenChart c)
    have hvo := baseVec_pos (oddChart c)
    have hvc := baseVec_pos c
    have hnum_le : (2 : ℝ) ^ (-(122 / 1129 : ℝ)) * perronRowSum baseVecR (122 / 1129 : ℝ) c ≤
        ((baseCeil18 ⟨1, by decide⟩ : ℝ) / 10 ^ 18) * baseVecR (evenChart c) +
          ((baseCeil18 c : ℝ) / 10 ^ 18) * baseVecR (oddChart c) := by
      unfold perronRowSum
      have hexp : (2 : ℝ) ^ (-(122 / 1129 : ℝ)) *
          (baseVecR (evenChart c) + (oddDigit c : ℝ) ^ (122 / 1129 : ℝ) * baseVecR (oddChart c)) =
          (2 : ℝ) ^ (-(122 / 1129 : ℝ)) * baseVecR (evenChart c) +
          ((2 : ℝ) ^ (-(122 / 1129 : ℝ)) * (oddDigit c : ℝ) ^ (122 / 1129 : ℝ)) *
            baseVecR (oddChart c) := by ring
      rw [hexp]
      exact add_le_add (mul_le_mul_of_nonneg_right hce1' hve.le)
        (mul_le_mul_of_nonneg_right hcec' hvo.le)
    have hden_pos : (0 : ℝ) < (refinedRowRatioDen : ℝ) := by unfold refinedRowRatioDen; norm_num
    have hstep1 : (2 : ℝ) ^ (-(122 / 1129 : ℝ)) * perronRowSum baseVecR (122 / 1129 : ℝ) c /
        (2 * baseVecR c) ≤
        (((baseCeil18 ⟨1, by decide⟩ : ℝ) / 10 ^ 18) * baseVecR (evenChart c) +
          ((baseCeil18 c : ℝ) / 10 ^ 18) * baseVecR (oddChart c)) / (2 * baseVecR c) :=
      div_le_div_of_nonneg_right hnum_le (by linarith)
    have hstep2 : (((baseCeil18 ⟨1, by decide⟩ : ℝ) / 10 ^ 18) * baseVecR (evenChart c) +
        ((baseCeil18 c : ℝ) / 10 ^ 18) * baseVecR (oddChart c)) / (2 * baseVecR c) ≤
        (refinedRowRatioNum : ℝ) / (refinedRowRatioDen : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) hden_pos]
      have hr : (((baseCeil18 ⟨1, by decide⟩ * baseVec (evenChart c) +
          baseCeil18 c * baseVec (oddChart c)) * refinedRowRatioDen : ℕ) : ℝ) ≤
          ((refinedRowRatioNum * (2 * 10 ^ 18 * baseVec c) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      unfold baseVecR
      push_cast at hr
      have hscale : (0 : ℝ) < (10 ^ 18 : ℝ) := by positivity
      have hmul : (((baseCeil18 ⟨1, by decide⟩ : ℝ) / 10 ^ 18 * (baseVec (evenChart c) : ℝ) +
          (baseCeil18 c : ℝ) / 10 ^ 18 * (baseVec (oddChart c) : ℝ)) * (refinedRowRatioDen : ℝ)) *
          10 ^ 18 ≤ ((refinedRowRatioNum : ℝ) * (2 * (baseVec c : ℝ))) * 10 ^ 18 := by
        have hl : (((baseCeil18 ⟨1, by decide⟩ : ℝ) / 10 ^ 18 * (baseVec (evenChart c) : ℝ) +
            (baseCeil18 c : ℝ) / 10 ^ 18 * (baseVec (oddChart c) : ℝ)) * (refinedRowRatioDen : ℝ)) *
            10 ^ 18 =
            ((baseCeil18 ⟨1, by decide⟩ : ℝ) * (baseVec (evenChart c) : ℝ) +
              (baseCeil18 c : ℝ) * (baseVec (oddChart c) : ℝ)) * (refinedRowRatioDen : ℝ) := by ring
        have hr' : ((refinedRowRatioNum : ℝ) * (2 * (baseVec c : ℝ))) * 10 ^ 18 =
            (refinedRowRatioNum : ℝ) * (2 * 10 ^ 18 * (baseVec c : ℝ)) := by ring
        rw [hl, hr']; norm_num at hr ⊢; exact hr
      exact le_of_mul_le_mul_right hmul hscale
    exact hstep1.trans hstep2
  have htheta : (517263295017 : ℝ) / 10 ^ 14 <
      -Real.logb 2 ((refinedRowRatioNum : ℝ) / (refinedRowRatioDen : ℝ)) := by
    have hlog := dec_logb2_gt_of_nat (a := refinedRowRatioDen) (b := refinedRowRatioNum)
      (num := 517263295017) (den := 10 ^ 14) (by unfold refinedRowRatioNum; decide)
      (by unfold refinedRowRatioNum refinedRowRatioDen; decide) (by decide) (by decide +kernel)
    have hneg : -Real.logb 2 ((refinedRowRatioNum : ℝ) / (refinedRowRatioDen : ℝ)) =
        Real.logb 2 ((refinedRowRatioDen : ℝ) / (refinedRowRatioNum : ℝ)) := by
      unfold Real.logb
      rw [← neg_div, ← Real.log_inv, inv_div]
    rw [hneg]; exact_mod_cast hlog
  have hd4 : (9981 : ℝ) / 10000 < 1 - Real.logb 2 (1 + ((19 : ℝ) / 100) ^ 4) := by
    have hln2 := dec_log_two_15d.1
    have hlog_le : Real.log (1 + ((19 : ℝ) / 100) ^ 4) ≤ ((19 : ℝ) / 100) ^ 4 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + ((19 : ℝ) / 100) ^ 4)
      linarith
    have hlogb_lt : Real.logb 2 (1 + ((19 : ℝ) / 100) ^ 4) < 19 / 10000 := by
      unfold Real.logb
      rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
      have hmul : (19 / 10000 : ℝ) * ((693147180559922 : ℝ) / 10 ^ 15) <
          (19 / 10000 : ℝ) * Real.log 2 := mul_lt_mul_of_pos_left hln2 (by norm_num)
      have hnum : ((19 : ℝ) / 100) ^ 4 <
          (19 / 10000 : ℝ) * ((693147180559922 : ℝ) / 10 ^ 15) := by norm_num
      exact lt_of_le_of_lt hlog_le (lt_trans hnum hmul)
    linarith only [hlogb_lt]
  have hd6 : (99993 : ℝ) / 100000 < 1 - Real.logb 2 (1 + ((19 : ℝ) / 100) ^ 6) := by
    have hln2 := dec_log_two_15d.1
    have hlog_le : Real.log (1 + ((19 : ℝ) / 100) ^ 6) ≤ ((19 : ℝ) / 100) ^ 6 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + ((19 : ℝ) / 100) ^ 6)
      linarith
    have hlogb_lt : Real.logb 2 (1 + ((19 : ℝ) / 100) ^ 6) < 7 / 100000 := by
      unfold Real.logb
      rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
      have hmul : (7 / 100000 : ℝ) * ((693147180559922 : ℝ) / 10 ^ 15) <
          (7 / 100000 : ℝ) * Real.log 2 := mul_lt_mul_of_pos_left hln2 (by norm_num)
      have hnum : ((19 : ℝ) / 100) ^ 6 <
          (7 / 100000 : ℝ) * ((693147180559922 : ℝ) / 10 ^ 15) := by norm_num
      exact lt_of_le_of_lt hlog_le (lt_trans hnum hmul)
    linarith only [hlogb_lt]
  exact ⟨hrow_all, htheta, hd4, hd6⟩

/-! ## 3. Exact 15-State Base-Tilt Bellman Bounds for `baseProb` (`1.00088819` feasible, `z ≥ 1.00088820` infeasible) -/

theorem base_odds_pow1129_ok (c : Fin 5) :
    (baseOddLower12 c * baseVec (evenChart c)) ^ 1129 <
      ((10 ^ 12 - baseOddLower12 c) * baseVec (oddChart c)) ^ 1129 * (oddDigit c) ^ 122 ∧
    ((10 ^ 12 - (baseOddLower12 c + 1)) * baseVec (oddChart c)) ^ 1129 * (oddDigit c) ^ 122 <
      ((baseOddLower12 c + 1) * baseVec (evenChart c)) ^ 1129 := by
  fin_cases c <;> constructor <;> decide +kernel

/-- **Exact `10^{-12}` enclosure of all 10 base-tilt edge probabilities and `|2p - 1| < 0.19`:**
Proved unconditionally from the `1129`-th power odds inequalities (`check_decimal_bellman.py`). -/
theorem bellman_base_odds_bounds (c : Fin 5) :
    (baseOddLower12 c : ℝ) / 10 ^ 12 < baseProb c true ∧
    baseProb c true < ((baseOddLower12 c + 1 : ℕ) : ℝ) / 10 ^ 12 ∧
    (∀ b : Bool, (baseBranchLo12 c b : ℝ) / 10 ^ 12 < baseProb c b ∧
      baseProb c b < (baseBranchHi12 c b : ℝ) / 10 ^ 12) ∧
    |2 * baseProb c true - 1| < 19 / 100 := by
  have hnat := base_odds_pow1129_ok c
  have hve := baseVec_pos (evenChart c)
  have hvo := baseVec_pos (oddChart c)
  have ha_pos : (0 : ℝ) < (oddDigit c : ℝ) := Nat.cast_pos.mpr (oddDigit_pos c)
  have hrs := perron_rowSum_pos baseVec_pos (122 / 1129 : ℝ) c
  have hlt_1012 : baseOddLower12 c + 1 < 10 ^ 12 := by fin_cases c <;> decide
  have hpow_a : ((oddDigit c : ℝ) ^ (122 / 1129 : ℝ)) ^ (1129 : ℕ) = (oddDigit c : ℝ) ^ (122 : ℕ) := by
    rw [← Real.rpow_natCast _ 1129, ← Real.rpow_mul ha_pos.le]; norm_num
  have hlo : (baseOddLower12 c : ℝ) / 10 ^ 12 < baseProb c true := by
    have hpow_lt : ((baseOddLower12 c : ℝ) * baseVecR (evenChart c)) ^ (1129 : ℕ) <
        (((10 ^ 12 - baseOddLower12 c : ℕ) : ℝ) * baseVecR (oddChart c) *
          (oddDigit c : ℝ) ^ (122 / 1129 : ℝ)) ^ (1129 : ℕ) := by
      conv_rhs => rw [mul_pow, hpow_a]
      unfold baseVecR
      exact_mod_cast hnat.1
    have hlin_lt : (baseOddLower12 c : ℝ) * baseVecR (evenChart c) <
        ((10 ^ 12 - baseOddLower12 c : ℕ) : ℝ) * baseVecR (oddChart c) *
          (oddDigit c : ℝ) ^ (122 / 1129 : ℝ) :=
      lt_of_pow_lt_pow_left₀ 1129 (by positivity) hpow_lt
    have hsub_cast : ((10 ^ 12 - baseOddLower12 c : ℕ) : ℝ) =
        (10 ^ 12 : ℝ) - (baseOddLower12 c : ℝ) := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hsub_cast] at hlin_lt
    unfold baseProb perronProb
    simp only [↓reduceIte]
    rw [div_lt_div_iff₀ (by positivity) hrs]
    unfold perronRowSum
    linarith only [hlin_lt]
  have hhi : baseProb c true < ((baseOddLower12 c + 1 : ℕ) : ℝ) / 10 ^ 12 := by
    have hpow_lt : (((10 ^ 12 - (baseOddLower12 c + 1) : ℕ) : ℝ) * baseVecR (oddChart c) *
          (oddDigit c : ℝ) ^ (122 / 1129 : ℝ)) ^ (1129 : ℕ) <
        (((baseOddLower12 c + 1 : ℕ) : ℝ) * baseVecR (evenChart c)) ^ (1129 : ℕ) := by
      conv_lhs => rw [mul_pow, hpow_a]
      unfold baseVecR
      exact_mod_cast hnat.2
    have hlin_lt : ((10 ^ 12 - (baseOddLower12 c + 1) : ℕ) : ℝ) * baseVecR (oddChart c) *
          (oddDigit c : ℝ) ^ (122 / 1129 : ℝ) <
        ((baseOddLower12 c + 1 : ℕ) : ℝ) * baseVecR (evenChart c) :=
      lt_of_pow_lt_pow_left₀ 1129 (by positivity) hpow_lt
    have hsub_cast : ((10 ^ 12 - (baseOddLower12 c + 1) : ℕ) : ℝ) =
        (10 ^ 12 : ℝ) - ((baseOddLower12 c + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hsub_cast] at hlin_lt
    unfold baseProb perronProb
    simp only [↓reduceIte]
    rw [div_lt_div_iff₀ hrs (by positivity)]
    unfold perronRowSum
    linarith only [hlin_lt]
  have hall_b : ∀ b : Bool, (baseBranchLo12 c b : ℝ) / 10 ^ 12 < baseProb c b ∧
      baseProb c b < (baseBranchHi12 c b : ℝ) / 10 ^ 12 := by
    intro b
    cases b
    · have hsum : baseProb c false + baseProb c true = 1 :=
        perron_prob_sum_one baseVec_pos (122 / 1129 : ℝ) c
      unfold baseBranchLo12 baseBranchHi12
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcast1 : ((10 ^ 12 - baseOddLower12 c - 1 : ℕ) : ℝ) =
          (10 ^ 12 : ℝ) - ((baseOddLower12 c + 1 : ℕ) : ℝ) := by
        have : 10 ^ 12 - baseOddLower12 c - 1 = 10 ^ 12 - (baseOddLower12 c + 1) := by omega
        rw [this, Nat.cast_sub (by omega)]; norm_num
      have hcast2 : ((10 ^ 12 - baseOddLower12 c : ℕ) : ℝ) =
          (10 ^ 12 : ℝ) - (baseOddLower12 c : ℝ) := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hcast1, hcast2]
      constructor <;> linarith only [hlo, hhi, hsum]
    · exact ⟨hlo, hhi⟩
  have hbias : |2 * baseProb c true - 1| < 19 / 100 := by
    have hnum_lo : (405 : ℝ) / 1000 < (baseOddLower12 c : ℝ) / 10 ^ 12 := by
      unfold baseOddLower12; fin_cases c <;> norm_num
    have hnum_hi : ((baseOddLower12 c + 1 : ℕ) : ℝ) / 10 ^ 12 < 595 / 1000 := by
      unfold baseOddLower12; fin_cases c <;> norm_num
    rw [abs_lt]
    constructor <;> linarith only [hlo, hhi, hnum_lo, hnum_hi]
  exact ⟨hlo, hhi, hall_b, hbias⟩

def bellmanMarkNum (m : Bool) : ℕ :=
  if m then 100088819 else 10 ^ 8

def checkBellmanPrimalRow (i j : Fin 5) (m : Bool) : Bool :=
  let parent := bellmanPrimalPot (pairIdx i j)
  let c0 := bellmanPrimalPot (pairIdx (stepChart i false) (stepChart j (xor false m)))
  let c1 := bellmanPrimalPot (pairIdx (stepChart i true) (stepChart j (xor true m)))
  if i = j ∧ !m then
    decide (c0 = parent ∧ c1 = parent)
  else
    let gm0 := Nat.sqrt (baseBranchHi12 i false * baseBranchHi12 j (xor false m)) + 1
    let gm1 := Nat.sqrt (baseBranchHi12 i true * baseBranchHi12 j (xor true m)) + 1
    decide (bellmanMarkNum m * (gm0 * c0 + gm1 * c1) + 16 * 10 ^ 22 < parent * 10 ^ 8 * 10 ^ 12)

theorem bellman_primal_rows_ok :
    ∀ (i j : Fin 5) (m : Bool), checkBellmanPrimalRow i j m = true := by
  decide +kernel

/-- **Primal Feasibility Theorem (`z_*(baseProb) ≥ 1.00088819`, Theorem 6):**
The explicit positive symmetric 15-state potential `bellmanPrimalPot` satisfies all chart-pair
Bellman inequalities (`≤`) at `z = 1.00088819` in `ℝ` for the explicit test-vector branch law
`baseProb := perronProb baseVecR (122 / 1129)` (non-strict `≤` in this compared statement;
stricter off-diagonal slack is checked only in the internal rational helper `bellman_primal_rows_ok`). -/
theorem bellman_primal_100088819 (i j : Fin 5) (m : Bool) :
    (0 : ℝ) < (bellmanPrimalPot (pairIdx i j) : ℝ) ∧
    (if m then (100088819 / 10 ^ 8 : ℝ) else 1) *
      (Real.sqrt (baseProb i false * baseProb j (xor false m)) *
        (bellmanPrimalPot (pairIdx (stepChart i false) (stepChart j (xor false m))) : ℝ) +
       Real.sqrt (baseProb i true * baseProb j (xor true m)) *
        (bellmanPrimalPot (pairIdx (stepChart i true) (stepChart j (xor true m))) : ℝ)) ≤
      (bellmanPrimalPot (pairIdx i j) : ℝ) := by
  have hpos : (0 : ℝ) < (bellmanPrimalPot (pairIdx i j) : ℝ) := by
    have : 0 < bellmanPrimalPot (pairIdx i j) := by
      generalize pairIdx i j = p; fin_cases p <;> decide
    exact_mod_cast this
  refine ⟨hpos, ?_⟩
  have hok := bellman_primal_rows_ok i j m
  unfold checkBellmanPrimalRow at hok
  dsimp only at hok
  split_ifs at hok with hid
  · simp only [decide_eq_true_eq] at hok
    obtain ⟨hij, hm⟩ := hid
    have hm' : m = false := by cases m <;> simp_all
    subst hij; subst hm'
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Bool.xor_false] at hok ⊢
    rw [hok.1, hok.2]
    have hpe : 0 ≤ baseProb i false := (perron_prob_pos baseVec_pos (122 / 1129 : ℝ) i false).le
    have hpo : 0 ≤ baseProb i true := (perron_prob_pos baseVec_pos (122 / 1129 : ℝ) i true).le
    rw [Real.sqrt_mul_self hpe, Real.sqrt_mul_self hpo]
    have hsum : baseProb i false + baseProb i true = 1 :=
      perron_prob_sum_one baseVec_pos (122 / 1129 : ℝ) i
    apply le_of_eq
    calc baseProb i false * (bellmanPrimalPot (pairIdx i i) : ℝ) +
          baseProb i true * (bellmanPrimalPot (pairIdx i i) : ℝ)
        = (baseProb i false + baseProb i true) * (bellmanPrimalPot (pairIdx i i) : ℝ) := by ring
      _ = (bellmanPrimalPot (pairIdx i i) : ℝ) := by rw [hsum, one_mul]
  · simp only [decide_eq_true_eq] at hok
    have hgm : ∀ a : Bool,
        Real.sqrt (baseProb i a * baseProb j (xor a m)) ≤
          ((Nat.sqrt (baseBranchHi12 i a * baseBranchHi12 j (xor a m)) + 1 : ℕ) : ℝ) / 10 ^ 12 := by
      intro a
      have h1 := ((bellman_base_odds_bounds i).2.2.1 a).2.le
      have h2 := ((bellman_base_odds_bounds j).2.2.1 (xor a m)).2.le
      have hp2 := (perron_prob_pos baseVec_pos (122 / 1129 : ℝ) j (xor a m)).le
      have hprod := mul_le_mul h1 h2 hp2 (by positivity)
      have hlt_sq : baseBranchHi12 i a * baseBranchHi12 j (xor a m) <
          (Nat.sqrt (baseBranchHi12 i a * baseBranchHi12 j (xor a m)) + 1) ^ 2 := by
        rw [sq]; exact Nat.lt_succ_sqrt _
      have hsq : ((baseBranchHi12 i a : ℝ) / 10 ^ 12) * ((baseBranchHi12 j (xor a m) : ℝ) / 10 ^ 12) ≤
          (((Nat.sqrt (baseBranchHi12 i a * baseBranchHi12 j (xor a m)) + 1 : ℕ) : ℝ) / 10 ^ 12) ^ 2 := by
        rw [div_pow, div_mul_div_comm, ← sq]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast hlt_sq.le
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hprod.trans hsq⟩
    set c0 := bellmanPrimalPot (pairIdx (stepChart i false) (stepChart j (xor false m)))
    set c1 := bellmanPrimalPot (pairIdx (stepChart i true) (stepChart j (xor true m)))
    set gm0 := Nat.sqrt (baseBranchHi12 i false * baseBranchHi12 j (xor false m)) + 1
    set gm1 := Nat.sqrt (baseBranchHi12 i true * baseBranchHi12 j (xor true m)) + 1
    set parent := bellmanPrimalPot (pairIdx i j)
    have hsum_le := add_le_add
      (mul_le_mul_of_nonneg_right (hgm false) (Nat.cast_nonneg c0))
      (mul_le_mul_of_nonneg_right (hgm true) (Nat.cast_nonneg c1))
    have hmark_pos : (0 : ℝ) ≤ if m then (100088819 / 10 ^ 8 : ℝ) else 1 := by
      cases m <;> norm_num
    have h1 := mul_le_mul_of_nonneg_left hsum_le hmark_pos
    have hnat_lt : bellmanMarkNum m * (gm0 * c0 + gm1 * c1) <
        parent * 10 ^ 8 * 10 ^ 12 := by omega
    have hr : ((bellmanMarkNum m * (gm0 * c0 + gm1 * c1) : ℕ) : ℝ) <
        ((parent * 10 ^ 8 * 10 ^ 12 : ℕ) : ℝ) := by exact_mod_cast hnat_lt
    have hscale : (0 : ℝ) < (10 ^ 8 * 10 ^ 12 : ℝ) := by positivity
    have h2 : (if m then (100088819 / 10 ^ 8 : ℝ) else 1) *
        (((gm0 : ℝ) / 10 ^ 12) * (c0 : ℝ) + ((gm1 : ℝ) / 10 ^ 12) * (c1 : ℝ)) < (parent : ℝ) := by
      cases m
      · simp only [bellmanMarkNum, Bool.false_eq_true, ↓reduceIte, one_mul] at hr ⊢
        push_cast at hr
        have hmul : (((gm0 : ℝ) / 10 ^ 12) * (c0 : ℝ) + ((gm1 : ℝ) / 10 ^ 12) * (c1 : ℝ)) *
            (10 ^ 8 * 10 ^ 12) < (parent : ℝ) * (10 ^ 8 * 10 ^ 12) := by
          have hl : (((gm0 : ℝ) / 10 ^ 12) * (c0 : ℝ) + ((gm1 : ℝ) / 10 ^ 12) * (c1 : ℝ)) *
              (10 ^ 8 * 10 ^ 12) = 10 ^ 8 * ((gm0 : ℝ) * (c0 : ℝ) + (gm1 : ℝ) * (c1 : ℝ)) := by ring
          rw [hl]; linarith only [hr]
        exact lt_of_mul_lt_mul_right hmul hscale.le
      · simp only [bellmanMarkNum, ↓reduceIte] at hr ⊢
        push_cast at hr
        have hmul : ((100088819 / 10 ^ 8 : ℝ) *
            (((gm0 : ℝ) / 10 ^ 12) * (c0 : ℝ) + ((gm1 : ℝ) / 10 ^ 12) * (c1 : ℝ))) *
            (10 ^ 8 * 10 ^ 12) < (parent : ℝ) * (10 ^ 8 * 10 ^ 12) := by
          have hl : ((100088819 / 10 ^ 8 : ℝ) *
              (((gm0 : ℝ) / 10 ^ 12) * (c0 : ℝ) + ((gm1 : ℝ) / 10 ^ 12) * (c1 : ℝ))) *
              (10 ^ 8 * 10 ^ 12) = 100088819 * ((gm0 : ℝ) * (c0 : ℝ) + (gm1 : ℝ) * (c1 : ℝ)) := by
            ring
          rw [hl]; linarith only [hr]
        exact lt_of_mul_lt_mul_right hmul hscale.le
    exact h1.trans h2.le

/-- Canonical 11-coordinate quotient index collapsing all 5 diagonal pairs `(i, i)` to `0`
and mapping the 10 unordered off-diagonal pairs `{i, j}` (`i ≠ j`) to `1, …, 10`. -/
def dualCoord (i j : Fin 5) : Fin 11 :=
  let lo := min i.val j.val
  let hi := max i.val j.val
  if lo = hi then 0
  else match lo, hi with
  | 0, 1 => 1
  | 0, 2 => 2
  | 0, 3 => 3
  | 0, 4 => 4
  | 1, 2 => 5
  | 1, 3 => 6
  | 1, 4 => 7
  | 2, 3 => 8
  | 2, 4 => 9
  | _, _ => 10

/-- The 11 positive dual obstruction rows `(i, j, m, multiplier)` from `check_decimal_bellman.py`. -/
def dualRows : List (Fin 5 × Fin 5 × Bool × ℕ) :=
  [ (0, 1, true,  6176647437151),
    (0, 2, false, 7594647066084),
    (0, 3, false, 35014188064807),
    (0, 3, true,  142160),
    (0, 4, false, 16142113105836),
    (0, 4, true,  44271),
    (1, 1, true,  4996055930726),
    (1, 2, true,  3892989651584),
    (1, 3, true,  17916310285912),
    (1, 4, true,  8267048223524),
    (3, 4, false, 47943) ]

/-- Pure-`Int` scaled dual coefficient of coordinate `k : Fin 11` (scale `10^{20}` = `10^{12} · 10^8`),
rounding every geometric-mean edge weight downward via `Nat.sqrt`. -/
def dualCoeffInt (k : Fin 11) : ℤ :=
  dualRows.foldl (fun acc (i, j, m, mult) =>
    let fac : ℤ := if m then 100088820 else 10 ^ 8
    let gm0 : ℤ := (Nat.sqrt (baseBranchLo12 i false * baseBranchLo12 j (xor false m)) : ℤ)
    let gm1 : ℤ := (Nat.sqrt (baseBranchLo12 i true * baseBranchLo12 j (xor true m)) : ℤ)
    let kPar := dualCoord i j
    let kC0 := dualCoord (stepChart i false) (stepChart j (xor false m))
    let kC1 := dualCoord (stepChart i true) (stepChart j (xor true m))
    acc
      - (if kPar = k then (mult : ℤ) * 10 ^ 20 else 0)
      + (if kC0 = k then (mult : ℤ) * fac * gm0 else 0)
      + (if kC1 = k then (mult : ℤ) * fac * gm1 else 0)) 0

/-- Pure-kernel check that EVERY SINGLE ONE of the 11 dual coefficients is strictly positive. -/
theorem dual_coeffs_all_pos : ∀ k : Fin 11, 0 < dualCoeffInt k := by
  decide +kernel

/-- **Unconditional Dual Obstruction Theorem (infeasible for all `z ≥ 1.00088820`, giving `z_*(baseProb) ≤ 1.00088820`, Theorem 7):**
For ANY `z ≥ 100088820 / 10^8`, NO positive chart-pair potential `V : Fin 5 → Fin 5 → ℝ`
can satisfy the Bellman inequalities across all `(i, j, m)` for `baseProb := perronProb baseVecR (122 / 1129)`. -/
theorem bellman_dual_infeasible_100088820 {z : ℝ} (hz : (100088820 / 10 ^ 8 : ℝ) ≤ z)
    (V : Fin 5 → Fin 5 → ℝ) (hVpos : ∀ i j, 0 < V i j)
    (hfeas : ∀ (i j : Fin 5) (m : Bool),
      (if m then z else 1) *
        (Real.sqrt (baseProb i false * baseProb j (xor false m)) *
          V (stepChart i false) (stepChart j (xor false m)) +
         Real.sqrt (baseProb i true * baseProb j (xor true m)) *
          V (stepChart i true) (stepChart j (xor true m))) ≤ V i j) :
    False := by
  -- Step 1: Symmetrize V into W(i, j) = (V i j + V j i) / 2.
  let W : Fin 5 → Fin 5 → ℝ := fun i j => (V i j + V j i) / 2
  have hWpos : ∀ i j, 0 < W i j := fun i j => by
    dsimp [W]; linarith [hVpos i j, hVpos j i]
  have hWsymm : ∀ i j, W i j = W j i := fun i j => by dsimp [W]; ring
  have hWfeas : ∀ (i j : Fin 5) (m : Bool),
      (if m then z else 1) *
        (Real.sqrt (baseProb i false * baseProb j (xor false m)) *
          W (stepChart i false) (stepChart j (xor false m)) +
         Real.sqrt (baseProb i true * baseProb j (xor true m)) *
          W (stepChart i true) (stepChart j (xor true m))) ≤ W i j := by
    intro i j m
    have h1 := hfeas i j m
    have h2 := hfeas j i m
    have hswap :
        Real.sqrt (baseProb j false * baseProb i (xor false m)) *
          V (stepChart j false) (stepChart i (xor false m)) +
        Real.sqrt (baseProb j true * baseProb i (xor true m)) *
          V (stepChart j true) (stepChart i (xor true m)) =
        Real.sqrt (baseProb i false * baseProb j (xor false m)) *
          V (stepChart j (xor false m)) (stepChart i false) +
        Real.sqrt (baseProb i true * baseProb j (xor true m)) *
          V (stepChart j (xor true m)) (stepChart i true) := by
      cases m
      · simp only [Bool.xor_false]; rw [mul_comm (baseProb j false), mul_comm (baseProb j true)]
      · simp only [Bool.xor_true, Bool.not_false, Bool.not_true]
        rw [mul_comm (baseProb j false), mul_comm (baseProb j true)]; ring
    rw [hswap] at h2
    dsimp [W]
    linarith only [h1, h2]
  -- Step 2: By irreducibility (`diagonal_potential_const_of_bellman`), all 5 diagonals coincide.
  have hdiag_const : ∀ i j : Fin 5, W i i = W j j := by
    apply diagonal_potential_const_of_bellman
      (P := baseProb)
      (fun c b => perron_prob_pos baseVec_pos (122 / 1129 : ℝ) c b)
      (fun c => perron_prob_sum_one baseVec_pos (122 / 1129 : ℝ) c)
    intro c
    have hrow := hWfeas c c false
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Bool.xor_false, stepChart] at hrow
    have hpe : 0 ≤ baseProb c false := (perron_prob_pos baseVec_pos (122 / 1129 : ℝ) c false).le
    have hpo : 0 ≤ baseProb c true := (perron_prob_pos baseVec_pos (122 / 1129 : ℝ) c true).le
    rwa [Real.sqrt_mul_self hpe, Real.sqrt_mul_self hpo] at hrow
  -- Step 3: Define the 11 reduced coordinates w : Fin 11 → ℝ and verify W i j = w (dualCoord i j).
  let w : Fin 11 → ℝ := fun k =>
    match k.val with
    | 0 => W ⟨0, by decide⟩ ⟨0, by decide⟩
    | 1 => W ⟨0, by decide⟩ ⟨1, by decide⟩
    | 2 => W ⟨0, by decide⟩ ⟨2, by decide⟩
    | 3 => W ⟨0, by decide⟩ ⟨3, by decide⟩
    | 4 => W ⟨0, by decide⟩ ⟨4, by decide⟩
    | 5 => W ⟨1, by decide⟩ ⟨2, by decide⟩
    | 6 => W ⟨1, by decide⟩ ⟨3, by decide⟩
    | 7 => W ⟨1, by decide⟩ ⟨4, by decide⟩
    | 8 => W ⟨2, by decide⟩ ⟨3, by decide⟩
    | 9 => W ⟨2, by decide⟩ ⟨4, by decide⟩
    | _ => W ⟨3, by decide⟩ ⟨4, by decide⟩
  have hw_pos : ∀ k : Fin 11, 0 < w k := by
    intro k; fin_cases k <;> exact hWpos _ _
  have hW_eq_w : ∀ i j : Fin 5, W i j = w (dualCoord i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact hWsymm _ _ | exact hdiag_const _ _
  -- Step 4: Every dual row gives a nonpositive scaled integer-coefficient linear combination of w.
  have hrow_nonpos : ∀ (i j : Fin 5) (m : Bool) (mult : ℕ),
      let fac : ℤ := if m then 100088820 else 10 ^ 8
      let gm0 : ℤ := (Nat.sqrt (baseBranchLo12 i false * baseBranchLo12 j (xor false m)) : ℤ)
      let gm1 : ℤ := (Nat.sqrt (baseBranchLo12 i true * baseBranchLo12 j (xor true m)) : ℤ)
      (mult : ℝ) * (fac : ℝ) * (gm0 : ℝ) * w (dualCoord (stepChart i false) (stepChart j (xor false m))) +
      (mult : ℝ) * (fac : ℝ) * (gm1 : ℝ) * w (dualCoord (stepChart i true) (stepChart j (xor true m))) -
      (mult : ℝ) * (10 ^ 20 : ℝ) * w (dualCoord i j) ≤ 0 := by
    intro i j m mult fac gm0 gm1
    have hgm_lo : ∀ a : Bool,
        ((Nat.sqrt (baseBranchLo12 i a * baseBranchLo12 j (xor a m)) : ℕ) : ℝ) / 10 ^ 12 ≤
          Real.sqrt (baseProb i a * baseProb j (xor a m)) := by
      intro a
      have h1 := ((bellman_base_odds_bounds i).2.2.1 a).1.le
      have h2 := ((bellman_base_odds_bounds j).2.2.1 (xor a m)).1.le
      have hsq_nat : (Nat.sqrt (baseBranchLo12 i a * baseBranchLo12 j (xor a m))) ^ 2 ≤
          baseBranchLo12 i a * baseBranchLo12 j (xor a m) := by
        rw [sq]; exact Nat.sqrt_le _
      have hsq : (((Nat.sqrt (baseBranchLo12 i a * baseBranchLo12 j (xor a m)) : ℕ) : ℝ) / 10 ^ 12) ^ 2 ≤
          baseProb i a * baseProb j (xor a m) := by
        calc (((Nat.sqrt (baseBranchLo12 i a * baseBranchLo12 j (xor a m)) : ℕ) : ℝ) / 10 ^ 12) ^ 2
            ≤ ((baseBranchLo12 i a : ℝ) / 10 ^ 12) * ((baseBranchLo12 j (xor a m) : ℝ) / 10 ^ 12) := by
              rw [div_pow, div_mul_div_comm, ← sq]
              apply div_le_div_of_nonneg_right _ (by positivity)
              exact_mod_cast hsq_nat
          _ ≤ baseProb i a * baseProb j (xor a m) := mul_le_mul h1 h2 (by positivity)
              (perron_prob_pos baseVec_pos (122 / 1129 : ℝ) i a).le
      exact Real.le_sqrt_of_sq_le hsq
    have hfac_le : (fac : ℝ) / 10 ^ 8 ≤ if m then z else 1 := by
      cases m
      · dsimp [fac]; norm_num
      · dsimp [fac]; push_cast; exact hz
    have hsum_lo :
        ((gm0 : ℝ) / 10 ^ 12) * W (stepChart i false) (stepChart j (xor false m)) +
        ((gm1 : ℝ) / 10 ^ 12) * W (stepChart i true) (stepChart j (xor true m)) ≤
        Real.sqrt (baseProb i false * baseProb j (xor false m)) *
          W (stepChart i false) (stepChart j (xor false m)) +
        Real.sqrt (baseProb i true * baseProb j (xor true m)) *
          W (stepChart i true) (stepChart j (xor true m)) :=
      add_le_add (mul_le_mul_of_nonneg_right (by simpa [gm0] using hgm_lo false) (hWpos _ _).le)
        (mul_le_mul_of_nonneg_right (by simpa [gm1] using hgm_lo true) (hWpos _ _).le)
    have hsum_nonneg : 0 ≤ ((gm0 : ℝ) / 10 ^ 12) * W (stepChart i false) (stepChart j (xor false m)) +
        ((gm1 : ℝ) / 10 ^ 12) * W (stepChart i true) (stepChart j (xor true m)) :=
      add_nonneg (mul_nonneg (div_nonneg (by dsimp [gm0]; positivity) (by positivity)) (hWpos _ _).le)
        (mul_nonneg (div_nonneg (by dsimp [gm1]; positivity) (by positivity)) (hWpos _ _).le)
    have hfac_nonneg : 0 ≤ (fac : ℝ) / 10 ^ 8 := by cases m <;> dsimp [fac] <;> positivity
    have hprod_le : ((fac : ℝ) / 10 ^ 8) *
        (((gm0 : ℝ) / 10 ^ 12) * W (stepChart i false) (stepChart j (xor false m)) +
         ((gm1 : ℝ) / 10 ^ 12) * W (stepChart i true) (stepChart j (xor true m))) ≤ W i j := by
      have h1 := mul_le_mul hfac_le hsum_lo hsum_nonneg (hfac_nonneg.trans hfac_le)
      exact h1.trans (hWfeas i j m)
    rw [hW_eq_w i j, hW_eq_w (stepChart i false), hW_eq_w (stepChart i true)] at hprod_le
    have hmul := mul_le_mul_of_nonneg_left hprod_le
      (mul_nonneg (Nat.cast_nonneg mult) (by norm_num : (0 : ℝ) ≤ 10 ^ 20))
    have halg : (mult : ℝ) * 10 ^ 20 * (((fac : ℝ) / 10 ^ 8) *
        (((gm0 : ℝ) / 10 ^ 12) * w (dualCoord (stepChart i false) (stepChart j (xor false m))) +
         ((gm1 : ℝ) / 10 ^ 12) * w (dualCoord (stepChart i true) (stepChart j (xor true m))))) =
        (mult : ℝ) * (fac : ℝ) * (gm0 : ℝ) * w (dualCoord (stepChart i false) (stepChart j (xor false m))) +
        (mult : ℝ) * (fac : ℝ) * (gm1 : ℝ) * w (dualCoord (stepChart i true) (stepChart j (xor true m))) := by
      ring
    linarith only [hmul, halg]
  -- Step 5: Sum the 11 rows and compare with ∑ k, dualCoeffInt k * w k.
  have hfold_eq : ∀ (rows : List (Fin 5 × Fin 5 × Bool × ℕ)) (init : Fin 11 → ℤ),
      ∑ k : Fin 11, ((rows.foldl (fun acc (i, j, m, mult) => fun k' =>
        let fac : ℤ := if m then 100088820 else 10 ^ 8
        let gm0 : ℤ := (Nat.sqrt (baseBranchLo12 i false * baseBranchLo12 j (xor false m)) : ℤ)
        let gm1 : ℤ := (Nat.sqrt (baseBranchLo12 i true * baseBranchLo12 j (xor true m)) : ℤ)
        acc k'
          - (if dualCoord i j = k' then (mult : ℤ) * 10 ^ 20 else 0)
          + (if dualCoord (stepChart i false) (stepChart j (xor false m)) = k'
              then (mult : ℤ) * fac * gm0 else 0)
          + (if dualCoord (stepChart i true) (stepChart j (xor true m)) = k'
              then (mult : ℤ) * fac * gm1 else 0)) init k : ℤ) : ℝ) * w k ≤
      ∑ k : Fin 11, (init k : ℝ) * w k := by
    intro rows
    induction rows with
    | nil => intro init; exact le_rfl
    | cons r rs ih =>
        intro init
        rcases r with ⟨i, j, m, mult⟩
        simp only [List.foldl_cons]
        set fac : ℤ := if m then 100088820 else 10 ^ 8
        set gm0 : ℤ := (Nat.sqrt (baseBranchLo12 i false * baseBranchLo12 j (xor false m)) : ℤ)
        set gm1 : ℤ := (Nat.sqrt (baseBranchLo12 i true * baseBranchLo12 j (xor true m)) : ℤ)
        have hsplit :
            ∑ k : Fin 11,
              (((init k
                - (if dualCoord i j = k then (mult : ℤ) * 10 ^ 20 else 0)
                + (if dualCoord (stepChart i false) (stepChart j (xor false m)) = k
                    then (mult : ℤ) * fac * gm0 else 0)
                + (if dualCoord (stepChart i true) (stepChart j (xor true m)) = k
                    then (mult : ℤ) * fac * gm1 else 0) : ℤ) : ℝ) * w k) =
            (∑ k : Fin 11, (init k : ℝ) * w k) +
            ((mult : ℝ) * (fac : ℝ) * (gm0 : ℝ) *
                w (dualCoord (stepChart i false) (stepChart j (xor false m))) +
             (mult : ℝ) * (fac : ℝ) * (gm1 : ℝ) *
                w (dualCoord (stepChart i true) (stepChart j (xor true m))) -
             (mult : ℝ) * (10 ^ 20 : ℝ) * w (dualCoord i j)) := by
          have hterm : ∀ k : Fin 11,
              (((init k
                - (if dualCoord i j = k then (mult : ℤ) * 10 ^ 20 else 0)
                + (if dualCoord (stepChart i false) (stepChart j (xor false m)) = k
                    then (mult : ℤ) * fac * gm0 else 0)
                + (if dualCoord (stepChart i true) (stepChart j (xor true m)) = k
                    then (mult : ℤ) * fac * gm1 else 0) : ℤ) : ℝ) * w k) =
              (init k : ℝ) * w k
              - (if dualCoord i j = k then (mult : ℝ) * (10 ^ 20 : ℝ) * w k else 0)
              + (if dualCoord (stepChart i false) (stepChart j (xor false m)) = k
                  then (mult : ℝ) * (fac : ℝ) * (gm0 : ℝ) * w k else 0)
              + (if dualCoord (stepChart i true) (stepChart j (xor true m)) = k
                  then (mult : ℝ) * (fac : ℝ) * (gm1 : ℝ) * w k else 0) := by
            intro k; split_ifs <;> push_cast <;> ring
          simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          ring
        have hnp := hrow_nonpos i j m mult
        exact (ih _).trans (by rw [hsplit]; linarith only [hnp])
  have hpointwise : ∀ (rows : List (Fin 5 × Fin 5 × Bool × ℕ)) (init : Fin 11 → ℤ) (k : Fin 11),
      rows.foldl (fun acc (i, j, m, mult) => fun k' =>
        let fac : ℤ := if m then 100088820 else 10 ^ 8
        let gm0 : ℤ := (Nat.sqrt (baseBranchLo12 i false * baseBranchLo12 j (xor false m)) : ℤ)
        let gm1 : ℤ := (Nat.sqrt (baseBranchLo12 i true * baseBranchLo12 j (xor true m)) : ℤ)
        acc k'
          - (if dualCoord i j = k' then (mult : ℤ) * 10 ^ 20 else 0)
          + (if dualCoord (stepChart i false) (stepChart j (xor false m)) = k'
              then (mult : ℤ) * fac * gm0 else 0)
          + (if dualCoord (stepChart i true) (stepChart j (xor true m)) = k'
              then (mult : ℤ) * fac * gm1 else 0)) init k =
      rows.foldl (fun acc (i, j, m, mult) =>
        let fac : ℤ := if m then 100088820 else 10 ^ 8
        let gm0 : ℤ := (Nat.sqrt (baseBranchLo12 i false * baseBranchLo12 j (xor false m)) : ℤ)
        let gm1 : ℤ := (Nat.sqrt (baseBranchLo12 i true * baseBranchLo12 j (xor true m)) : ℤ)
        acc
          - (if dualCoord i j = k then (mult : ℤ) * 10 ^ 20 else 0)
          + (if dualCoord (stepChart i false) (stepChart j (xor false m)) = k
              then (mult : ℤ) * fac * gm0 else 0)
          + (if dualCoord (stepChart i true) (stepChart j (xor true m)) = k
              then (mult : ℤ) * fac * gm1 else 0)) (init k) := by
    intro rows
    induction rows with
    | nil => intro _ _; rfl
    | cons r rs ih => intro init k; rcases r with ⟨i, j, m, mult⟩; exact ih _ k
  have hsum_le_zero : ∑ k : Fin 11, (dualCoeffInt k : ℝ) * w k ≤ 0 := by
    have h := hfold_eq dualRows (fun _ => 0)
    simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero] at h
    have heq : ∀ k : Fin 11,
        dualRows.foldl (fun acc (i, j, m, mult) => fun k' =>
          let fac : ℤ := if m then 100088820 else 10 ^ 8
          let gm0 : ℤ := (Nat.sqrt (baseBranchLo12 i false * baseBranchLo12 j (xor false m)) : ℤ)
          let gm1 : ℤ := (Nat.sqrt (baseBranchLo12 i true * baseBranchLo12 j (xor true m)) : ℤ)
          acc k'
            - (if dualCoord i j = k' then (mult : ℤ) * 10 ^ 20 else 0)
            + (if dualCoord (stepChart i false) (stepChart j (xor false m)) = k'
                then (mult : ℤ) * fac * gm0 else 0)
            + (if dualCoord (stepChart i true) (stepChart j (xor true m)) = k'
                then (mult : ℤ) * fac * gm1 else 0)) (fun _ => 0) k = dualCoeffInt k :=
      fun k => hpointwise dualRows (fun _ => 0) k
    simp_rw [heq] at h
    exact h
  have hsum_pos : 0 < ∑ k : Fin 11, (dualCoeffInt k : ℝ) * w k := by
    apply Finset.sum_pos
    · intro k _
      have hc : (0 : ℝ) < (dualCoeffInt k : ℝ) := by exact_mod_cast dual_coeffs_all_pos k
      exact mul_pos hc (hw_pos k)
    · exact Finset.univ_nonempty
  linarith only [hsum_le_zero, hsum_pos]

/-! ## 4. Uniform `0.0052334` Paired-Product Two-Window Saving Certificate -/

/-- Real-valued binary logarithm enclosures matching `check_decimal_paired_product.py`:
- `0.00297465 < log_2(1.002064)`
- `0.03948828 < -log_2(0.973) < 0.03948830`
- `0.01889650 < -log_2(1 - (1 - 0.19^2)/2 · (1 - 0.973))` -/
theorem paired_product_log_bounds :
    (297465 : ℝ) / 10 ^ 8 < Real.logb 2 (1002064 / 10 ^ 6 : ℝ) ∧
    (3948828 : ℝ) / 10 ^ 8 < -Real.logb 2 (973 / 1000 : ℝ) ∧
    -Real.logb 2 (973 / 1000 : ℝ) < (3948830 : ℝ) / 10 ^ 8 ∧
    (1889650 : ℝ) / 10 ^ 8 <
      -Real.logb 2 (1 - ((1 - (19 / 100 : ℝ) ^ 2) / 2) * (1 - 973 / 1000)) := by
  have h1 := dec_logb2_gt_of_nat (a := 1002064) (b := 1000000) (num := 297465) (den := 10 ^ 8)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h2 := dec_logb2_gt_of_nat (a := 1000) (b := 973) (num := 3948828) (den := 10 ^ 8)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h3 := dec_logb2_lt_of_nat (a := 1000) (b := 973) (num := 3948830) (den := 10 ^ 8)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have h4 := dec_logb2_gt_of_nat (a := 20000000) (b := 19739747) (num := 1889650) (den := 10 ^ 8)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have hneg2 : -Real.logb 2 (973 / 1000 : ℝ) = Real.logb 2 ((1000 : ℝ) / 973) := by
    unfold Real.logb; rw [← neg_div, ← Real.log_inv]; norm_num
  have hneg4 : -Real.logb 2 (1 - ((1 - (19 / 100 : ℝ) ^ 2) / 2) * (1 - 973 / 1000)) =
      Real.logb 2 ((20000000 : ℝ) / 19739747) := by
    unfold Real.logb; rw [← neg_div, ← Real.log_inv]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num at h1 ⊢; exact h1
  · rw [hneg2]; norm_num at h2 ⊢; exact h2
  · rw [hneg2]; norm_num at h3 ⊢; exact h3
  · rw [hneg4]; norm_num at h4 ⊢; exact h4

/-- **Uniform `0.0052334` Paired-Product Saving Inequalities (Theorem 10, `thm:paired-slice`):**
Scalar inequalities for all real slice parameters `(δ, d_r)` with `δ ≥ -10^{-9}` and `d_r ≥ -10^{-9}`:
- Either `δ ≥ 0.0005627` (direct first-window saving `t · δ > g = 0.0000608`), OR
- `-10^{-9} ≤ δ < 0.0005627`, in which case there exists a balanced cutoff `b_* ≥ 0`
  (chosen after both slice parameters `δ` and `d_r` are fixed; explicitly constructed as a
  function of `(δ, d_r)` in the proof) simultaneously achieving the far-pair saving `F / 2 ≥ g`
  and either `b_* = 0` (all pairs distant, saving `≥ g`) or the close-pair saving `N(δ, d_r) / 2 > g`;
  the saving `g` is uniform across all `(δ, d_r)` with `δ, d_r ≥ -10^{-9}`, while the cutoff `b_*`
  depends on both `δ` and `d_r`. Both savings use the exact `log_2(1.002064)`, `-log_2(0.973)` and
  `-log_2(1 - μ(1 - 0.973))`; the proof builds `b_*` from the rational lower bound `0.00297465 < log_2(1.002064)`.
- Adding `θ = 0.00517263295017` gives `θ + g = 0.00523343295017 > 0.0052334 + 10^{-8}`. The step to survivor counts, conditional on `SchlickeweiFivePlaceSubspace`, is in `TwoWindowMain.lean`. -/
theorem paired_product_0052334_uniform_saving (δ d_r : ℝ)
    (hδ : -(1 / 10 ^ 9 : ℝ) ≤ δ) (hd_r : -(1 / 10 ^ 9 : ℝ) ≤ d_r) :
    let θ : ℝ := 517263295017 / 10 ^ 14
    let H : ℝ := 1 - θ
    let t : ℝ := 122 / 1129
    let u : ℝ := 3 / 25
    let Hu : ℝ := 994888886 / 10 ^ 9
    let β : ℝ := 1 / 2
    let ε : ℝ := 1 / 10 ^ 9
    let η : ℝ := 5627 / 10 ^ 7
    let g : ℝ := 608 / 10 ^ 7
    let qε : ℝ := t * ε * (1 + β)
    let logZ : ℝ := Real.logb 2 (1002064 / 10 ^ 6 : ℝ)
    let a : ℝ := -Real.logb 2 (973 / 1000 : ℝ)
    let A : ℝ := -Real.logb 2 (1 - ((1 - (19 / 100 : ℝ) ^ 2) / 2) * (1 - 973 / 1000))
    θ + g > 52334 / 10 ^ 7 + 1 / 10 ^ 8 ∧
    ((η ≤ δ ∧ g < t * δ) ∨
     (δ < η ∧
      let ρ : ℝ := 1 - β + max 0 δ + 2 * ε
      let len : ℝ := 1 - ρ
      ∃ b : ℝ, 0 ≤ b ∧
        g ≤ (len * (H - Hu) - H * (ρ - 1 + β) + (u - t) * δ + (2 * t - u) * d_r +
              b * logZ - qε) / 2 ∧
        (b = 0 ∨
          g < (H * (ρ - β) + t * (δ - d_r) - max 0 (ρ + d_r - β) +
                len * A - a * b - ε * ρ - qε) / 2))) := by
  intro θ H t u Hu β ε η g qε logZ a A
  have hlogs := paired_product_log_bounds
  have hlogZ_gt : (297465 : ℝ) / 10 ^ 8 < logZ := hlogs.1
  have ha_gt : (3948828 : ℝ) / 10 ^ 8 < a := hlogs.2.1
  have ha_lt : a < (3948830 : ℝ) / 10 ^ 8 := hlogs.2.2.1
  have hA_gt : (1889650 : ℝ) / 10 ^ 8 < A := hlogs.2.2.2
  have htot : θ + g > 52334 / 10 ^ 7 + 1 / 10 ^ 8 := by dsimp [θ, g]; norm_num
  refine ⟨htot, ?_⟩
  by_cases hhigh : η ≤ δ
  · left
    refine ⟨hhigh, ?_⟩
    have hmul : t * η ≤ t * δ := mul_le_mul_of_nonneg_left hhigh (by dsimp [t]; norm_num)
    have hnum : g < t * η := by dsimp [g, t, η]; norm_num
    linarith only [hnum, hmul]
  · right
    have hδ_lt : δ < η := lt_of_not_ge hhigh
    refine ⟨hδ_lt, ?_⟩
    set ρ : ℝ := 1 - β + max 0 δ + 2 * ε
    set len : ℝ := 1 - ρ
    set lam : ℝ := 297465 / 10 ^ 8
    set bRaw : ℝ := (2 * g + len * (Hu - H) + H * (ρ - 1 + β) - (u - t) * δ -
        (2 * t - u) * d_r + qε) / lam
    have hd_r_eps : 0 ≤ d_r + ε := by dsimp [ε]; linarith only [hd_r]
    by_cases hb0 : bRaw ≤ 0
    · refine ⟨0, le_rfl, ?_, Or.inl rfl⟩
      have hlam_pos : 0 < lam := by dsimp [lam]; norm_num
      have hnum_le : 2 * g + len * (Hu - H) + H * (ρ - 1 + β) - (u - t) * δ -
          (2 * t - u) * d_r + qε ≤ 0 := by
        have hmul := mul_nonpos_of_nonpos_of_nonneg hb0 hlam_pos.le
        have hcancel : bRaw * lam = 2 * g + len * (Hu - H) + H * (ρ - 1 + β) - (u - t) * δ -
            (2 * t - u) * d_r + qε := div_mul_cancel₀ _ hlam_pos.ne'
        linarith only [hmul, hcancel]
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      change g * 2 ≤ len * (H - Hu) - H * (ρ - 1 + β) + (u - t) * δ + (2 * t - u) * d_r +
          0 * logZ - qε
      have hgoal_eq : len * (H - Hu) - H * (ρ - 1 + β) + (u - t) * δ + (2 * t - u) * d_r +
          0 * logZ - qε = -(len * (Hu - H) + H * (ρ - 1 + β) - (u - t) * δ -
          (2 * t - u) * d_r + qε) := by ring
      rw [hgoal_eq]
      linarith only [hnum_le]
    · have hb_pos : 0 < bRaw := lt_of_not_ge hb0
      refine ⟨bRaw, hb_pos.le, ?_, Or.inr ?_⟩
      · have hlam_pos : 0 < lam := by dsimp [lam]; norm_num
        have hF_lam : len * (H - Hu) - H * (ρ - 1 + β) + (u - t) * δ + (2 * t - u) * d_r +
            bRaw * lam - qε = 2 * g := by
          dsimp [bRaw]; field_simp [hlam_pos.ne']; ring
        have hb_logZ : bRaw * lam < bRaw * logZ :=
          mul_lt_mul_of_pos_left hlogZ_gt hb_pos
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        change g * 2 ≤ len * (H - Hu) - H * (ρ - 1 + β) + (u - t) * δ + (2 * t - u) * d_r +
            bRaw * logZ - qε
        have hstep : len * (H - Hu) - H * (ρ - 1 + β) + (u - t) * δ + (2 * t - u) * d_r +
            bRaw * lam - qε < len * (H - Hu) - H * (ρ - 1 + β) + (u - t) * δ + (2 * t - u) * d_r +
            bRaw * logZ - qε := sub_lt_sub_right (add_lt_add_of_le_of_lt le_rfl hb_logZ) qε
        rw [hF_lam] at hstep
        rw [mul_comm]; exact hstep.le
      · -- Close-pair saving N(δ, d_r) / 2 > g:
        -- First reduce from d_r ≥ -ε to d_r = -ε using positive d_r-slope!
        set bEnd : ℝ := (2 * g + len * (Hu - H) + H * (ρ - 1 + β) - (u - t) * δ +
            (2 * t - u) * ε + qε) / lam
        have hlam_pos : 0 < lam := by dsimp [lam]; norm_num
        have hb_diff : bEnd - bRaw = (2 * t - u) / lam * (d_r + ε) := by
          dsimp [bEnd, bRaw]; field_simp [hlam_pos.ne']; ring
        have hlift_diff : max 0 (ρ + d_r - β) - max 0 (ρ - ε - β) ≤ d_r + ε := by
          have h1 : 0 ≤ max 0 (ρ - ε - β) := le_max_left _ _
          have h2 : ρ - ε - β ≤ max 0 (ρ - ε - β) := le_max_right _ _
          have h3 : max 0 (ρ + d_r - β) ≤ max 0 (ρ - ε - β) + (d_r + ε) := by
            apply max_le
            · linarith only [h1, hd_r_eps]
            · linarith only [h2]
          linarith only [h3]
        have hslope_pos : (0 : ℝ) < a * ((2 * t - u) / lam) - (1 + t) := by
          have h2tu : (0 : ℝ) < (2 * t - u) / lam := by dsimp [t, u, lam]; norm_num
          have hmul : (3948828 / 10 ^ 8 : ℝ) * ((2 * t - u) / lam) < a * ((2 * t - u) / lam) :=
            mul_lt_mul_of_pos_right ha_gt h2tu
          have hnum : (1 + t) < (3948828 / 10 ^ 8 : ℝ) * ((2 * t - u) / lam) := by
            dsimp [t, u, lam]; norm_num
          linarith only [hnum, hmul]
        have hN_mono :
            H * (ρ - β) + t * (δ + ε) - max 0 (ρ - ε - β) + len * A - a * bEnd - ε * ρ - qε ≤
            H * (ρ - β) + t * (δ - d_r) - max 0 (ρ + d_r - β) + len * A - a * bRaw - ε * ρ - qε := by
          have hterm_ge : 0 ≤ (a * ((2 * t - u) / lam) - (1 + t)) * (d_r + ε) :=
            mul_nonneg hslope_pos.le hd_r_eps
          have hab : a * (bEnd - bRaw) = a * ((2 * t - u) / lam) * (d_r + ε) := by
            rw [hb_diff]; ring
          have hterm_exp : (1 + t) * (d_r + ε) ≤ a * (bEnd - bRaw) := by
            have hid : (a * ((2 * t - u) / lam) - (1 + t)) * (d_r + ε) =
                a * ((2 * t - u) / lam) * (d_r + ε) - (1 + t) * (d_r + ε) := by ring
            rw [hid, ← hab] at hterm_ge
            exact sub_nonneg.mp hterm_ge
          have hlin : (1 + t) * (d_r + ε) = (d_r + ε) + t * (d_r + ε) := by ring
          have hdiff : t * (δ + ε) - t * (δ - d_r) = t * (d_r + ε) := by ring
          linarith only [hlift_diff, hterm_exp, hlin, hdiff]
        -- Replace A and a by their rational enclosures (since len > 0 and bEnd > 0):
        have hlen_pos : 0 < len := by
          dsimp [len, ρ, β, ε]
          have hmax : max 0 δ ≤ η := max_le (by dsimp [η]; norm_num) hδ_lt.le
          dsimp [η] at hmax; linarith only [hmax]
        have hbEnd_pos : 0 < bEnd := by
          have h2tu : (0 : ℝ) < (2 * t - u) / lam := by dsimp [t, u, lam]; norm_num
          have hge : 0 ≤ (2 * t - u) / lam * (d_r + ε) :=
            mul_nonneg h2tu.le hd_r_eps
          linarith only [hb_pos, hb_diff, hge]
        have hA_step : len * (1889650 / 10 ^ 8 : ℝ) < len * A :=
          mul_lt_mul_of_pos_left hA_gt hlen_pos
        have ha_step : a * bEnd < (3948830 / 10 ^ 8 : ℝ) * bEnd :=
          mul_lt_mul_of_pos_right ha_lt hbEnd_pos
        -- Now evaluate piecewise-affinely on [-ε, 0] and [0, η]:
        have hend_gt :
            2 * g < H * (ρ - β) + t * (δ + ε) - max 0 (ρ - ε - β) +
              len * (1889650 / 10 ^ 8 : ℝ) - (3948830 / 10 ^ 8 : ℝ) * bEnd - ε * ρ - qε := by
          by_cases hδ0 : δ ≤ 0
          · have hmax0 : max 0 δ = 0 := max_eq_left hδ0
            have hρ : ρ = 1 / 2 + 2 / 10 ^ 9 := by
              dsimp [ρ, β, ε]; rw [hmax0]; norm_num
            have hlift : max 0 (ρ - ε - β) = 1 / 10 ^ 9 := by
              rw [hρ]; dsimp [ε, β]; norm_num
            rw [hlift]
            dsimp [bEnd, len, qε, θ, H, t, u, Hu, β, ε, g, lam]
            rw [hρ]
            linarith only [hδ, hδ0]
          · have hδ0' : 0 ≤ δ := le_of_not_ge hδ0
            have hmax0 : max 0 δ = δ := max_eq_right hδ0'
            have hρ : ρ = 1 / 2 + δ + 2 / 10 ^ 9 := by
              dsimp [ρ, β, ε]; rw [hmax0]; ring
            have hlift : max 0 (ρ - ε - β) = δ + 1 / 10 ^ 9 := by
              rw [hρ]; dsimp [ε, β]
              have : 0 ≤ 1 / 2 + δ + 2 / 10 ^ 9 - 1 / 10 ^ 9 - 1 / 2 := by linarith only [hδ0']
              rw [max_eq_right this]; ring
            rw [hlift]
            dsimp [bEnd, len, qε, θ, H, t, u, Hu, β, ε, g, lam]
            rw [hρ]
            dsimp [η] at hδ_lt
            linarith only [hδ0', hδ_lt]
        have hmid : H * (ρ - β) + t * (δ + ε) - max 0 (ρ - ε - β) +
            len * (1889650 / 10 ^ 8 : ℝ) - (3948830 / 10 ^ 8 : ℝ) * bEnd - ε * ρ - qε <
            H * (ρ - β) + t * (δ + ε) - max 0 (ρ - ε - β) +
            len * A - a * bEnd - ε * ρ - qε := by
          have hdiff : (H * (ρ - β) + t * (δ + ε) - max 0 (ρ - ε - β) + len * A - a * bEnd - ε * ρ - qε) -
              (H * (ρ - β) + t * (δ + ε) - max 0 (ρ - ε - β) +
                len * (1889650 / 10 ^ 8 : ℝ) - (3948830 / 10 ^ 8 : ℝ) * bEnd - ε * ρ - qε) =
              (len * A - len * (1889650 / 10 ^ 8 : ℝ)) + ((3948830 / 10 ^ 8 : ℝ) * bEnd - a * bEnd) := by ring
          exact sub_pos.mp (by rw [hdiff]; exact add_pos (sub_pos.mpr hA_step) (sub_pos.mpr ha_step))
        have hfinal : 2 * g < H * (ρ - β) + t * (δ - d_r) - max 0 (ρ + d_r - β) +
            len * A - a * bRaw - ε * ρ - qε := lt_of_lt_of_le (lt_trans hend_gt hmid) hN_mono
        rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
        exact hfinal

end OuroborosTwoWindow
