/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import OuroborosTwoWindow.Certificates

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Perron Symmetry, Three-Point `σ₁₀` Bracket, Intercept Floor, Proposition 5 Certificates, & Odd-Offset `T_c`

Proves the unconditional results of Paper 2 listed below (Proposition 5 only as numerical certificates; *Two-Window Passage and Correlated
2-Adic Carry Coupling for Decimal Ouroboros*) in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`,
standard axioms only):

1. **Lemma 13(b) & Lemma 15 (`decOffset_div_decMult_eq_sum`, `intercept_bound_of_mult_floor`,
   `mult_floor_of_never_drops`):**
   - Exact rational intercept expansion `B_k(n) / D_k(n) = ∑_{r < k, a_r = 1} 2^r / D_{r+1}(n)`.
   - Intercept bound: for `ε > 0`, prefix multiplier floor `D_r(n) ≥ 2^{(1-ε) r}` (`0 ≤ r ≤ j`)
     implies `0 ≤ B_j(n) / D_j(n) ≤ j · 2^{ε j}`.
   - Never-dropping floor: for `ε > 0`, `n ≥ 1`, `n ≥ (2^ε - 1)⁻¹`, and `T10^[r] n ≥ n`
     (`0 ≤ r ≤ j`) imply `D_r(n) ≥ 2^{(1-ε) r}` for all `0 ≤ r ≤ j`.
2. **Proposition 4 (`perron_symmetry_p0_p1_eq_one`):**
   - For every real `t`, every positive right eigenvector `v` of `M_t` with eigenvalue `ρ > 0`
     satisfies `1 - p_0(t) = p_1(t) = 1 / (2^{1+t} ρ)`, `p_0(t) + p_1(t) = 1`, and unit Hellinger
     affinity `√(p_0 (1 - p_1)) + √((1 - p_0) p_1) = 1` identically.
3. **Proposition 3 (`perronRadius`, `perronRadius_convex`, `sigma10_three_point_bracket`):**
   - Defines the Collatz–Wielandt spectral radius `perronRadius t` and one-window pressure ceiling
     `sigma10 = -log_2 (inf_{t > 0} perronRadius t)`.
   - Proves both Collatz–Wielandt bounds, eigenvector exactness, 2-term Hölder log-convexity and
     convexity of `t ↦ perronRadius t`, and the three-point convexity enclosure
     `0.0051726329501765 < sigma10 < 0.00517263295019` using 23-digit unimodular 5-term `atanh`
     prime logs and a 15-term MVT Taylor `exp` enclosure.
4. **Proposition 5 (`chart_only_slice_ceiling`), numerical certificates only (no step to slice counts):**
   - Pressure lower bounds at `t ∈ {1/10, 3/25}`, scalar gain inequalities at `δ = 0.00025`, `d_r = 0`, `τ_lo = 0.47`, `τ_hi = 0.495`, `cut = 0.45`, `z = 1.00088819`
     (`direct < 0.00003001`, `far < 0.00002932`, `close < 0`), and scalar soft-lift expressions `> 0.00519874` at the same `z`, `β = 1/2`, `m = 0.4572`, `η = 0.00024167`, `δ ∈ {-10⁻⁹, 0, η}`.
5. **Propositions 11 & 12 unconditional (`subspace_scale_benchmarks`, `Tc` invariance & cycles):**
   - Ball-silence floor `k > 8 × 10^9` (for `δ_S > 0`, `N > 0`, `δ_S log_2 N < 10^{-9} k` and
     `log_2 N ≥ 8 / δ_S`), counting witness at `k = 3.6 × 10^{10}` (`+0.149558...`),
     `δ = 0` persistence at `k = 3.8 × 10^{10}`, and numerical arithmetic inequalities at
     `k = 5.5 × 10^{10}` and `k = 1.5 × 10^{11}` (not an explicit onset threshold of the
     asymptotic wrap-separation theorem, whose `H₀` in `SchlickeweiFivePlaceSubspace` is existential).
   - Odd-offset maps `Tc c` (positive integer `c ≡ 1 (mod 10)`): identical 5-chart transitions, `k`-step affine formula
     `2^k T_c^k(n) = D_k n + c B_k`, exact modulo-`5 · 2^k` coding bijection, never-dropping floor,
     exact carry-step invariance, and verified cycles of `T_1`, `T_21`, and `T_31`.
-/

@[expose] public section

namespace OuroborosTwoWindow

/-! ## 1. Lemma 13(b) & Lemma 15: Intercept Expansion, Intercept Bound, & Never-Dropping Floor -/

/-- **Lemma 13(b) (`lem:affine-identity`):** Exact rational intercept expansion
`B_k(n) / D_k(n) = ∑_{0 ≤ r < k, a_r(n) = 1} 2^r / D_{r+1}(n)`. -/
theorem decOffset_div_decMult_eq_sum (k n : ℕ) :
    (decOffset k n : ℝ) / (decMult k n : ℝ) =
      ∑ r ∈ Finset.range k,
        if decStepParity (T10^[r] n) then (2 : ℝ) ^ r / (decMult (r + 1) n : ℝ) else 0 := by
  induction k with
  | zero =>
      simp [decOffset, decMult]
  | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      set a : ℕ := branchMult (chartOf (T10^[k] n)) (decStepParity (T10^[k] n))
      have ha_pos : (0 : ℝ) < (a : ℝ) :=
        Nat.cast_pos.mpr (branchMult_pos (chartOf (T10^[k] n)) (decStepParity (T10^[k] n)))
      have hOff : decOffset (k + 1) n =
          decOffset k n * a + if decStepParity (T10^[k] n) then 2 ^ k else 0 := rfl
      have hMul : decMult (k + 1) n = decMult k n * a := rfl
      rw [hOff, hMul]
      cases hp : decStepParity (T10^[k] n)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_mul]
        rw [mul_div_mul_right _ _ ha_pos.ne']
      · simp only [↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [add_div, mul_div_mul_right _ _ ha_pos.ne']

/-- **Lemma 15(a) (`lem:intercept-floor`):** Under the prefix multiplier floor `D_r(n) ≥ 2^{(1 - ε) r}` (`0 ≤ r ≤ j`)
with `ε > 0`, the affine intercept satisfies `0 ≤ B_j(n) / D_j(n) ≤ j · 2^{ε j}`. -/
theorem intercept_bound_of_mult_floor {n j : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hfloor : ∀ r ≤ j, (2 : ℝ) ^ ((1 - ε) * (r : ℝ)) ≤ (decMult r n : ℝ)) :
    0 ≤ (decOffset j n : ℝ) / (decMult j n : ℝ) ∧
    (decOffset j n : ℝ) / (decMult j n : ℝ) ≤ (j : ℝ) * (2 : ℝ) ^ (ε * (j : ℝ)) := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rw [decOffset_div_decMult_eq_sum]
  have hterm : ∀ r ∈ Finset.range j,
      (if decStepParity (T10^[r] n) then (2 : ℝ) ^ r / (decMult (r + 1) n : ℝ) else 0) ≤
        (2 : ℝ) ^ (ε * (j : ℝ)) := by
    intro r hr
    have hrj : r + 1 ≤ j := Finset.mem_range.mp hr
    split_ifs
    · have hfl := hfloor (r + 1) hrj
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((1 - ε) * ((r + 1 : ℕ) : ℝ)) := by positivity
      have h1 : (2 : ℝ) ^ r / (decMult (r + 1) n : ℝ) ≤
          (2 : ℝ) ^ r / (2 : ℝ) ^ ((1 - ε) * ((r + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hpow_pos hfl
      have h2 : (2 : ℝ) ^ r / (2 : ℝ) ^ ((1 - ε) * ((r + 1 : ℕ) : ℝ)) =
          (2 : ℝ) ^ (ε * ((r + 1 : ℕ) : ℝ) - 1) := by
        rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1
        push_cast
        ring
      have h3 : (2 : ℝ) ^ (ε * ((r + 1 : ℕ) : ℝ) - 1) ≤ (2 : ℝ) ^ (ε * (j : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        have hrj_r : ((r + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hrj
        nlinarith
      exact h1.trans (by rw [h2]; exact h3)
    · positivity
  calc
    ∑ r ∈ Finset.range j,
        (if decStepParity (T10^[r] n) then (2 : ℝ) ^ r / (decMult (r + 1) n : ℝ) else 0)
      ≤ ∑ _r ∈ Finset.range j, (2 : ℝ) ^ (ε * (j : ℝ)) := Finset.sum_le_sum hterm
    _ = (j : ℝ) * (2 : ℝ) ^ (ε * (j : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Lemma 15(b) (`lem:intercept-floor`):** If `n ≥ 1` satisfies `T10^[r] n ≥ n` for all `0 ≤ r ≤ j` and
`n ≥ (2^ε - 1)⁻¹` (`ε > 0`), then `D_r(n) ≥ 2^{(1 - ε) r}` for every `0 ≤ r ≤ j`. -/
theorem mult_floor_of_never_drops {n j : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hε : 0 < ε)
    (hbig : ((2 : ℝ) ^ ε - 1)⁻¹ ≤ (n : ℝ))
    (hnd : ∀ r ≤ j, n ≤ T10^[r] n) :
    ∀ r ≤ j, (2 : ℝ) ^ ((1 - ε) * (r : ℝ)) ≤ (decMult r n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2eps_gt1 : (1 : ℝ) < (2 : ℝ) ^ ε :=
    Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hε
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ ε - 1 := sub_pos.mpr h2eps_gt1
  have hstep_le : (1 : ℝ) + 1 / (n : ℝ) ≤ (2 : ℝ) ^ ε := by
    have h1 : (1 : ℝ) / (n : ℝ) ≤ (2 : ℝ) ^ ε - 1 := by
      rw [div_le_iff₀ hn_pos]
      have hmul := mul_le_mul_of_nonneg_left hbig hden_pos.le
      rw [mul_inv_cancel₀ hden_pos.ne'] at hmul
      linarith
    linarith
  have htelesc : ∀ r ≤ j,
      (2 : ℝ) ^ r * (T10^[r] n : ℝ) ≤ (decMult r n : ℝ) * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ r := by
    intro r
    induction r with
    | zero =>
        intro _
        simp [decMult]
    | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        have hxr_ge : (n : ℝ) ≤ (T10^[r] n : ℝ) := by exact_mod_cast hnd r (by omega)
        have h2eq : (2 : ℝ) * (T10^[r + 1] n : ℝ) =
            (branchMult (chartOf (T10^[r] n)) (decStepParity (T10^[r] n)) : ℝ) *
              (T10^[r] n : ℝ) + (if decStepParity (T10^[r] n) then 1 else 0) := by
          rw [Function.iterate_succ_apply']
          have hnat := two_mul_T10_eq (T10^[r] n)
          cases hp : decStepParity (T10^[r] n) <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at hnat ⊢ <;>
            exact_mod_cast hnat
        set A : ℕ := branchMult (chartOf (T10^[r] n)) (decStepParity (T10^[r] n))
        have hA_ge1 : (1 : ℝ) ≤ (A : ℝ) := by
          have := branchMult_pos (chartOf (T10^[r] n)) (decStepParity (T10^[r] n))
          exact_mod_cast this
        have hstep_ineq :
            (2 : ℝ) * (T10^[r + 1] n : ℝ) ≤ (A : ℝ) * (T10^[r] n : ℝ) * (1 + 1 / (n : ℝ)) := by
          rw [h2eq]
          have h1_le : (1 : ℝ) ≤ (A : ℝ) * (T10^[r] n : ℝ) / (n : ℝ) := by
            rw [le_div_iff₀ hn_pos, one_mul]
            nlinarith
          have hadd : (A : ℝ) * (T10^[r] n : ℝ) * (1 + 1 / (n : ℝ)) =
              (A : ℝ) * (T10^[r] n : ℝ) + (A : ℝ) * (T10^[r] n : ℝ) / (n : ℝ) := by ring
          rw [hadd]
          split_ifs <;> linarith
        have hmult_succ : (decMult (r + 1) n : ℝ) = (decMult r n : ℝ) * (A : ℝ) := by
          rw [show decMult (r + 1) n = decMult r n * A from rfl, Nat.cast_mul]
        rw [hmult_succ, pow_succ, pow_succ]
        calc
          (2 : ℝ) ^ r * 2 * (T10^[r + 1] n : ℝ)
            = (2 : ℝ) ^ r * (2 * (T10^[r + 1] n : ℝ)) := by ring
          _ ≤ (2 : ℝ) ^ r * ((A : ℝ) * (T10^[r] n : ℝ) * (1 + 1 / (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hstep_ineq (by positivity)
          _ = (A : ℝ) * ((2 : ℝ) ^ r * (T10^[r] n : ℝ)) * (1 + 1 / (n : ℝ)) := by ring
          _ ≤ (A : ℝ) * ((decMult r n : ℝ) * (n : ℝ) * (1 + 1 / (n : ℝ)) ^ r) * (1 + 1 / (n : ℝ)) := by
              have hA0 : (0 : ℝ) ≤ (A : ℝ) := by linarith
              have hfac0 : (0 : ℝ) ≤ (1 + 1 / (n : ℝ)) := by positivity
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprev hA0) hfac0
          _ = (decMult r n : ℝ) * (A : ℝ) * (n : ℝ) * ((1 + 1 / (n : ℝ)) ^ r * (1 + 1 / (n : ℝ))) := by ring
  intro r hr
  have ht := htelesc r hr
  have hge_n : (n : ℝ) ≤ (T10^[r] n : ℝ) := by exact_mod_cast hnd r hr
  have hlhs : (2 : ℝ) ^ r * (n : ℝ) ≤ (2 : ℝ) ^ r * (T10^[r] n : ℝ) :=
    mul_le_mul_of_nonneg_left hge_n (by positivity)
  have hrpow : (1 + 1 / (n : ℝ)) ^ r ≤ (2 : ℝ) ^ (ε * (r : ℝ)) := by
    have h1 : (1 + 1 / (n : ℝ)) ^ r ≤ ((2 : ℝ) ^ ε) ^ r :=
      pow_le_pow_left₀ (by positivity) hstep_le r
    have h2 : ((2 : ℝ) ^ ε) ^ r = (2 : ℝ) ^ (ε * (r : ℝ)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ε) r, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rwa [h2] at h1
  have hcomb : (2 : ℝ) ^ r * (n : ℝ) ≤ (decMult r n : ℝ) * (n : ℝ) * (2 : ℝ) ^ (ε * (r : ℝ)) :=
    hlhs.trans (ht.trans (mul_le_mul_of_nonneg_left hrpow (by positivity)))
  have hcancel : (2 : ℝ) ^ r ≤ (decMult r n : ℝ) * (2 : ℝ) ^ (ε * (r : ℝ)) := by
    have hrew : (decMult r n : ℝ) * (n : ℝ) * (2 : ℝ) ^ (ε * (r : ℝ)) =
        ((decMult r n : ℝ) * (2 : ℝ) ^ (ε * (r : ℝ))) * (n : ℝ) := by ring
    rw [hrew] at hcomb
    exact le_of_mul_le_mul_right hcomb hn_pos
  have h2eps_pos : (0 : ℝ) < (2 : ℝ) ^ (ε * (r : ℝ)) := by positivity
  have hdiv : (2 : ℝ) ^ r / (2 : ℝ) ^ (ε * (r : ℝ)) ≤ (decMult r n : ℝ) :=
    (div_le_iff₀ h2eps_pos).mpr hcancel
  have hexp : (2 : ℝ) ^ r / (2 : ℝ) ^ (ε * (r : ℝ)) = (2 : ℝ) ^ ((1 - ε) * (r : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  rwa [hexp] at hdiv

/-! ## 2. Proposition 4: Exact Perron Symmetry `1 - p_0(t) = p_1(t) = 1 / (2^{1+t} ρ)` -/

/-- **Proposition 4 (`prop:perron-symmetry`, Exact Perron Symmetry):** For EVERY real `t`, if `v : Fin 5 → ℝ` is a
positive right eigenvector of `M_t` with eigenvalue `ρ > 0`
(`∀ c, (1 / 2) · 2^(-t) · perronRowSum v t c = ρ · v c`), then:
1. `1 - p_0(t) = p_1(t) = (2^(1 + t) · ρ)⁻¹`,
2. `p_0(t) + p_1(t) = 1`, and
3. the single-step Hellinger affinity on a mismatch between charts `0` and `1` equals `1`. -/
theorem perron_symmetry_p0_p1_eq_one {v : Fin 5 → ℝ} {t ρ : ℝ}
    (hv : ∀ c, 0 < v c) (hρ : 0 < ρ)
    (heig : ∀ c, (1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * perronRowSum v t c = ρ * v c) :
    1 - perronProb v t 0 true = perronProb v t 1 true ∧
    perronProb v t 1 true = ((2 : ℝ) ^ (1 + t) * ρ)⁻¹ ∧
    perronProb v t 0 true + perronProb v t 1 true = 1 ∧
    Real.sqrt (perronProb v t 0 true * (1 - perronProb v t 1 true)) +
      Real.sqrt ((1 - perronProb v t 0 true) * perronProb v t 1 true) = 1 := by
  have h2pow : (2 : ℝ) ^ (1 + t) = 2 * (2 : ℝ) ^ t := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  have hrow_eq : ∀ c : Fin 5, perronRowSum v t c = (2 : ℝ) ^ (1 + t) * ρ * v c := by
    intro c
    have hc := heig c
    have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have h2neg : (2 : ℝ) ^ (-t) = ((2 : ℝ) ^ t)⁻¹ := Real.rpow_neg (by norm_num) t
    rw [h2neg] at hc
    rw [h2pow]
    have hmul := congrArg (fun x => (2 * (2 : ℝ) ^ t) * x) hc
    field_simp [h2t_pos.ne'] at hmul
    linarith
  have hv0_pos : 0 < v 0 := hv 0
  have hv1_pos : 0 < v 1 := hv 1
  have h21t_pos : (0 : ℝ) < (2 : ℝ) ^ (1 + t) := by positivity
  -- Chart 0 has evenChart 0 = 0, so 1 - p_0 = p_0(false) = v 0 / perronRowSum v t 0 = (2^(1+t) ρ)⁻¹.
  have hp0_false : perronProb v t 0 false = ((2 : ℝ) ^ (1 + t) * ρ)⁻¹ := by
    unfold perronProb
    have he0 : evenChart 0 = 0 := rfl
    simp only [Bool.false_eq_true, ↓reduceIte, he0, hrow_eq 0]
    field_simp [hv0_pos.ne', h21t_pos.ne', hρ.ne']
  have h1mp0 : 1 - perronProb v t 0 true = ((2 : ℝ) ^ (1 + t) * ρ)⁻¹ := by
    have hsum0 := perron_prob_sum_one hv t 0
    linarith [hp0_false]
  -- Chart 1 has oddChart 1 = 1 and oddDigit 1 = 1, so p_1 = 1^t * v 1 / perronRowSum v t 1 = (2^(1+t) ρ)⁻¹.
  have hp1_true : perronProb v t 1 true = ((2 : ℝ) ^ (1 + t) * ρ)⁻¹ := by
    unfold perronProb
    have ho1 : oddChart 1 = 1 := rfl
    have hd1 : oddDigit 1 = 1 := rfl
    simp only [↓reduceIte, ho1, hd1, Nat.cast_one, Real.one_rpow, one_mul, hrow_eq 1]
    field_simp [hv1_pos.ne', h21t_pos.ne', hρ.ne']
  have hsymm : 1 - perronProb v t 0 true = perronProb v t 1 true := h1mp0.trans hp1_true.symm
  have hsum01 : perronProb v t 0 true + perronProb v t 1 true = 1 := by linarith
  have hhell :
      Real.sqrt (perronProb v t 0 true * (1 - perronProb v t 1 true)) +
        Real.sqrt ((1 - perronProb v t 0 true) * perronProb v t 1 true) = 1 := by
    have hp0_pos : 0 ≤ perronProb v t 0 true := (perron_prob_pos hv t 0 true).le
    have hp1_pos : 0 ≤ perronProb v t 1 true := (perron_prob_pos hv t 1 true).le
    have h1mp1 : 1 - perronProb v t 1 true = perronProb v t 0 true := by linarith
    rw [h1mp1, hsymm, Real.sqrt_mul_self hp0_pos, Real.sqrt_mul_self hp1_pos, hsum01]
  exact ⟨hsymm, hp1_true, hsum01, hhell⟩

/-! ## 3. Perron Radius, Collatz–Wielandt, 2-Term Hölder Convexity, & `σ₁₀` Three-Point Bracket -/

private lemma perronRadius_set_bddBelow (t : ℝ) :
    BddBelow { R : ℝ | ∃ v : Fin 5 → ℝ, (∀ c, 0 < v c) ∧
      ∀ c, (1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * perronRowSum v t c ≤ R * v c } := by
  refine ⟨0, ?_⟩
  rintro R ⟨v, hv, hR⟩
  have hpos : 0 < (1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * perronRowSum v t 0 := by
    have := perron_rowSum_pos hv t 0
    positivity
  have hv0 := hv 0
  have hle := hR 0
  nlinarith

private lemma perronRadius_set_nonempty (t : ℝ) :
    { R : ℝ | ∃ v : Fin 5 → ℝ, (∀ c, 0 < v c) ∧
      ∀ c, (1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * perronRowSum v t c ≤ R * v c }.Nonempty := by
  let v : Fin 5 → ℝ := fun _ => 1
  have hv : ∀ c, 0 < v c := fun _ => by norm_num
  obtain ⟨cMax, _, hcMax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 5))
      (fun c => (1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * perronRowSum v t c) Finset.univ_nonempty
  refine ⟨(1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * perronRowSum v t cMax, v, hv, fun c => ?_⟩
  simpa [v] using hcMax c (Finset.mem_univ c)

/-- **Collatz–Wielandt Upper Bound:** Any positive test vector `v > 0` with `(M_t v)_c ≤ R · v_c`
certifies `perronRadius t ≤ R`. -/
theorem perronRadius_le_of_vec {t R : ℝ} {v : Fin 5 → ℝ}
    (hv : ∀ c, 0 < v c)
    (hR : ∀ c, (1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * perronRowSum v t c ≤ R * v c) :
    perronRadius t ≤ R :=
  csInf_le (perronRadius_set_bddBelow t) ⟨v, hv, hR⟩

/-- **Collatz–Wielandt Lower Bound:** Any positive test vector `v > 0` with `L · v_c ≤ (M_t v)_c`
certifies `L ≤ perronRadius t`. -/
theorem le_perronRadius_of_vec {t L : ℝ} {v : Fin 5 → ℝ}
    (hv : ∀ c, 0 < v c)
    (hL : ∀ c, L * v c ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * perronRowSum v t c) :
    L ≤ perronRadius t := by
  apply le_csInf (perronRadius_set_nonempty t)
  rintro R ⟨w, hw, hR⟩
  obtain ⟨cMin, _, hcMin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin 5))
      (fun c => w c / v c) Finset.univ_nonempty
  set α : ℝ := w cMin / v cMin
  have hα_pos : 0 < α := div_pos (hw cMin) (hv cMin)
  have hα_le : ∀ c : Fin 5, α * v c ≤ w c := by
    intro c
    have h := hcMin c (Finset.mem_univ c)
    exact (le_div_iff₀ (hv c)).mp h
  have hα_eq : α * v cMin = w cMin := div_mul_cancel₀ (w cMin) (hv cMin).ne'
  have hrow_mono : α * perronRowSum v t cMin ≤ perronRowSum w t cMin := by
    unfold perronRowSum
    have ha_pos : (0 : ℝ) < (oddDigit cMin : ℝ) ^ t :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (oddDigit_pos cMin)) t
    have h1 := hα_le (evenChart cMin)
    have h2 := mul_le_mul_of_nonneg_left (hα_le (oddChart cMin)) ha_pos.le
    linarith
  have hfac_pos : (0 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ (-t) := by positivity
  have hchain : L * w cMin ≤ R * w cMin := by
    calc
      L * w cMin = α * (L * v cMin) := by rw [← hα_eq]; ring
      _ ≤ α * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * perronRowSum v t cMin) :=
          mul_le_mul_of_nonneg_left (hL cMin) hα_pos.le
      _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * (α * perronRowSum v t cMin) := by ring
      _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * perronRowSum w t cMin :=
          mul_le_mul_of_nonneg_left hrow_mono hfac_pos.le
      _ ≤ R * w cMin := hR cMin
  exact le_of_mul_le_mul_right hchain (hw cMin)

theorem perronRadius_pos (t : ℝ) : 0 < perronRadius t := by
  let v : Fin 5 → ℝ := fun _ => 1
  have hv : ∀ c, 0 < v c := fun _ => by norm_num
  obtain ⟨cMin, _, hcMin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin 5))
      (fun c => (1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * perronRowSum v t c) Finset.univ_nonempty
  have hLpos : 0 < (1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * perronRowSum v t cMin := by
    have := perron_rowSum_pos hv t cMin
    positivity
  have hle := le_perronRadius_of_vec hv (L := (1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * perronRowSum v t cMin)
    (fun c => by simpa [v] using hcMin c (Finset.mem_univ c))
  linarith

/-- Any positive right eigenvector `(v, ρ)` of `M_t` has eigenvalue `ρ = perronRadius t`. -/
theorem perronRadius_eq_of_eigenvector {t ρ : ℝ} {v : Fin 5 → ℝ}
    (hv : ∀ c, 0 < v c)
    (heig : ∀ c, (1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * perronRowSum v t c = ρ * v c) :
    perronRadius t = ρ :=
  le_antisymm
    (perronRadius_le_of_vec hv (fun c => (heig c).le))
    (le_perronRadius_of_vec hv (fun c => (heig c).ge))

/-- Self-contained 2-term weighted AM–GM / Young inequality from `Real.log_le_sub_one_of_pos`. -/
private lemma young_two_term {x y w : ℝ} (hx : 0 < x) (hy : 0 < y) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    x ^ (1 - w) * y ^ w ≤ (1 - w) * x + w * y := by
  set S : ℝ := (1 - w) * x + w * y
  have hS_pos : 0 < S := by
    by_cases h : w = 0
    · subst h; dsimp [S]; linarith
    · have hw_pos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm h)
      have h1 : 0 ≤ (1 - w) * x := mul_nonneg (by linarith) hx.le
      have h2 : 0 < w * y := mul_pos hw_pos hy
      dsimp [S]; linarith
  have hlogx : Real.log (x / S) ≤ x / S - 1 := Real.log_le_sub_one_of_pos (div_pos hx hS_pos)
  have hlogy : Real.log (y / S) ≤ y / S - 1 := Real.log_le_sub_one_of_pos (div_pos hy hS_pos)
  have hcomb : (1 - w) * Real.log (x / S) + w * Real.log (y / S) ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left hlogx (by linarith : 0 ≤ 1 - w)
    have h2 := mul_le_mul_of_nonneg_left hlogy hw0
    have hsum : (1 - w) * (x / S - 1) + w * (y / S - 1) = 0 := by
      field_simp [hS_pos.ne']
      dsimp [S]
      ring
    linarith
  have hexp : Real.exp ((1 - w) * Real.log (x / S) + w * Real.log (y / S)) ≤ 1 := by
    calc Real.exp ((1 - w) * Real.log (x / S) + w * Real.log (y / S))
        ≤ Real.exp 0 := Real.exp_le_exp.mpr hcomb
      _ = 1 := Real.exp_zero
  rw [Real.exp_add, mul_comm (1 - w), mul_comm w,
    ← Real.rpow_def_of_pos (div_pos hx hS_pos), ← Real.rpow_def_of_pos (div_pos hy hS_pos),
    Real.div_rpow hx.le hS_pos.le, Real.div_rpow hy.le hS_pos.le] at hexp
  have hScomb : S ^ (1 - w) * S ^ w = S := by
    rw [← Real.rpow_add hS_pos, show (1 - w) + w = 1 by ring, Real.rpow_one]
  have hSprod_pos : 0 < S ^ (1 - w) * S ^ w := by positivity
  have hmul : x ^ (1 - w) * y ^ w / (S ^ (1 - w) * S ^ w) ≤ 1 := by
    simpa [div_mul_div_comm] using hexp
  have hfin := (div_le_one hSprod_pos).mp hmul
  rwa [hScomb] at hfin

/-- 2-term Hölder inequality from `young_two_term`. -/
private lemma holder_two_term {a₁ a₂ b₁ b₂ w : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    a₁ ^ (1 - w) * b₁ ^ w + a₂ ^ (1 - w) * b₂ ^ w ≤
      (a₁ + a₂) ^ (1 - w) * (b₁ + b₂) ^ w := by
  have hA : 0 < a₁ + a₂ := by linarith
  have hB : 0 < b₁ + b₂ := by linarith
  have h1 := young_two_term (div_pos ha₁ hA) (div_pos hb₁ hB) hw0 hw1
  have h2 := young_two_term (div_pos ha₂ hA) (div_pos hb₂ hB) hw0 hw1
  have hsum : (a₁ / (a₁ + a₂)) ^ (1 - w) * (b₁ / (b₁ + b₂)) ^ w +
      (a₂ / (a₁ + a₂)) ^ (1 - w) * (b₂ / (b₁ + b₂)) ^ w ≤ 1 := by
    have hrhs : (1 - w) * (a₁ / (a₁ + a₂)) + w * (b₁ / (b₁ + b₂)) +
        ((1 - w) * (a₂ / (a₁ + a₂)) + w * (b₂ / (b₁ + b₂))) = 1 := by
      field_simp [hA.ne', hB.ne']; ring
    linarith
  have hden_pos : 0 < (a₁ + a₂) ^ (1 - w) * (b₁ + b₂) ^ w := by positivity
  rw [Real.div_rpow ha₁.le hA.le, Real.div_rpow hb₁.le hB.le,
    Real.div_rpow ha₂.le hA.le, Real.div_rpow hb₂.le hB.le,
    div_mul_div_comm, div_mul_div_comm, ← add_div] at hsum
  exact (div_le_one hden_pos).mp hsum

/-- **Log-convexity of `perronRadius`:**
`ρ(M_{(1 - w) t₁ + w t₂}) ≤ ρ(M_{t₁})^{1 - w} · ρ(M_{t₂})^w` for all `t₁, t₂ ∈ ℝ` and `w ∈ [0, 1]`. -/
theorem perronRadius_log_convex {t₁ t₂ w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    perronRadius ((1 - w) * t₁ + w * t₂) ≤ (perronRadius t₁) ^ (1 - w) * (perronRadius t₂) ^ w := by
  have hpair : ∀ R₁ R₂ : ℝ,
      (∃ v₁ : Fin 5 → ℝ, (∀ c, 0 < v₁ c) ∧
        ∀ c, (1 / 2 : ℝ) * (2 : ℝ) ^ (-t₁) * perronRowSum v₁ t₁ c ≤ R₁ * v₁ c) →
      (∃ v₂ : Fin 5 → ℝ, (∀ c, 0 < v₂ c) ∧
        ∀ c, (1 / 2 : ℝ) * (2 : ℝ) ^ (-t₂) * perronRowSum v₂ t₂ c ≤ R₂ * v₂ c) →
      perronRadius ((1 - w) * t₁ + w * t₂) ≤ R₁ ^ (1 - w) * R₂ ^ w := by
    rintro R₁ R₂ ⟨v₁, hv₁, hR₁⟩ ⟨v₂, hv₂, hR₂⟩
    have hR₁_pos : 0 < R₁ := by
      have h0 := hR₁ 0
      have hr0 := perron_rowSum_pos hv₁ t₁ 0
      have hv0 := hv₁ 0
      nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ (-t₁) * perronRowSum v₁ t₁ 0 by positivity]
    have hR₂_pos : 0 < R₂ := by
      have h0 := hR₂ 0
      have hr0 := perron_rowSum_pos hv₂ t₂ 0
      have hv0 := hv₂ 0
      nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ (-t₂) * perronRowSum v₂ t₂ 0 by positivity]
    let v : Fin 5 → ℝ := fun c => (v₁ c) ^ (1 - w) * (v₂ c) ^ w
    have hv : ∀ c, 0 < v c := fun c => mul_pos (Real.rpow_pos_of_pos (hv₁ c) _) (Real.rpow_pos_of_pos (hv₂ c) _)
    apply perronRadius_le_of_vec hv
    intro c
    set a₁ : ℝ := (1 / 2 : ℝ) * (2 : ℝ) ^ (-t₁) * v₁ (evenChart c)
    set a₂ : ℝ := (1 / 2 : ℝ) * (2 : ℝ) ^ (-t₁) * ((oddDigit c : ℝ) ^ t₁ * v₁ (oddChart c))
    set b₁ : ℝ := (1 / 2 : ℝ) * (2 : ℝ) ^ (-t₂) * v₂ (evenChart c)
    set b₂ : ℝ := (1 / 2 : ℝ) * (2 : ℝ) ^ (-t₂) * ((oddDigit c : ℝ) ^ t₂ * v₂ (oddChart c))
    have ha_pos : (0 : ℝ) < (oddDigit c : ℝ) := Nat.cast_pos.mpr (oddDigit_pos c)
    have ha₁ : 0 < a₁ := by dsimp [a₁]; have := hv₁ (evenChart c); positivity
    have ha₂ : 0 < a₂ := by dsimp [a₂]; have := hv₁ (oddChart c); positivity
    have hb₁ : 0 < b₁ := by dsimp [b₁]; have := hv₂ (evenChart c); positivity
    have hb₂ : 0 < b₂ := by dsimp [b₂]; have := hv₂ (oddChart c); positivity
    have hsplit_e :
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-((1 - w) * t₁ + w * t₂)) * v (evenChart c) =
          a₁ ^ (1 - w) * b₁ ^ w := by
      dsimp [a₁, b₁, v]
      rw [Real.mul_rpow (by positivity) (hv₁ _).le, Real.mul_rpow (by positivity) (hv₂ _).le,
        Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hhalf : ((1 / 2 : ℝ) ^ (1 - w)) * ((1 / 2 : ℝ) ^ w) = (1 / 2 : ℝ) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), show 1 - w + w = 1 by ring, Real.rpow_one]
      have h2 : (2 : ℝ) ^ (-t₁ * (1 - w)) * (2 : ℝ) ^ (-t₂ * w) =
          (2 : ℝ) ^ (-((1 - w) * t₁ + w * t₂)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-((1 - w) * t₁ + w * t₂)) *
              (v₁ (evenChart c) ^ (1 - w) * v₂ (evenChart c) ^ w)
          = ((1 / 2 : ℝ) ^ (1 - w) * (1 / 2 : ℝ) ^ w) *
              ((2 : ℝ) ^ (-t₁ * (1 - w)) * (2 : ℝ) ^ (-t₂ * w)) *
              (v₁ (evenChart c) ^ (1 - w) * v₂ (evenChart c) ^ w) := by rw [hhalf, h2]
        _ = _ := by ring
    have hsplit_o :
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-((1 - w) * t₁ + w * t₂)) *
            ((oddDigit c : ℝ) ^ ((1 - w) * t₁ + w * t₂) * v (oddChart c)) =
          a₂ ^ (1 - w) * b₂ ^ w := by
      dsimp [a₂, b₂, v]
      have h2t1 : (0 : ℝ) ≤ (2 : ℝ) ^ (-t₁) := (Real.rpow_pos_of_pos (by norm_num) (-t₁)).le
      have h2t2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-t₂) := (Real.rpow_pos_of_pos (by norm_num) (-t₂)).le
      have hdt1 : (0 : ℝ) ≤ (oddDigit c : ℝ) ^ t₁ := (Real.rpow_pos_of_pos ha_pos t₁).le
      have hdt2 : (0 : ℝ) ≤ (oddDigit c : ℝ) ^ t₂ := (Real.rpow_pos_of_pos ha_pos t₂).le
      rw [Real.mul_rpow (mul_nonneg (by norm_num) h2t1) (mul_nonneg hdt1 (hv₁ _).le),
        Real.mul_rpow (mul_nonneg (by norm_num) h2t2) (mul_nonneg hdt2 (hv₂ _).le),
        Real.mul_rpow (by norm_num) h2t1, Real.mul_rpow (by norm_num) h2t2,
        Real.mul_rpow hdt1 (hv₁ _).le, Real.mul_rpow hdt2 (hv₂ _).le,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul ha_pos.le, ← Real.rpow_mul ha_pos.le]
      have hhalf : ((1 / 2 : ℝ) ^ (1 - w)) * ((1 / 2 : ℝ) ^ w) = (1 / 2 : ℝ) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), show 1 - w + w = 1 by ring, Real.rpow_one]
      have h2 : (2 : ℝ) ^ (-t₁ * (1 - w)) * (2 : ℝ) ^ (-t₂ * w) =
          (2 : ℝ) ^ (-((1 - w) * t₁ + w * t₂)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      have hd : (oddDigit c : ℝ) ^ (t₁ * (1 - w)) * (oddDigit c : ℝ) ^ (t₂ * w) =
          (oddDigit c : ℝ) ^ ((1 - w) * t₁ + w * t₂) := by
        rw [← Real.rpow_add ha_pos]; congr 1; ring
      calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-((1 - w) * t₁ + w * t₂)) *
              ((oddDigit c : ℝ) ^ ((1 - w) * t₁ + w * t₂) *
                (v₁ (oddChart c) ^ (1 - w) * v₂ (oddChart c) ^ w))
          = ((1 / 2 : ℝ) ^ (1 - w) * (1 / 2 : ℝ) ^ w) *
              ((2 : ℝ) ^ (-t₁ * (1 - w)) * (2 : ℝ) ^ (-t₂ * w)) *
              (((oddDigit c : ℝ) ^ (t₁ * (1 - w)) * (oddDigit c : ℝ) ^ (t₂ * w)) *
                (v₁ (oddChart c) ^ (1 - w) * v₂ (oddChart c) ^ w)) := by rw [hhalf, h2, hd]
        _ = _ := by ring
    have hlhs : (1 / 2 : ℝ) * (2 : ℝ) ^ (-((1 - w) * t₁ + w * t₂)) *
        perronRowSum v ((1 - w) * t₁ + w * t₂) c = a₁ ^ (1 - w) * b₁ ^ w + a₂ ^ (1 - w) * b₂ ^ w := by
      unfold perronRowSum
      rw [mul_add, hsplit_e, hsplit_o]
    have ha_sum : a₁ + a₂ ≤ R₁ * v₁ c := by
      have : a₁ + a₂ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-t₁) * perronRowSum v₁ t₁ c := by
        dsimp [a₁, a₂]; unfold perronRowSum; ring
      rw [this]; exact hR₁ c
    have hb_sum : b₁ + b₂ ≤ R₂ * v₂ c := by
      have : b₁ + b₂ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-t₂) * perronRowSum v₂ t₂ c := by
        dsimp [b₁, b₂]; unfold perronRowSum; ring
      rw [this]; exact hR₂ c
    calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-((1 - w) * t₁ + w * t₂)) *
            perronRowSum v ((1 - w) * t₁ + w * t₂) c
        = a₁ ^ (1 - w) * b₁ ^ w + a₂ ^ (1 - w) * b₂ ^ w := hlhs
      _ ≤ (a₁ + a₂) ^ (1 - w) * (b₁ + b₂) ^ w := holder_two_term ha₁ ha₂ hb₁ hb₂ hw0 hw1
      _ ≤ (R₁ * v₁ c) ^ (1 - w) * (R₂ * v₂ c) ^ w :=
          mul_le_mul (Real.rpow_le_rpow (by linarith) ha_sum (by linarith))
            (Real.rpow_le_rpow (by linarith) hb_sum hw0)
            (Real.rpow_nonneg (by linarith) _)
            (Real.rpow_nonneg (mul_nonneg hR₁_pos.le (hv₁ c).le) _)
      _ = R₁ ^ (1 - w) * R₂ ^ w * v c := by
          dsimp [v]
          rw [Real.mul_rpow hR₁_pos.le (hv₁ c).le, Real.mul_rpow hR₂_pos.le (hv₂ c).le]
          ring
  -- Pass from feasible pairs (R₁, R₂) to their infima perronRadius t₁, perronRadius t₂.
  have hr1_pos := perronRadius_pos t₁
  have hr2_pos := perronRadius_pos t₂
  by_contra hlt
  push Not at hlt
  -- Pick ε > 0 small enough that (ρ₁ + ε)^(1 - w) * (ρ₂ + ε)^w < ρ((1-w)t₁ + w t₂).
  set M : ℝ := perronRadius ((1 - w) * t₁ + w * t₂)
  set P : ℝ := (perronRadius t₁) ^ (1 - w) * (perronRadius t₂) ^ w
  have hP_pos : 0 < P := mul_pos (Real.rpow_pos_of_pos hr1_pos _) (Real.rpow_pos_of_pos hr2_pos _)
  set α : ℝ := (M + P) / (2 * P)
  have hα_gt1 : 1 < α := by
    dsimp [α]; rw [one_lt_div (by linarith)]; linarith
  have hα_lt : α * P < M := by
    dsimp [α]; field_simp [hP_pos.ne']; linarith
  have hlt1 : perronRadius t₁ < α * perronRadius t₁ := by nlinarith
  have hlt2 : perronRadius t₂ < α * perronRadius t₂ := by nlinarith
  obtain ⟨R₁, hR₁_mem, hR₁_lt⟩ := exists_lt_of_csInf_lt (perronRadius_set_nonempty t₁) hlt1
  obtain ⟨R₂, hR₂_mem, hR₂_lt⟩ := exists_lt_of_csInf_lt (perronRadius_set_nonempty t₂) hlt2
  have hM_le := hpair R₁ R₂ hR₁_mem hR₂_mem
  have hR₁_nonneg : 0 ≤ R₁ := (perronRadius_pos t₁).le.trans (csInf_le (perronRadius_set_bddBelow t₁) hR₁_mem)
  have hR₂_nonneg : 0 ≤ R₂ := (perronRadius_pos t₂).le.trans (csInf_le (perronRadius_set_bddBelow t₂) hR₂_mem)
  have hbound : R₁ ^ (1 - w) * R₂ ^ w ≤ α * P := by
    calc R₁ ^ (1 - w) * R₂ ^ w
        ≤ (α * perronRadius t₁) ^ (1 - w) * (α * perronRadius t₂) ^ w :=
          mul_le_mul (Real.rpow_le_rpow hR₁_nonneg hR₁_lt.le (by linarith))
            (Real.rpow_le_rpow hR₂_nonneg hR₂_lt.le hw0) (by positivity) (by positivity)
      _ = (α ^ (1 - w) * α ^ w) * P := by
          dsimp [P]
          rw [Real.mul_rpow (by linarith) hr1_pos.le, Real.mul_rpow (by linarith) hr2_pos.le]
          ring
      _ = α * P := by
          rw [← Real.rpow_add (by linarith : 0 < α), show 1 - w + w = 1 by ring, Real.rpow_one]
  linarith

/-- **Convexity of `perronRadius`:**
`ρ(M_{(1 - w) t₁ + w t₂}) ≤ (1 - w) ρ(M_{t₁}) + w ρ(M_{t₂})` for all `t₁, t₂ ∈ ℝ` and `w ∈ [0, 1]`. -/
theorem perronRadius_convex {t₁ t₂ w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    perronRadius ((1 - w) * t₁ + w * t₂) ≤ (1 - w) * perronRadius t₁ + w * perronRadius t₂ :=
  (perronRadius_log_convex hw0 hw1).trans
    (young_two_term (perronRadius_pos t₁) (perronRadius_pos t₂) hw0 hw1)

/-- Three-point convexity lower bound: if `a < b < c` and `f` is convex with `f a ∈ [L₁, U₁]`,
`f b ∈ [L₂, U₂]`, `f c ∈ [L₃, U₃]`, and `U₂ < min L₁ L₃`, then for EVERY `t ∈ ℝ`,
`f t ≥ L₂ - max ((b - a) / (c - b) * (U₃ - L₂)) ((c - b) / (b - a) * (U₁ - L₂))`. -/
private lemma convex_three_point_lower {f : ℝ → ℝ}
    (hconv : ∀ t₁ t₂ w : ℝ, 0 ≤ w → w ≤ 1 → f ((1 - w) * t₁ + w * t₂) ≤ (1 - w) * f t₁ + w * f t₂)
    {a b c L₁ U₁ L₂ U₂ L₃ U₃ : ℝ} (hab : a < b) (hbc : b < c)
    (haL : L₁ ≤ f a) (haU : f a ≤ U₁)
    (hbL : L₂ ≤ f b) (hbU : f b ≤ U₂)
    (hcL : L₃ ≤ f c) (hcU : f c ≤ U₃)
    (hU2_L1 : U₂ < L₁) (hU2_L3 : U₂ < L₃) :
    ∀ t : ℝ, L₂ - max ((b - a) / (c - b) * (U₃ - L₂)) ((c - b) / (b - a) * (U₁ - L₂)) ≤ f t := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcb : 0 < c - b := sub_pos.mpr hbc
  intro t
  by_cases htb : t ≤ b
  · by_cases hta : t ≤ a
    · -- t ≤ a < b: express a = (1 - w) * t + w * b with w = (a - t) / (b - t) ∈ [0, 1].
      have hbt : 0 < b - t := by linarith
      set w : ℝ := (a - t) / (b - t)
      have hw0 : 0 ≤ w := div_nonneg (by linarith) hbt.le
      have hw1 : w ≤ 1 := (div_le_one hbt).mpr (by linarith)
      have hcomb : (1 - w) * t + w * b = a := by dsimp [w]; field_simp [hbt.ne']; ring
      have hcv := hconv t b w hw0 hw1
      rw [hcomb] at hcv
      -- Since f b ≤ U₂ < L₁ ≤ f a ≤ (1 - w) f t + w f b, we get f t ≥ f a > U₂ ≥ L₂!
      have h1mw : 0 < 1 - w := by dsimp [w]; rw [sub_pos, div_lt_one hbt]; linarith
      have hfa_gt : f b < f a := by linarith
      have hft_gt : f b ≤ f t := by nlinarith
      have hmax_nn : 0 ≤ max ((b - a) / (c - b) * (U₃ - L₂)) ((c - b) / (b - a) * (U₁ - L₂)) := by
        have hU3_L2 : 0 ≤ U₃ - L₂ := by linarith
        exact le_trans (mul_nonneg (div_nonneg hba.le hcb.le) hU3_L2) (le_max_left _ _)
      linarith
    · -- a < t ≤ b: express b = (1 - w) * t + w * c with w = (b - t) / (c - t) ∈ [0, 1].
      have hct : 0 < c - t := by linarith
      set w : ℝ := (b - t) / (c - t)
      have hw0 : 0 ≤ w := div_nonneg (by linarith) hct.le
      have hw1 : w ≤ 1 := (div_le_one hct).mpr (by linarith)
      have hcomb : (1 - w) * t + w * c = b := by dsimp [w]; field_simp [hct.ne']; ring
      have hcv := hconv t c w hw0 hw1
      rw [hcomb] at hcv
      have h1mw : 1 - w = (c - b) / (c - t) := by dsimp [w]; field_simp [hct.ne']; ring
      have hmul : (c - b) * f t + (b - t) * f c ≥ (c - t) * f b := by
        have h1 := mul_le_mul_of_nonneg_left hcv hct.le
        rw [h1mw] at h1
        have heq : (c - t) * ((c - b) / (c - t) * f t + w * f c) =
            (c - b) * f t + (b - t) * f c := by dsimp [w]; field_simp [hct.ne']
        linarith
      have hbt_le : b - t ≤ b - a := by linarith
      have hU3_L2 : 0 ≤ U₃ - L₂ := by linarith
      have hstep : (c - b) * (L₂ - f t) ≤ (b - a) * (U₃ - L₂) := by
        have h1 : (c - b) * (L₂ - f t) ≤ (b - t) * (f c - L₂) := by nlinarith
        have h2 : (b - t) * (f c - L₂) ≤ (b - a) * (U₃ - L₂) :=
          mul_le_mul hbt_le (by linarith) (by linarith) hba.le
        linarith
      have hdiv : L₂ - f t ≤ (b - a) / (c - b) * (U₃ - L₂) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hcb]; linarith
      have hmax := le_max_left ((b - a) / (c - b) * (U₃ - L₂)) ((c - b) / (b - a) * (U₁ - L₂))
      linarith
  · -- b < t
    by_cases htc : t ≤ c
    · -- b < t ≤ c: express b = (1 - w) * a + w * t with w = (b - a) / (t - a) ∈ [0, 1].
      have hta : 0 < t - a := by linarith
      set w : ℝ := (b - a) / (t - a)
      have hw0 : 0 ≤ w := div_nonneg hba.le hta.le
      have hw1 : w ≤ 1 := (div_le_one hta).mpr (by linarith)
      have hcomb : (1 - w) * a + w * t = b := by dsimp [w]; field_simp [hta.ne']; ring
      have hcv := hconv a t w hw0 hw1
      rw [hcomb] at hcv
      have h1mw : 1 - w = (t - b) / (t - a) := by dsimp [w]; field_simp [hta.ne']; ring
      have hmul : (t - b) * f a + (b - a) * f t ≥ (t - a) * f b := by
        have h1 := mul_le_mul_of_nonneg_left hcv hta.le
        rw [h1mw] at h1
        have heq : (t - a) * ((t - b) / (t - a) * f a + w * f t) =
            (t - b) * f a + (b - a) * f t := by dsimp [w]; field_simp [hta.ne']
        linarith
      have htb_le : t - b ≤ c - b := by linarith
      have hU1_L2 : 0 ≤ U₁ - L₂ := by linarith
      have hstep : (b - a) * (L₂ - f t) ≤ (c - b) * (U₁ - L₂) := by
        have h1 : (b - a) * (L₂ - f t) ≤ (t - b) * (f a - L₂) := by nlinarith
        have h2 : (t - b) * (f a - L₂) ≤ (c - b) * (U₁ - L₂) :=
          mul_le_mul htb_le (by linarith) (by linarith) hcb.le
        linarith
      have hdiv : L₂ - f t ≤ (c - b) / (b - a) * (U₁ - L₂) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hba]; linarith
      have hmax := le_max_right ((b - a) / (c - b) * (U₃ - L₂)) ((c - b) / (b - a) * (U₁ - L₂))
      linarith
    · -- c < t: express c = (1 - w) * b + w * t with w = (c - b) / (t - b) ∈ [0, 1].
      have htb : 0 < t - b := by linarith
      set w : ℝ := (c - b) / (t - b)
      have hw0 : 0 ≤ w := div_nonneg hcb.le htb.le
      have hw1 : w ≤ 1 := (div_le_one htb).mpr (by linarith)
      have hcomb : (1 - w) * b + w * t = c := by dsimp [w]; field_simp [htb.ne']; ring
      have hcv := hconv b t w hw0 hw1
      rw [hcomb] at hcv
      have hw_pos : 0 < w := div_pos hcb htb
      have hft_gt : f b ≤ f t := by nlinarith
      have hmax_nn : 0 ≤ max ((b - a) / (c - b) * (U₃ - L₂)) ((c - b) / (b - a) * (U₁ - L₂)) := by
        have hU3_L2 : 0 ≤ U₃ - L₂ := by linarith
        exact le_trans (mul_nonneg (div_nonneg hba.le hcb.le) hU3_L2) (le_max_left _ _)
      linarith

/-! ### 3.1. 23-Digit Prime Logarithms via Unimodular 5-Term `atanh` Basis -/

/-- 23-digit enclosures for `Real.log 2`, `Real.log 3`, `Real.log 5`, `Real.log 7`
derived from `dec_log_atanh5_bounds` on the four tiny ratios `126/125, 225/224, 2401/2400, 245/243`. -/
theorem prime_logs_23d :
    ((69314718055994530941723 : ℝ) / 10 ^ 23 < Real.log 2 ∧
     Real.log 2 < (69314718055994530941724 : ℝ) / 10 ^ 23) ∧
    ((109861228866810969139524 : ℝ) / 10 ^ 23 < Real.log 3 ∧
     Real.log 3 < (109861228866810969139525 : ℝ) / 10 ^ 23) ∧
    ((160943791243410037460075 : ℝ) / 10 ^ 23 < Real.log 5 ∧
     Real.log 5 < (160943791243410037460076 : ℝ) / 10 ^ 23) ∧
    ((194591014905531330510535 : ℝ) / 10 ^ 23 < Real.log 7 ∧
     Real.log 7 < (194591014905531330510536 : ℝ) / 10 ^ 23) := by
  have hr1_lo := dec_log_gt_of_nat (a := 126) (b := 125)
    (num := 796816964917687351079733) (den := 10 ^ 26)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have hr1_hi := dec_log_lt_of_nat (a := 126) (b := 125)
    (num := 796816964917687351079734) (den := 10 ^ 26)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have hr2_lo := dec_log_gt_of_nat (a := 225) (b := 224)
    (num := 445435034938027980049578) (den := 10 ^ 26)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have hr2_hi := dec_log_lt_of_nat (a := 225) (b := 224)
    (num := 445435034938027980049579) (den := 10 ^ 26)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have hr3_lo := dec_log_gt_of_nat (a := 2401) (b := 2400)
    (num := 41657988521623273848646) (den := 10 ^ 26)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have hr3_hi := dec_log_lt_of_nat (a := 2401) (b := 2400)
    (num := 41657988521623273848647) (den := 10 ^ 26)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have hr4_lo := dec_log_gt_of_nat (a := 245) (b := 243)
    (num := 819676720417852783523863) (den := 10 ^ 26)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have hr4_hi := dec_log_lt_of_nat (a := 245) (b := 243)
    (num := 819676720417852783523864) (den := 10 ^ 26)
    (by decide) (by decide) (by decide) (by decide +kernel)
  have heq1 : Real.log ((126 : ℝ) / 125) =
      Real.log 2 + 2 * Real.log 3 - 3 * Real.log 5 + Real.log 7 := by
    have h126 : (126 : ℝ) = 2 * (3 : ℝ) ^ (2 : ℕ) * 7 := by norm_num
    have h125 : (125 : ℝ) = (5 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h126, h125,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have heq2 : Real.log ((225 : ℝ) / 224) =
      -5 * Real.log 2 + 2 * Real.log 3 + 2 * Real.log 5 - Real.log 7 := by
    have h225 : (225 : ℝ) = (3 : ℝ) ^ (2 : ℕ) * (5 : ℝ) ^ (2 : ℕ) := by norm_num
    have h224 : (224 : ℝ) = (2 : ℝ) ^ (5 : ℕ) * 7 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h225, h224,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have heq3 : Real.log ((2401 : ℝ) / 2400) =
      -5 * Real.log 2 - Real.log 3 - 2 * Real.log 5 + 4 * Real.log 7 := by
    have h2401 : (2401 : ℝ) = (7 : ℝ) ^ (4 : ℕ) := by norm_num
    have h2400 : (2400 : ℝ) = (2 : ℝ) ^ (5 : ℕ) * 3 * (5 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h2401, h2400,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have heq4 : Real.log ((245 : ℝ) / 243) =
      -5 * Real.log 3 + Real.log 5 + 2 * Real.log 7 := by
    have h245 : (245 : ℝ) = 5 * (7 : ℝ) ^ (2 : ℕ) := by norm_num
    have h243 : (243 : ℝ) = (3 : ℝ) ^ (5 : ℕ) := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h245, h243,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; ring
  push_cast at hr1_lo hr1_hi hr2_lo hr2_hi hr3_lo hr3_hi hr4_lo hr4_hi
  rw [heq1] at hr1_lo hr1_hi
  rw [heq2] at hr2_lo hr2_hi
  rw [heq3] at hr3_lo hr3_hi
  rw [heq4] at hr4_lo hr4_hi
  norm_num at hr1_lo hr1_hi hr2_lo hr2_hi hr3_lo hr3_hi hr4_lo hr4_hi ⊢
  refine ⟨⟨by linarith only [hr1_lo, hr2_lo, hr3_hi, hr4_lo],
           by linarith only [hr1_hi, hr2_hi, hr3_lo, hr4_hi]⟩,
          ⟨by linarith only [hr1_lo, hr2_lo, hr3_hi, hr4_lo],
           by linarith only [hr1_hi, hr2_hi, hr3_lo, hr4_hi]⟩,
          ⟨by linarith only [hr1_lo, hr2_lo, hr3_hi, hr4_lo],
           by linarith only [hr1_hi, hr2_hi, hr3_lo, hr4_hi]⟩,
          ⟨by linarith only [hr1_lo, hr2_lo, hr3_hi, hr4_lo],
           by linarith only [hr1_hi, hr2_hi, hr3_lo, hr4_hi]⟩⟩

/-! ### 3.2. Pure-Calculus 15-Term Taylor `Real.exp` Enclosure on `[0, 1]` -/

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have hln3 : (1 : ℝ) < Real.log 3 := by
    have := prime_logs_23d.2.1.1
    norm_num at this
    linarith
  have := Real.exp_lt_exp.mpr hln3
  rwa [Real.exp_log (by norm_num : (0 : ℝ) < 3)] at this

/-- Exact MVT Taylor bounds for `Real.exp y` on `[0, 1]`:
`∑_{k=0}^{n-1} y^k / k! ≤ exp y ≤ (∑_{k=0}^{n-1} y^k / k!) + 3 · y^n / n!`. -/
private lemma exp_taylor_bounds (n : ℕ) :
    ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      (∑ k ∈ Finset.range n, y ^ k / (Nat.factorial k : ℝ)) ≤ Real.exp y ∧
      Real.exp y ≤ (∑ k ∈ Finset.range n, y ^ k / (Nat.factorial k : ℝ)) +
        3 * y ^ n / (Nat.factorial n : ℝ) := by
  induction n with
  | zero =>
      intro y hy0 hy1
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, Nat.factorial_zero,
        Nat.cast_one, mul_one, div_one, zero_add]
      refine ⟨(Real.exp_pos y).le, ?_⟩
      exact (Real.exp_le_exp.mpr hy1).trans exp_one_lt_three.le
  | succ n ih =>
      intro y hy0 hy1
      let P : ℕ → ℝ → ℝ := fun m x => ∑ k ∈ Finset.range m, x ^ k / (Nat.factorial k : ℝ)
      have hderiv_P : ∀ (m : ℕ) (x : ℝ), HasDerivAt (P (m + 1)) (P m x) x := by
        intro m x
        induction m with
        | zero =>
            have heq : P 1 = fun _ => (1 : ℝ) := by funext z; simp [P]
            have h0 : P 0 x = 0 := by simp [P]
            rw [heq, h0]
            exact hasDerivAt_const x (1 : ℝ)
        | succ m ihm =>
            have hstep : P (m + 2) = fun z => P (m + 1) z + z ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
              funext z; simp [P, Finset.sum_range_succ]
            have hterm : HasDerivAt (fun z : ℝ => z ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))
                (x ^ m / (Nat.factorial m : ℝ)) x := by
              have hd := (hasDerivAt_pow (m + 1) x).div_const (Nat.factorial (m + 1) : ℝ)
              rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hd
              have hfac : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
                rw [Nat.factorial_succ]; push_cast; ring
              have hne1 : (m : ℝ) + 1 ≠ 0 := by positivity
              have hne2 : (Nat.factorial m : ℝ) ≠ 0 := by positivity
              have halg : ((m : ℝ) + 1) * x ^ m / (Nat.factorial (m + 1) : ℝ) =
                  x ^ m / (Nat.factorial m : ℝ) := by
                rw [hfac]; field_simp [hne1, hne2]
              rw [halg] at hd
              exact hd
            have hval : P (m + 1) x = P m x + x ^ m / (Nat.factorial m : ℝ) := by
              simp [P, Finset.sum_range_succ]
            rw [hstep, hval]
            exact ihm.add hterm
      let R : ℝ → ℝ := fun x => Real.exp x - P (n + 1) x
      have hR0 : R 0 = 0 := by
        have hP0 : P (n + 1) 0 = 1 := by
          dsimp [P]
          rw [Finset.sum_range_succ']
          simp
        simp [R, hP0]
      have hR_deriv : ∀ x : ℝ, HasDerivAt R (Real.exp x - P n x) x :=
        fun x => (Real.hasDerivAt_exp x).sub (hderiv_P n x)
      have hR_mono : MonotoneOn R (Set.Icc 0 y) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
        · exact fun x _ => (hR_deriv x).continuousAt.continuousWithinAt
        · exact fun x _ => (hR_deriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          have hmem := interior_subset hx
          rw [(hR_deriv x).deriv]
          have hlo := (ih x hmem.1 (hmem.2.trans hy1)).1
          dsimp [P] at hlo ⊢
          linarith
      have hlo : P (n + 1) y ≤ Real.exp y := by
        have := hR_mono (Set.left_mem_Icc.mpr hy0) (Set.right_mem_Icc.mpr hy0) hy0
        rw [hR0] at this; dsimp [R] at this; linarith
      let G : ℝ → ℝ := fun x => 3 * x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) - R x
      have hG0 : G 0 = 0 := by simp [G, hR0]
      have hG_deriv : ∀ x : ℝ,
          HasDerivAt G (3 * x ^ n / (Nat.factorial n : ℝ) - (Real.exp x - P n x)) x := by
        intro x
        have h1 : HasDerivAt (fun z : ℝ => 3 * z ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
            (3 * x ^ n / (Nat.factorial n : ℝ)) x := by
          have hd := ((hasDerivAt_pow (n + 1) x).const_mul 3).div_const (Nat.factorial (n + 1) : ℝ)
          rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hd
          have hfac : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          have hne1 : (n : ℝ) + 1 ≠ 0 := by positivity
          have hne2 : (Nat.factorial n : ℝ) ≠ 0 := by positivity
          have halg : 3 * (((n : ℝ) + 1) * x ^ n) / (Nat.factorial (n + 1) : ℝ) =
              3 * x ^ n / (Nat.factorial n : ℝ) := by
            rw [hfac]; field_simp [hne1, hne2]
          rw [halg] at hd
          exact hd
        exact h1.sub (hR_deriv x)
      have hG_mono : MonotoneOn G (Set.Icc 0 y) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
        · exact fun x _ => (hG_deriv x).continuousAt.continuousWithinAt
        · exact fun x _ => (hG_deriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          have hmem := interior_subset hx
          rw [(hG_deriv x).deriv]
          have hhi := (ih x hmem.1 (hmem.2.trans hy1)).2
          dsimp [P] at hhi ⊢
          linarith
      have hhi : Real.exp y ≤ P (n + 1) y + 3 * y ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
        have := hG_mono (Set.left_mem_Icc.mpr hy0) (Set.right_mem_Icc.mpr hy0) hy0
        rw [hG0] at this; dsimp [G, R] at this; linarith
      exact ⟨hlo, hhi⟩

private def exp15SumNat (u d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => exp15SumNat u d n + (Nat.factorial 14 / Nat.factorial n) * u ^ n * d ^ (14 - n)

private def exp15LoNum (u d : ℕ) : ℕ := exp15SumNat u d 15
private def exp15LoDen (d : ℕ) : ℕ := Nat.factorial 14 * d ^ 14
private def exp15HiNum (u d : ℕ) : ℕ := 15 * d * exp15LoNum u d + 3 * u ^ 15
private def exp15HiDen (d : ℕ) : ℕ := Nat.factorial 15 * d ^ 15

private lemma exp15SumNat_pos (u d : ℕ) (hd : 0 < d) :
    ∀ n : ℕ, 0 < n → 0 < exp15SumNat u d n
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, _ => by
      change 0 < 0 + (Nat.factorial 14 / Nat.factorial 0) * u ^ 0 * d ^ (14 - 0)
      have h14 : 0 < Nat.factorial 14 / Nat.factorial 0 := by decide
      have hd14 : 0 < d ^ 14 := Nat.pow_pos hd
      simp only [Nat.zero_add, pow_zero, mul_one, Nat.sub_zero]
      exact Nat.mul_pos h14 hd14
  | n + 2, _ => by
      have ih := exp15SumNat_pos u d hd (n + 1) (Nat.succ_pos n)
      rw [show exp15SumNat u d (n + 2) =
        exp15SumNat u d (n + 1) + (Nat.factorial 14 / Nat.factorial (n + 1)) * u ^ (n + 1) * d ^ (14 - (n + 1)) from rfl]
      omega

private lemma exp15SumNat_eq_finset (u d : ℕ) (hd : 0 < d) :
    ∀ n ≤ 15,
      (exp15SumNat u d n : ℝ) / ((Nat.factorial 14 : ℝ) * (d : ℝ) ^ 14) =
        ∑ k ∈ Finset.range n, ((u : ℝ) / (d : ℝ)) ^ k / (Nat.factorial k : ℝ) := by
  have hdr : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  intro n
  induction n with
  | zero => intro _; simp [exp15SumNat]
  | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ← ih (by omega)]
      rw [show exp15SumNat u d (n + 1) =
        exp15SumNat u d n + (Nat.factorial 14 / Nat.factorial n) * u ^ n * d ^ (14 - n) from rfl]
      push_cast
      rw [add_div]
      congr 1
      have hdvd : Nat.factorial n ∣ Nat.factorial 14 := Nat.factorial_dvd_factorial (by omega)
      have hfac_cast : ((Nat.factorial 14 / Nat.factorial n : ℕ) : ℝ) =
          (Nat.factorial 14 : ℝ) / (Nat.factorial n : ℝ) := by
        rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
      have hpow_d : (d : ℝ) ^ (14 - n) * (d : ℝ) ^ n = (d : ℝ) ^ 14 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hfac_cast, div_pow]
      have hne_f14 : (Nat.factorial 14 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 14)
      have hne_fn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hne_dn : (d : ℝ) ^ n ≠ 0 := pow_ne_zero n hdr.ne'
      rw [← hpow_d]
      field_simp [hne_f14, hne_fn, hne_dn]

private lemma exp15_nat_bounds {u d : ℕ} (hd : 0 < d) (hud : u ≤ d) :
    (exp15LoNum u d : ℝ) / (exp15LoDen d : ℝ) ≤ Real.exp ((u : ℝ) / (d : ℝ)) ∧
    Real.exp ((u : ℝ) / (d : ℝ)) ≤ (exp15HiNum u d : ℝ) / (exp15HiDen d : ℝ) := by
  have hdr : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hy0 : 0 ≤ (u : ℝ) / (d : ℝ) := div_nonneg (Nat.cast_nonneg u) hdr.le
  have hy1 : (u : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hdr).mpr (by exact_mod_cast hud)
  have htb := exp_taylor_bounds 15 ((u : ℝ) / (d : ℝ)) hy0 hy1
  have hsum := exp15SumNat_eq_finset u d hd 15 le_rfl
  refine ⟨?_, ?_⟩
  · unfold exp15LoNum exp15LoDen
    push_cast
    rw [hsum]
    exact htb.1
  · unfold exp15HiNum exp15HiDen
    have hfac15 : (Nat.factorial 15 : ℝ) = 15 * (Nat.factorial 14 : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpow15 : (d : ℝ) ^ 15 = (d : ℝ) * (d : ℝ) ^ 14 := by rw [pow_succ']
    have heq : ((15 * d * exp15LoNum u d + 3 * u ^ 15 : ℕ) : ℝ) /
        ((Nat.factorial 15 * d ^ 15 : ℕ) : ℝ) =
        (exp15SumNat u d 15 : ℝ) / ((Nat.factorial 14 : ℝ) * (d : ℝ) ^ 14) +
          3 * ((u : ℝ) / (d : ℝ)) ^ 15 / (Nat.factorial 15 : ℝ) := by
      push_cast
      unfold exp15LoNum
      rw [hfac15, hpow15, div_pow]
      have hne_f14 : (Nat.factorial 14 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 14)
      have hne_d : (d : ℝ) ≠ 0 := hdr.ne'
      have hne_d14 : (d : ℝ) ^ 14 ≠ 0 := pow_ne_zero 14 hdr.ne'
      field_simp [hne_f14, hne_d, hne_d14]
    rw [heq, hsum]
    exact htb.2

/-- Soundness helper: `rpow (d / 2) (p / q)` enclosed on `10^20` grid via `exp15` (`d ∈ {3,5,7,9}`). -/
private lemma rpow_half_bounds_gt1 {d p q ylo yhi fl cl : ℕ}
    (hd : 2 < d)
    (hylo_le : (ylo : ℝ) / 10 ^ 21 ≤ ((p : ℝ) / (q : ℝ)) * (Real.log (d : ℝ) - Real.log 2))
    (hyhi_ge : ((p : ℝ) / (q : ℝ)) * (Real.log (d : ℝ) - Real.log 2) ≤ (yhi : ℝ) / 10 ^ 21)
    (hylo_small : ylo ≤ 10 ^ 21) (hyhi_small : yhi ≤ 10 ^ 21)
    (hfl_nat : fl * exp15LoDen (10 ^ 21) ≤ 10 ^ 20 * exp15LoNum ylo (10 ^ 21))
    (hcl_nat : 10 ^ 20 * exp15HiNum yhi (10 ^ 21) ≤ cl * exp15HiDen (10 ^ 21)) :
    (fl : ℝ) / 10 ^ 20 ≤ ((d : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ)) ∧
    ((d : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ)) ≤ (cl : ℝ) / 10 ^ 20 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hrpow_eq : ((d : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ)) =
      Real.exp (((p : ℝ) / (q : ℝ)) * (Real.log (d : ℝ) - Real.log 2)) := by
    rw [Real.rpow_def_of_pos (div_pos hd_pos (by norm_num)),
      Real.log_div hd_pos.ne' (by norm_num), mul_comm]
  rw [hrpow_eq]
  have h10 : ((10 ^ 21 : ℕ) : ℝ) = (10 : ℝ) ^ 21 := by norm_num
  have h1 := (exp15_nat_bounds (by positivity : 0 < 10 ^ 21) hylo_small).1
  have h2 := (exp15_nat_bounds (by positivity : 0 < 10 ^ 21) hyhi_small).2
  rw [h10] at h1 h2
  have hlo_den_pos : (0 : ℝ) < (exp15LoDen (10 ^ 21) : ℝ) := by unfold exp15LoDen; positivity
  have hhi_den_pos : (0 : ℝ) < (exp15HiDen (10 ^ 21) : ℝ) := by unfold exp15HiDen; positivity
  refine ⟨?_, ?_⟩
  · have hfl_r : (fl : ℝ) / 10 ^ 20 ≤ (exp15LoNum ylo (10 ^ 21) : ℝ) / (exp15LoDen (10 ^ 21) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hlo_den_pos, mul_comm (exp15LoNum ylo (10 ^ 21) : ℝ)]
      exact_mod_cast hfl_nat
    exact hfl_r.trans (h1.trans (Real.exp_le_exp.mpr hylo_le))
  · have hcl_r : (exp15HiNum yhi (10 ^ 21) : ℝ) / (exp15HiDen (10 ^ 21) : ℝ) ≤ (cl : ℝ) / 10 ^ 20 := by
      rw [div_le_div_iff₀ hhi_den_pos (by positivity), mul_comm _ (10 ^ 20 : ℝ)]
      exact_mod_cast hcl_nat
    exact (Real.exp_le_exp.mpr hyhi_ge).trans (h2.trans hcl_r)

/-- Soundness helper: `(1 / 2)^(p / q) = (exp ((p/q) log 2))⁻¹` enclosed on `10^20` grid. -/
private lemma rpow_half_bounds_one {p q ylo yhi fl cl : ℕ}
    (hylo_le : (ylo : ℝ) / 10 ^ 21 ≤ ((p : ℝ) / (q : ℝ)) * Real.log 2)
    (hyhi_ge : ((p : ℝ) / (q : ℝ)) * Real.log 2 ≤ (yhi : ℝ) / 10 ^ 21)
    (hylo_small : ylo ≤ 10 ^ 21) (hyhi_small : yhi ≤ 10 ^ 21)
    (hfl_nat : fl * exp15HiNum yhi (10 ^ 21) ≤ 10 ^ 20 * exp15HiDen (10 ^ 21))
    (hcl_nat : 10 ^ 20 * exp15LoDen (10 ^ 21) ≤ cl * exp15LoNum ylo (10 ^ 21)) :
    (fl : ℝ) / 10 ^ 20 ≤ (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) ∧
    (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) ≤ (cl : ℝ) / 10 ^ 20 := by
  have hrpow_eq : (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) =
      (Real.exp (((p : ℝ) / (q : ℝ)) * Real.log 2))⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]
    congr 1; ring
  rw [hrpow_eq]
  have h10 : ((10 ^ 21 : ℕ) : ℝ) = (10 : ℝ) ^ 21 := by norm_num
  have h1 := (exp15_nat_bounds (by positivity : 0 < 10 ^ 21) hylo_small).1
  have h2 := (exp15_nat_bounds (by positivity : 0 < 10 ^ 21) hyhi_small).2
  rw [h10] at h1 h2
  have hlo_den_pos : (0 : ℝ) < (exp15LoDen (10 ^ 21) : ℝ) := by unfold exp15LoDen; positivity
  have hhi_den_pos : (0 : ℝ) < (exp15HiDen (10 ^ 21) : ℝ) := by unfold exp15HiDen; positivity
  have hlo_num_pos : (0 : ℝ) < (exp15LoNum ylo (10 ^ 21) : ℝ) :=
    Nat.cast_pos.mpr (exp15SumNat_pos ylo (10 ^ 21) (by positivity) 15 (by decide))
  have hhi_num_pos : (0 : ℝ) < (exp15HiNum yhi (10 ^ 21) : ℝ) := by
    have hlo2 : 0 < exp15LoNum yhi (10 ^ 21) :=
      exp15SumNat_pos yhi (10 ^ 21) (by positivity) 15 (by decide)
    unfold exp15HiNum
    positivity
  have hexp_pos : 0 < Real.exp (((p : ℝ) / (q : ℝ)) * Real.log 2) := Real.exp_pos _
  refine ⟨?_, ?_⟩
  · have hhi_r : Real.exp (((p : ℝ) / (q : ℝ)) * Real.log 2) ≤
        (exp15HiNum yhi (10 ^ 21) : ℝ) / (exp15HiDen (10 ^ 21) : ℝ) :=
      (Real.exp_le_exp.mpr hyhi_ge).trans h2
    have hinv : (exp15HiDen (10 ^ 21) : ℝ) / (exp15HiNum yhi (10 ^ 21) : ℝ) ≤
        (Real.exp (((p : ℝ) / (q : ℝ)) * Real.log 2))⁻¹ := by
      rw [← inv_div (exp15HiNum yhi (10 ^ 21) : ℝ)]
      exact inv_anti₀ hexp_pos hhi_r
    have hfl_r : (fl : ℝ) / 10 ^ 20 ≤ (exp15HiDen (10 ^ 21) : ℝ) / (exp15HiNum yhi (10 ^ 21) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hhi_num_pos, mul_comm (exp15HiDen (10 ^ 21) : ℝ)]
      exact_mod_cast hfl_nat
    exact hfl_r.trans hinv
  · have hlo_r : (exp15LoNum ylo (10 ^ 21) : ℝ) / (exp15LoDen (10 ^ 21) : ℝ) ≤
        Real.exp (((p : ℝ) / (q : ℝ)) * Real.log 2) :=
      h1.trans (Real.exp_le_exp.mpr hylo_le)
    have hinv : (Real.exp (((p : ℝ) / (q : ℝ)) * Real.log 2))⁻¹ ≤
        (exp15LoDen (10 ^ 21) : ℝ) / (exp15LoNum ylo (10 ^ 21) : ℝ) := by
      rw [← inv_div (exp15LoNum ylo (10 ^ 21) : ℝ)]
      exact inv_anti₀ (div_pos hlo_num_pos hlo_den_pos) hlo_r
    have hcl_r : (exp15LoDen (10 ^ 21) : ℝ) / (exp15LoNum ylo (10 ^ 21) : ℝ) ≤ (cl : ℝ) / 10 ^ 20 := by
      rw [div_le_div_iff₀ hlo_num_pos (by positivity), mul_comm _ (10 ^ 20 : ℝ)]
      exact_mod_cast hcl_nat
    exact hinv.trans hcl_r

/-- Generic per-point Collatz–Wielandt enclosure certificate for `perronRadius (p / q)`. -/
private lemma perronRadius_point_cert {p q L_num U_num : ℕ}
    {vec fl cl : Fin 5 → ℕ}
    (hvec_pos : ∀ c, 0 < vec c)
    (hpow_one : (fl 1 : ℝ) / 10 ^ 20 ≤ (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) ∧
      (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) ≤ (cl 1 : ℝ) / 10 ^ 20)
    (hpow_all : ∀ c : Fin 5,
      (fl c : ℝ) / 10 ^ 20 ≤ ((oddDigit c : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ)) ∧
      ((oddDigit c : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ)) ≤ (cl c : ℝ) / 10 ^ 20)
    (hrow_nat : ∀ c : Fin 5,
      L_num * (2 * 10 ^ 20 * vec c) ≤ 10 ^ 18 * (fl 1 * vec (evenChart c) + fl c * vec (oddChart c)) ∧
      10 ^ 18 * (cl 1 * vec (evenChart c) + cl c * vec (oddChart c)) ≤ U_num * (2 * 10 ^ 20 * vec c)) :
    (L_num : ℝ) / 10 ^ 18 ≤ perronRadius ((p : ℝ) / (q : ℝ)) ∧
    perronRadius ((p : ℝ) / (q : ℝ)) ≤ (U_num : ℝ) / 10 ^ 18 := by
  let v : Fin 5 → ℝ := fun c => (vec c : ℝ)
  have hv : ∀ c, 0 < v c := fun c => Nat.cast_pos.mpr (hvec_pos c)
  have hrewrite : ∀ c : Fin 5,
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) * perronRowSum v ((p : ℝ) / (q : ℝ)) c =
        ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) * v (evenChart c) +
         ((oddDigit c : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ)) * v (oddChart c)) / 2 := by
    intro c
    unfold perronRowSum
    have ha : (0 : ℝ) < (oddDigit c : ℝ) := Nat.cast_pos.mpr (oddDigit_pos c)
    have hdiv : ((oddDigit c : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ)) =
        (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) * (oddDigit c : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by
      rw [Real.div_rpow ha.le (by norm_num), Real.rpow_neg (by norm_num), mul_comm, ← div_eq_mul_inv]
    rw [hdiv]; ring
  refine ⟨le_perronRadius_of_vec hv (fun c => ?_), perronRadius_le_of_vec hv (fun c => ?_)⟩
  · rw [hrewrite c]
    have h1 := mul_le_mul_of_nonneg_right hpow_one.1 (hv (evenChart c)).le
    have h2 := mul_le_mul_of_nonneg_right (hpow_all c).1 (hv (oddChart c)).le
    have hr : ((L_num * (2 * 10 ^ 20 * vec c) : ℕ) : ℝ) ≤
        ((10 ^ 18 * (fl 1 * vec (evenChart c) + fl c * vec (oddChart c)) : ℕ) : ℝ) := by
      exact_mod_cast (hrow_nat c).1
    push_cast at hr
    have hmid : (L_num : ℝ) / 10 ^ 18 * v c ≤
        ((fl 1 : ℝ) / 10 ^ 20 * v (evenChart c) + (fl c : ℝ) / 10 ^ 20 * v (oddChart c)) / 2 := by
      dsimp [v]
      have hscale : (0 : ℝ) < (2 * 10 ^ 20 * 10 ^ 18 : ℝ) := by positivity
      have hmul : ((L_num : ℝ) / 10 ^ 18 * (vec c : ℝ)) * (2 * 10 ^ 20 * 10 ^ 18) ≤
          (((fl 1 : ℝ) / 10 ^ 20 * (vec (evenChart c) : ℝ) +
            (fl c : ℝ) / 10 ^ 20 * (vec (oddChart c) : ℝ)) / 2) * (2 * 10 ^ 20 * 10 ^ 18) := by
        have hl : ((L_num : ℝ) / 10 ^ 18 * (vec c : ℝ)) * (2 * 10 ^ 20 * 10 ^ 18) =
            (L_num : ℝ) * (2 * 10 ^ 20 * (vec c : ℝ)) := by ring
        have hr' : (((fl 1 : ℝ) / 10 ^ 20 * (vec (evenChart c) : ℝ) +
            (fl c : ℝ) / 10 ^ 20 * (vec (oddChart c) : ℝ)) / 2) * (2 * 10 ^ 20 * 10 ^ 18) =
            10 ^ 18 * ((fl 1 : ℝ) * (vec (evenChart c) : ℝ) +
              (fl c : ℝ) * (vec (oddChart c) : ℝ)) := by ring
        rw [hl, hr']; norm_num at hr ⊢; exact hr
      exact le_of_mul_le_mul_right hmul hscale
    linarith
  · rw [hrewrite c]
    have h1 := mul_le_mul_of_nonneg_right hpow_one.2 (hv (evenChart c)).le
    have h2 := mul_le_mul_of_nonneg_right (hpow_all c).2 (hv (oddChart c)).le
    have hr : ((10 ^ 18 * (cl 1 * vec (evenChart c) + cl c * vec (oddChart c)) : ℕ) : ℝ) ≤
        ((U_num * (2 * 10 ^ 20 * vec c) : ℕ) : ℝ) := by
      exact_mod_cast (hrow_nat c).2
    push_cast at hr
    have hmid :
        ((cl 1 : ℝ) / 10 ^ 20 * v (evenChart c) + (cl c : ℝ) / 10 ^ 20 * v (oddChart c)) / 2 ≤
          (U_num : ℝ) / 10 ^ 18 * v c := by
      dsimp [v]
      have hscale : (0 : ℝ) < (2 * 10 ^ 20 * 10 ^ 18 : ℝ) := by positivity
      have hmul : (((cl 1 : ℝ) / 10 ^ 20 * (vec (evenChart c) : ℝ) +
            (cl c : ℝ) / 10 ^ 20 * (vec (oddChart c) : ℝ)) / 2) * (2 * 10 ^ 20 * 10 ^ 18) ≤
          ((U_num : ℝ) / 10 ^ 18 * (vec c : ℝ)) * (2 * 10 ^ 20 * 10 ^ 18) := by
        have hl : (((cl 1 : ℝ) / 10 ^ 20 * (vec (evenChart c) : ℝ) +
            (cl c : ℝ) / 10 ^ 20 * (vec (oddChart c) : ℝ)) / 2) * (2 * 10 ^ 20 * 10 ^ 18) =
            10 ^ 18 * ((cl 1 : ℝ) * (vec (evenChart c) : ℝ) +
              (cl c : ℝ) * (vec (oddChart c) : ℝ)) := by ring
        have hr' : ((U_num : ℝ) / 10 ^ 18 * (vec c : ℝ)) * (2 * 10 ^ 20 * 10 ^ 18) =
            (U_num : ℝ) * (2 * 10 ^ 20 * (vec c : ℝ)) := by ring
        rw [hl, hr']; norm_num at hr ⊢; exact hr
      exact le_of_mul_le_mul_right hmul hscale
    linarith

private def sig3Vec1 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 100000000000000000000
  | 1 => 84036759564903206738
  | 2 => 96579997667197690715
  | 3 => 96460859959719852141
  | _ => 94577601928100079381

private def sig3Fl1 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 110408217741150302910
  | 1 => 92783488483025286406
  | 2 => 114496443197466711679
  | 3 => 104478859304452971271
  | _ => 117648433142894036207

private def sig3Cl1 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 110408217741150302911
  | 1 => 92783488483025286407
  | 2 => 114496443197466711680
  | 3 => 104478859304452971272
  | _ => 117648433142894036208

private def sig3Ylo1 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 99014381145821485558
  | 1 => 74901487856083589245
  | 2 => 135373572746130536020
  | 3 => 43814561644029967541
  | _ => 162530611144143524328

private def sig3Yhi1 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 99014381145821485559
  | 1 => 74901487856083589246
  | 2 => 135373572746130536021
  | 3 => 43814561644029967542
  | _ => 162530611144143524329

private def sig3Vec2 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 100000000000000000000
  | 1 => 84036745471050899831
  | 2 => 96579995779511721946
  | 3 => 96460856819376976184
  | _ => 94577597256682845443

private def sig3Fl2 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 110408228283100037679
  | 1 => 92783481781365609574
  | 2 => 114496458144230061788
  | 3 => 104478863718817019679
  | _ => 117648451582116058709

private def sig3Cl2 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 110408228283100037680
  | 1 => 92783481781365609575
  | 2 => 114496458144230061789
  | 3 => 104478863718817019680
  | _ => 117648451582116058710

private def sig3Ylo2 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 99014476627384789147
  | 1 => 74901560085097915266
  | 2 => 135373703289595093523
  | 3 => 43814603895294812314
  | _ => 162530767875687539895

private def sig3Yhi2 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 99014476627384789148
  | 1 => 74901560085097915267
  | 2 => 135373703289595093524
  | 3 => 43814603895294812315
  | _ => 162530767875687539896

private def sig3Vec3 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 100000000000000000000
  | 1 => 84036729105207652896
  | 2 => 96579993587525346271
  | 3 => 96460853172796938883
  | _ => 94577591832212846135

private def sig3Fl3 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 110408240524461887322
  | 1 => 92783473999368133417
  | 2 => 114496475500482954794
  | 3 => 104478868844797118607
  | _ => 117648472993829225836

private def sig3Cl3 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 110408240524461887323
  | 1 => 92783473999368133419
  | 2 => 114496475500482954795
  | 3 => 104478868844797118609
  | _ => 117648472993829225837

private def sig3Ylo3 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 99014587501015870639
  | 1 => 74901643957762026349
  | 2 => 135373854877267400774
  | 3 => 43814652957658152879
  | _ => 162530949873078332109

private def sig3Yhi3 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 99014587501015870640
  | 1 => 74901643957762026350
  | 2 => 135373854877267400775
  | 3 => 43814652957658152880
  | _ => 162530949873078332110

private lemma perronRadius_point_from_tables {p q L_num U_num : ℕ}
    {vec fl cl ylo yhi : Fin 5 → ℕ}
    (hvec_pos : ∀ c, 0 < vec c)
    (hy_small : ∀ c, ylo c ≤ 10 ^ 21 ∧ yhi c ≤ 10 ^ 21)
    (hy_one : (ylo 1 : ℝ) / 10 ^ 21 ≤ ((p : ℝ) / (q : ℝ)) * Real.log 2 ∧
      ((p : ℝ) / (q : ℝ)) * Real.log 2 ≤ (yhi 1 : ℝ) / 10 ^ 21)
    (hy_other : ∀ c : Fin 5, c ≠ 1 →
      (ylo c : ℝ) / 10 ^ 21 ≤ ((p : ℝ) / (q : ℝ)) * (Real.log (oddDigit c : ℝ) - Real.log 2) ∧
      ((p : ℝ) / (q : ℝ)) * (Real.log (oddDigit c : ℝ) - Real.log 2) ≤ (yhi c : ℝ) / 10 ^ 21)
    (hexp_one : fl 1 * exp15HiNum (yhi 1) (10 ^ 21) ≤ 10 ^ 20 * exp15HiDen (10 ^ 21) ∧
      10 ^ 20 * exp15LoDen (10 ^ 21) ≤ cl 1 * exp15LoNum (ylo 1) (10 ^ 21))
    (hexp_other : ∀ c : Fin 5, c ≠ 1 →
      fl c * exp15LoDen (10 ^ 21) ≤ 10 ^ 20 * exp15LoNum (ylo c) (10 ^ 21) ∧
      10 ^ 20 * exp15HiNum (yhi c) (10 ^ 21) ≤ cl c * exp15HiDen (10 ^ 21))
    (hrow_nat : ∀ c : Fin 5,
      L_num * (2 * 10 ^ 20 * vec c) ≤ 10 ^ 18 * (fl 1 * vec (evenChart c) + fl c * vec (oddChart c)) ∧
      10 ^ 18 * (cl 1 * vec (evenChart c) + cl c * vec (oddChart c)) ≤ U_num * (2 * 10 ^ 20 * vec c)) :
    (L_num : ℝ) / 10 ^ 18 ≤ perronRadius ((p : ℝ) / (q : ℝ)) ∧
    perronRadius ((p : ℝ) / (q : ℝ)) ≤ (U_num : ℝ) / 10 ^ 18 := by
  have h1 := rpow_half_bounds_one hy_one.1 hy_one.2 (hy_small 1).1 (hy_small 1).2 hexp_one.1 hexp_one.2
  apply perronRadius_point_cert hvec_pos h1 _ hrow_nat
  intro c
  by_cases hc : c = 1
  · subst hc
    have hd1 : ((oddDigit 1 : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ)) = (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) := by
      have : (oddDigit 1 : ℝ) = 1 := by unfold oddDigit; norm_num
      rw [this, one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    rw [hd1]; exact h1
  · have hd2 : 2 < oddDigit c := by fin_cases c <;> simp_all [oddDigit]
    exact rpow_half_bounds_gt1 hd2 (hy_other c hc).1 (hy_other c hc).2
      (hy_small c).1 (hy_small c).2 (hexp_other c hc).1 (hexp_other c hc).2

/-- **Proposition 3 (`prop:sigma-bracket`):** Three-point convexity bracket for the optimized
one-window Perron–Frobenius pressure ceiling `σ₁₀`:
`0.0051726329501765 < sigma10 < 0.00517263295019`. -/
theorem sigma10_three_point_bracket :
    (51726329501765 : ℝ) / 10 ^ 16 < sigma10 ∧
    sigma10 < (517263295019 : ℝ) / 10 ^ 14 := by
  have hln2 := prime_logs_23d.1
  have hln3 := prime_logs_23d.2.1
  have hln5 := prime_logs_23d.2.2.1
  have hln7 := prime_logs_23d.2.2.2
  have hln9 : (219722457733621938279048 : ℝ) / 10 ^ 23 < Real.log 9 ∧
      Real.log 9 < (219722457733621938279050 : ℝ) / 10 ^ 23 := by
    have h9 : Real.log 9 = 2 * Real.log 3 := by
      have : (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]; push_cast; rfl
    rw [h9]; norm_num at hln3 ⊢; constructor <;> linarith
  -- Point 1: t₁ = 425 / 3933
  have hp1 : (996421023911694245 : ℝ) / 10 ^ 18 ≤ perronRadius ((425 : ℝ) / 3933) ∧
      perronRadius ((425 : ℝ) / 3933) ≤ (996421023911694246 : ℝ) / 10 ^ 18 := by
    apply perronRadius_point_from_tables (p := 425) (q := 3933)
      (vec := sig3Vec1) (fl := sig3Fl1) (cl := sig3Cl1) (ylo := sig3Ylo1) (yhi := sig3Yhi1)
      (by intro c; fin_cases c <;> decide)
      (by intro c; fin_cases c <;> constructor <;> decide)
    · dsimp [sig3Ylo1, sig3Yhi1]; norm_num at hln2 ⊢; constructor <;> linarith
    · intro c hc
      fin_cases c
      · dsimp [sig3Ylo1, sig3Yhi1, oddDigit]; norm_num at hln2 hln5 ⊢; constructor <;> linarith
      · exact absurd rfl hc
      · dsimp [sig3Ylo1, sig3Yhi1, oddDigit]; norm_num at hln2 hln7 ⊢; constructor <;> linarith
      · dsimp [sig3Ylo1, sig3Yhi1, oddDigit]; norm_num at hln2 hln3 ⊢; constructor <;> linarith
      · dsimp [sig3Ylo1, sig3Yhi1, oddDigit]; norm_num at hln2 hln9 ⊢; constructor <;> linarith
    · constructor <;> decide +kernel
    · intro c hc; fin_cases c
      · constructor <;> decide +kernel
      · exact absurd rfl hc
      · constructor <;> decide +kernel
      · constructor <;> decide +kernel
      · constructor <;> decide +kernel
    · intro c; fin_cases c <;> constructor <;> decide +kernel
  -- Point 2: t₂ = 791 / 7320
  have hp2 : (996421023911688058 : ℝ) / 10 ^ 18 ≤ perronRadius ((791 : ℝ) / 7320) ∧
      perronRadius ((791 : ℝ) / 7320) ≤ (996421023911688059 : ℝ) / 10 ^ 18 := by
    apply perronRadius_point_from_tables (p := 791) (q := 7320)
      (vec := sig3Vec2) (fl := sig3Fl2) (cl := sig3Cl2) (ylo := sig3Ylo2) (yhi := sig3Yhi2)
      (by intro c; fin_cases c <;> decide)
      (by intro c; fin_cases c <;> constructor <;> decide)
    · dsimp [sig3Ylo2, sig3Yhi2]; norm_num at hln2 ⊢; constructor <;> linarith
    · intro c hc
      fin_cases c
      · dsimp [sig3Ylo2, sig3Yhi2, oddDigit]; norm_num at hln2 hln5 ⊢; constructor <;> linarith
      · exact absurd rfl hc
      · dsimp [sig3Ylo2, sig3Yhi2, oddDigit]; norm_num at hln2 hln7 ⊢; constructor <;> linarith
      · dsimp [sig3Ylo2, sig3Yhi2, oddDigit]; norm_num at hln2 hln3 ⊢; constructor <;> linarith
      · dsimp [sig3Ylo2, sig3Yhi2, oddDigit]; norm_num at hln2 hln9 ⊢; constructor <;> linarith
    · constructor <;> decide +kernel
    · intro c hc; fin_cases c
      · constructor <;> decide +kernel
      · exact absurd rfl hc
      · constructor <;> decide +kernel
      · constructor <;> decide +kernel
      · constructor <;> decide +kernel
    · intro c; fin_cases c <;> constructor <;> decide +kernel
  -- Point 3: t₃ = 122 / 1129
  have hp3 : (996421023911689017 : ℝ) / 10 ^ 18 ≤ perronRadius ((122 : ℝ) / 1129) ∧
      perronRadius ((122 : ℝ) / 1129) ≤ (996421023911689018 : ℝ) / 10 ^ 18 := by
    apply perronRadius_point_from_tables (p := 122) (q := 1129)
      (vec := sig3Vec3) (fl := sig3Fl3) (cl := sig3Cl3) (ylo := sig3Ylo3) (yhi := sig3Yhi3)
      (by intro c; fin_cases c <;> decide)
      (by intro c; fin_cases c <;> constructor <;> decide)
    · dsimp [sig3Ylo3, sig3Yhi3]; norm_num at hln2 ⊢; constructor <;> linarith
    · intro c hc
      fin_cases c
      · dsimp [sig3Ylo3, sig3Yhi3, oddDigit]; norm_num at hln2 hln5 ⊢; constructor <;> linarith
      · exact absurd rfl hc
      · dsimp [sig3Ylo3, sig3Yhi3, oddDigit]; norm_num at hln2 hln7 ⊢; constructor <;> linarith
      · dsimp [sig3Ylo3, sig3Yhi3, oddDigit]; norm_num at hln2 hln3 ⊢; constructor <;> linarith
      · dsimp [sig3Ylo3, sig3Yhi3, oddDigit]; norm_num at hln2 hln9 ⊢; constructor <;> linarith
    · constructor <;> decide +kernel
    · intro c hc; fin_cases c
      · constructor <;> decide +kernel
      · exact absurd rfl hc
      · constructor <;> decide +kernel
      · constructor <;> decide +kernel
      · constructor <;> decide +kernel
    · intro c; fin_cases c <;> constructor <;> decide +kernel
  -- Three-point convexity lower bound for all t ∈ ℝ:
  have hall_lb : ∀ t : ℝ, (996421023911680872 : ℝ) / 10 ^ 18 ≤ perronRadius t := by
    intro t
    have hcv := convex_three_point_lower
      (fun t₁ t₂ w hw0 hw1 => perronRadius_convex hw0 hw1)
      (by norm_num : (425 : ℝ) / 3933 < 791 / 7320)
      (by norm_num : (791 : ℝ) / 7320 < 122 / 1129)
      hp1.1 hp1.2 hp2.1 hp2.2 hp3.1 hp3.2
      (by norm_num) (by norm_num) t
    have hnum : (996421023911680872 : ℝ) / 10 ^ 18 ≤
        (996421023911688058 : ℝ) / 10 ^ 18 -
          max (((791 : ℝ) / 7320 - 425 / 3933) / (122 / 1129 - 791 / 7320) *
              ((996421023911689018 : ℝ) / 10 ^ 18 - 996421023911688058 / 10 ^ 18))
            (((122 : ℝ) / 1129 - 791 / 7320) / (791 / 7320 - 425 / 3933) *
              ((996421023911694246 : ℝ) / 10 ^ 18 - 996421023911688058 / 10 ^ 18)) := by
      have hm : max (((791 : ℝ) / 7320 - 425 / 3933) / (122 / 1129 - 791 / 7320) *
              ((996421023911689018 : ℝ) / 10 ^ 18 - 996421023911688058 / 10 ^ 18))
            (((122 : ℝ) / 1129 - 791 / 7320) / (791 / 7320 - 425 / 3933) *
              ((996421023911694246 : ℝ) / 10 ^ 18 - 996421023911688058 / 10 ^ 18)) ≤
            (7186 : ℝ) / 10 ^ 18 := by
        apply max_le <;> norm_num
      linarith
    exact hnum.trans hcv
  set S : Set ℝ := { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = perronRadius t }
  have hS_ne : S.Nonempty := ⟨perronRadius ((791 : ℝ) / 7320), (791 : ℝ) / 7320, by norm_num, rfl⟩
  have hS_bdd : BddBelow S := ⟨(996421023911680872 : ℝ) / 10 ^ 18, by
    rintro r ⟨t, _, rfl⟩; exact hall_lb t⟩
  have hinf_ge : (996421023911680872 : ℝ) / 10 ^ 18 ≤ sInf S :=
    le_csInf hS_ne (by rintro r ⟨t, _, rfl⟩; exact hall_lb t)
  have hinf_le : sInf S ≤ (996421023911688059 : ℝ) / 10 ^ 18 :=
    (csInf_le hS_bdd ⟨(791 : ℝ) / 7320, by norm_num, rfl⟩).trans hp2.2
  have hinf_pos : 0 < sInf S := lt_of_lt_of_le (by norm_num) hinf_ge
  -- Convert infimum bracket to -log_2 bracket using 23-digit ln 2 and dec_log_atanh5_bounds!
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo_log : (51726329501765 : ℝ) / 10 ^ 16 <
      -Real.logb 2 ((996421023911688059 : ℝ) / 10 ^ 18) := by
    have hneg : -Real.logb 2 ((996421023911688059 : ℝ) / 10 ^ 18) =
        Real.log ((10 ^ 18 : ℝ) / 996421023911688059) / Real.log 2 := by
      unfold Real.logb; rw [← neg_div, ← Real.log_inv, inv_div]
    rw [hneg, lt_div_iff₀ hln2_pos]
    have hlog_ge := (dec_log_atanh5_bounds (a := 10 ^ 18) (b := 996421023911688059)
      (by decide) (by decide)).1
    have hnat : 51726329501765 * 69314718055994530941724 * decAtanh5Den (10 ^ 18 + 996421023911688059) <
        decAtanh5LoNum (10 ^ 18 - 996421023911688059) (10 ^ 18 + 996421023911688059) * (10 ^ 16 * 10 ^ 23) := by
      decide +kernel
    have hden_pos : (0 : ℝ) < (decAtanh5Den (10 ^ 18 + 996421023911688059) : ℝ) := by
      unfold decAtanh5Den; positivity
    have h1 : (51726329501765 : ℝ) / 10 ^ 16 * Real.log 2 <
        (51726329501765 : ℝ) / 10 ^ 16 * ((69314718055994530941724 : ℝ) / 10 ^ 23) :=
      mul_lt_mul_of_pos_left hln2.2 (by positivity)
    have h2 : (51726329501765 : ℝ) / 10 ^ 16 * ((69314718055994530941724 : ℝ) / 10 ^ 23) <
        (decAtanh5LoNum (10 ^ 18 - 996421023911688059) (10 ^ 18 + 996421023911688059) : ℝ) /
          (decAtanh5Den (10 ^ 18 + 996421023911688059) : ℝ) := by
      rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) hden_pos]
      have hr : ((51726329501765 * 69314718055994530941724 *
          decAtanh5Den (10 ^ 18 + 996421023911688059) : ℕ) : ℝ) <
          ((decAtanh5LoNum (10 ^ 18 - 996421023911688059) (10 ^ 18 + 996421023911688059) *
            (10 ^ 16 * 10 ^ 23) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hr; norm_num at hr ⊢; linarith only [hr]
    have hlog_ge' : (decAtanh5LoNum (10 ^ 18 - 996421023911688059) (10 ^ 18 + 996421023911688059) : ℝ) /
        (decAtanh5Den (10 ^ 18 + 996421023911688059) : ℝ) ≤
        Real.log ((10 ^ 18 : ℝ) / 996421023911688059) := by
      have h18 : ((10 ^ 18 : ℕ) : ℝ) = (10 ^ 18 : ℝ) := by norm_num
      have h99 : ((996421023911688059 : ℕ) : ℝ) = (996421023911688059 : ℝ) := by norm_num
      rw [h18, h99] at hlog_ge
      exact hlog_ge
    exact lt_of_lt_of_le (h1.trans h2) hlog_ge'
  have hhi_log : -Real.logb 2 ((996421023911680872 : ℝ) / 10 ^ 18) <
      (517263295019 : ℝ) / 10 ^ 14 := by
    have hneg : -Real.logb 2 ((996421023911680872 : ℝ) / 10 ^ 18) =
        Real.log ((10 ^ 18 : ℝ) / 996421023911680872) / Real.log 2 := by
      unfold Real.logb; rw [← neg_div, ← Real.log_inv, inv_div]
    rw [hneg, div_lt_iff₀ hln2_pos]
    have hlog_le := (dec_log_atanh5_bounds (a := 10 ^ 18) (b := 996421023911680872)
      (by decide) (by decide)).2
    have hnat : decAtanh5HiNum (10 ^ 18 - 996421023911680872) (10 ^ 18 + 996421023911680872) *
          (10 ^ 14 * 10 ^ 23) <
        517263295019 * 69314718055994530941723 *
          decAtanh5HiDen (10 ^ 18 - 996421023911680872) (10 ^ 18 + 996421023911680872) := by
      decide +kernel
    have hden_pos : (0 : ℝ) <
        (decAtanh5HiDen (10 ^ 18 - 996421023911680872) (10 ^ 18 + 996421023911680872) : ℝ) := by
      unfold decAtanh5HiDen
      have hdiff : 0 < (10 ^ 18 + 996421023911680872) * (10 ^ 18 + 996421023911680872) -
          (10 ^ 18 - 996421023911680872) * (10 ^ 18 - 996421023911680872) := by decide
      positivity
    have h1 : (decAtanh5HiNum (10 ^ 18 - 996421023911680872) (10 ^ 18 + 996421023911680872) : ℝ) /
        (decAtanh5HiDen (10 ^ 18 - 996421023911680872) (10 ^ 18 + 996421023911680872) : ℝ) <
        (517263295019 : ℝ) / 10 ^ 14 * ((69314718055994530941723 : ℝ) / 10 ^ 23) := by
      rw [div_mul_div_comm, div_lt_div_iff₀ hden_pos (by positivity)]
      have hr : ((decAtanh5HiNum (10 ^ 18 - 996421023911680872) (10 ^ 18 + 996421023911680872) *
          (10 ^ 14 * 10 ^ 23) : ℕ) : ℝ) <
          ((517263295019 * 69314718055994530941723 *
            decAtanh5HiDen (10 ^ 18 - 996421023911680872) (10 ^ 18 + 996421023911680872) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hr; norm_num at hr ⊢; linarith only [hr]
    have h2 : (517263295019 : ℝ) / 10 ^ 14 * ((69314718055994530941723 : ℝ) / 10 ^ 23) <
        (517263295019 : ℝ) / 10 ^ 14 * Real.log 2 :=
      mul_lt_mul_of_pos_left hln2.1 (by positivity)
    have hlog_le' : Real.log ((10 ^ 18 : ℝ) / 996421023911680872) ≤
        (decAtanh5HiNum (10 ^ 18 - 996421023911680872) (10 ^ 18 + 996421023911680872) : ℝ) /
          (decAtanh5HiDen (10 ^ 18 - 996421023911680872) (10 ^ 18 + 996421023911680872) : ℝ) := by
      have h18 : ((10 ^ 18 : ℕ) : ℝ) = (10 ^ 18 : ℝ) := by norm_num
      have h99 : ((996421023911680872 : ℕ) : ℝ) = (996421023911680872 : ℝ) := by norm_num
      rw [h18, h99] at hlog_le
      exact hlog_le
    exact lt_of_le_of_lt hlog_le' (h1.trans h2)
  unfold sigma10
  change (51726329501765 : ℝ) / 10 ^ 16 < -Real.logb 2 (sInf S) ∧
    -Real.logb 2 (sInf S) < (517263295019 : ℝ) / 10 ^ 14
  have hmono_hi : Real.logb 2 (sInf S) ≤ Real.logb 2 ((996421023911688059 : ℝ) / 10 ^ 18) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hinf_pos hinf_le
  have hmono_lo : Real.logb 2 ((996421023911680872 : ℝ) / 10 ^ 18) ≤ Real.logb 2 (sInf S) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hinf_ge
  exact ⟨by linarith, by linarith⟩

/-! ## 4. Proposition 5: Numerical Gain (`< 3.001 × 10⁻⁵`) & Soft-Lift (`> 0.00519874`) Certificates -/

private def wallVec10 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 1000000000000
  | 1 => 851339922521
  | 2 => 967338171252
  | 3 => 967051421977
  | _ => 949418319899

private def wallFl10 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 1174618943088
  | 1 => 1000000000000
  | 2 => 1214814044039
  | 3 => 1116123174033
  | _ => 1245730939615

private def wallVec12 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 1000000000000
  | 1 => 824372696715
  | 2 => 963807037900
  | 3 => 961039905582
  | _ => 940485846447

private def wallFl12 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 1213043571172
  | 1 => 1000000000000
  | 2 => 1263024470253
  | 3 => 1140918311614
  | _ => 1301694593777

/-- **Proposition 5 (`prop:chart-ceiling`): pressure and numerical gain certificates at the stated parameters.**
1. Pressure lower bounds at `t = 1/10` and `t = 3/25`:
   `1 + log_2(perronRadius t) > H_base + 0.0005 · |t - 122/1129|`.
2. Three scalar gain expressions at `δ = 0.00025`, `d_r = 0` (Proposition 5(b)), `τ_lo = 0.47`, `τ_hi = 0.495`,
   `cut = 0.45`, marker `z = 1.00088819` and `H_min = 1 - 0.00517263295019`:
   direct `< 0.00003001`, far-pair `< 0.00002932`, close-pair `< 0`.
3. Scalar soft-lift expressions `> 0.00519874` at `β = 1/2`, `z = 1.00088819`, `m = 0.4572`,
   `η = 0.00024167` and `δ ∈ {-10⁻⁹, 0, η}`.
The statement has no orbit-slice or pair-count object: the step from these inequalities to chart-only slice
counts and to a soft-lift bound on counts is not formalized. -/
theorem chart_only_slice_ceiling :
    let θ : ℝ := 517263295017 / 10 ^ 14
    let H_base : ℝ := 1 - θ
    let H_min : ℝ := 1 - 517263295019 / 10 ^ 14
    let t_base : ℝ := 122 / 1129
    let t_lo : ℝ := 1 / 10
    let t_hi : ℝ := 3 / 25
    let z : ℝ := 100088819 / 10 ^ 8
    let δ : ℝ := 25 / 10 ^ 5
    let τ_lo : ℝ := 47 / 100
    let τ_hi : ℝ := 495 / 1000
    let cut : ℝ := 45 / 100
    (H_base + (5 / 10000 : ℝ) * |t_lo - t_base| < 1 + Real.logb 2 (perronRadius t_lo)) ∧
    (H_base + (5 / 10000 : ℝ) * |t_hi - t_base| < 1 + Real.logb 2 (perronRadius t_hi)) ∧
    (H_base - H_min + t_hi * δ < 3001 / 10 ^ 8) ∧
    ((H_base - H_min + (1 - τ_lo - δ) * cut * Real.logb 2 z -
        (H_base + t_lo - t_base) * δ) / 2 < 2932 / 10 ^ 8) ∧
    ((2 * (H_base - H_min) + H_base * τ_hi + (t_hi - t_lo) * δ -
        (1 - τ_hi - δ) * binEntropy cut) / 2 < 0) ∧
    (let ε : ℝ := 1 / 10 ^ 9
     let mm : ℝ := 4572 / 10000
     let ct : ℝ := 24167 / 10 ^ 8
     519874 / 10 ^ 8 < θ + t_base * ct ∧
     (∀ dl ∈ ([-ε, 0, ct] : List ℝ),
       let rh : ℝ := 1 / 2 + max 0 dl + 2 * ε
       let ls : ℝ := 1 - rh
       let dr : ℝ := t_base * ε * (3 / 2)
       519874 / 10 ^ 8 < θ + (ls * (mm * Real.logb 2 z) - H_base * (rh - 1 / 2) - t_base * ε - dr) / 2 ∧
       519874 / 10 ^ 8 < θ + (H_base * (1 / 2) - ls * binEntropy mm - (rh - 1 / 2 - ε) - ε * rh - dr) / 2)) := by
  intro θ H_base H_min t_base t_lo t_hi z δ τ_lo τ_hi cut
  -- 1. Lower pressure witness at t_lo = 1/10 (10th power Nat checks).
  have ht10 : H_base + (5 / 10000 : ℝ) * |t_lo - t_base| < 1 + Real.logb 2 (perronRadius t_lo) := by
    have hfl_nat : ∀ c : Fin 5, (wallFl10 c) ^ 10 ≤ (10 ^ 12) ^ 10 * (oddDigit c) ^ 1 := by
      intro c; fin_cases c <;> decide +kernel
    have hfl_real : ∀ c : Fin 5, (wallFl10 c : ℝ) / 10 ^ 12 ≤ (oddDigit c : ℝ) ^ (1 / 10 : ℝ) := by
      intro c
      have ha : (0 : ℝ) < (oddDigit c : ℝ) := Nat.cast_pos.mpr (oddDigit_pos c)
      have hpow : ((oddDigit c : ℝ) ^ (1 / 10 : ℝ)) ^ (10 : ℕ) = (oddDigit c : ℝ) := by
        rw [← Real.rpow_natCast _ 10, ← Real.rpow_mul ha.le]; norm_num
      have hle : ((wallFl10 c : ℝ) / 10 ^ 12) ^ (10 : ℕ) ≤
          ((oddDigit c : ℝ) ^ (1 / 10 : ℝ)) ^ (10 : ℕ) := by
        rw [hpow, div_pow, div_le_iff₀ (by positivity)]
        have hr : (wallFl10 c : ℝ) ^ 10 ≤ ((10 ^ 12 : ℝ) ^ 10) * (oddDigit c : ℝ) := by
          have h := hfl_nat c; rw [pow_one] at h; exact_mod_cast h
        rw [mul_comm] at hr; exact hr
      exact le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (Real.rpow_nonneg ha.le _) hle
    have hrow_nat : ∀ c : Fin 5,
        21359169191 * (10 ^ 12 * wallVec10 c) ≤
          10 ^ 10 * (wallVec10 (evenChart c) * 10 ^ 12 + wallFl10 c * wallVec10 (oddChart c)) := by
      intro c; fin_cases c <;> decide +kernel
    let v : Fin 5 → ℝ := fun c => (wallVec10 c : ℝ)
    have hv : ∀ c, 0 < v c := fun c => by dsimp [v]; fin_cases c <;> unfold wallVec10 <;> norm_num
    have hL : (1 / 2 : ℝ) * (2 : ℝ) ^ (-t_lo) * (21359169191 / 10 ^ 10 : ℝ) ≤ perronRadius t_lo := by
      apply le_perronRadius_of_vec hv
      intro c
      have hrow_c : (21359169191 / 10 ^ 10 : ℝ) * v c ≤ perronRowSum v t_lo c := by
        unfold perronRowSum
        have h1 : (wallFl10 c : ℝ) / 10 ^ 12 * v (oddChart c) ≤
            (oddDigit c : ℝ) ^ t_lo * v (oddChart c) :=
          mul_le_mul_of_nonneg_right (hfl_real c) (hv (oddChart c)).le
        have hr : ((21359169191 * (10 ^ 12 * wallVec10 c) : ℕ) : ℝ) ≤
            ((10 ^ 10 * (wallVec10 (evenChart c) * 10 ^ 12 + wallFl10 c * wallVec10 (oddChart c)) : ℕ) : ℝ) := by
          exact_mod_cast hrow_nat c
        push_cast at hr
        have hmid : (21359169191 / 10 ^ 10 : ℝ) * v c ≤
            v (evenChart c) + (wallFl10 c : ℝ) / 10 ^ 12 * v (oddChart c) := by
          dsimp [v]
          have hscale : (0 : ℝ) < (10 ^ 10 * 10 ^ 12 : ℝ) := by positivity
          have hmul : ((21359169191 / 10 ^ 10 : ℝ) * (wallVec10 c : ℝ)) * (10 ^ 10 * 10 ^ 12) ≤
              ((wallVec10 (evenChart c) : ℝ) +
                (wallFl10 c : ℝ) / 10 ^ 12 * (wallVec10 (oddChart c) : ℝ)) * (10 ^ 10 * 10 ^ 12) := by
            have hl : ((21359169191 / 10 ^ 10 : ℝ) * (wallVec10 c : ℝ)) * (10 ^ 10 * 10 ^ 12) =
                21359169191 * (10 ^ 12 * (wallVec10 c : ℝ)) := by ring
            have hr' : ((wallVec10 (evenChart c) : ℝ) +
                (wallFl10 c : ℝ) / 10 ^ 12 * (wallVec10 (oddChart c) : ℝ)) * (10 ^ 10 * 10 ^ 12) =
                10 ^ 10 * ((wallVec10 (evenChart c) : ℝ) * 10 ^ 12 +
                  (wallFl10 c : ℝ) * (wallVec10 (oddChart c) : ℝ)) := by ring
            rw [hl, hr']; norm_num at hr ⊢; exact hr
          exact le_of_mul_le_mul_right hmul hscale
        linarith
      have hfac : (0 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ (-t_lo) := by positivity
      calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-t_lo) * (21359169191 / 10 ^ 10 : ℝ) * v c
          = ((1 / 2 : ℝ) * (2 : ℝ) ^ (-t_lo)) * ((21359169191 / 10 ^ 10 : ℝ) * v c) := by ring
        _ ≤ ((1 / 2 : ℝ) * (2 : ℝ) ^ (-t_lo)) * perronRowSum v t_lo c :=
            mul_le_mul_of_nonneg_left hrow_c hfac.le
        _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-t_lo) * perronRowSum v t_lo c := by ring
    have hlog_mono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hL
    have hlog_lhs : 1 + Real.logb 2 ((1 / 2 : ℝ) * (2 : ℝ) ^ (-t_lo) * (21359169191 / 10 ^ 10 : ℝ)) =
        1 + Real.logb 2 ((21359169191 : ℝ) / 20000000000) - t_lo := by
      have hrew : (1 / 2 : ℝ) * (2 : ℝ) ^ (-t_lo) * (21359169191 / 10 ^ 10 : ℝ) =
          (2 : ℝ) ^ (-t_lo) * ((21359169191 : ℝ) / 20000000000) := by ring
      rw [hrew, Real.logb_mul (by positivity) (by norm_num),
        Real.logb_rpow (by norm_num) (by norm_num)]
      ring
    have hlog_gt := dec_logb2_gt_of_nat (a := 21359169191) (b := 20000000000)
      (num := 948555) (den := 10 ^ 7) (by decide) (by decide) (by decide) (by decide +kernel)
    have habs : |t_lo - t_base| = t_base - t_lo := by
      dsimp [t_lo, t_base]; rw [abs_of_neg (by norm_num)]; ring
    rw [habs]
    dsimp [H_base, θ, t_lo, t_base] at hlog_mono hlog_lhs ⊢
    norm_num at hlog_gt ⊢
    linarith
  -- 2. Lower pressure witness at t_hi = 3/25 (25th power Nat checks).
  have ht12 : H_base + (5 / 10000 : ℝ) * |t_hi - t_base| < 1 + Real.logb 2 (perronRadius t_hi) := by
    have hfl_nat : ∀ c : Fin 5, (wallFl12 c) ^ 25 ≤ (10 ^ 12) ^ 25 * (oddDigit c) ^ 3 := by
      intro c; fin_cases c <;> decide +kernel
    have hfl_real : ∀ c : Fin 5, (wallFl12 c : ℝ) / 10 ^ 12 ≤ (oddDigit c : ℝ) ^ (3 / 25 : ℝ) := by
      intro c
      have ha : (0 : ℝ) < (oddDigit c : ℝ) := Nat.cast_pos.mpr (oddDigit_pos c)
      have hpow : ((oddDigit c : ℝ) ^ (3 / 25 : ℝ)) ^ (25 : ℕ) = (oddDigit c : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast _ 25, ← Real.rpow_mul ha.le]; norm_num
      have hle : ((wallFl12 c : ℝ) / 10 ^ 12) ^ (25 : ℕ) ≤
          ((oddDigit c : ℝ) ^ (3 / 25 : ℝ)) ^ (25 : ℕ) := by
        rw [hpow, div_pow, div_le_iff₀ (by positivity)]
        have hr : (wallFl12 c : ℝ) ^ 25 ≤ ((10 ^ 12 : ℝ) ^ 25) * (oddDigit c : ℝ) ^ 3 := by
          exact_mod_cast hfl_nat c
        rw [mul_comm] at hr; exact hr
      exact le_of_pow_le_pow_left₀ (by decide : 25 ≠ 0) (Real.rpow_nonneg ha.le _) hle
    have hrow_nat : ∀ c : Fin 5,
        21657832791 * (10 ^ 12 * wallVec12 c) ≤
          10 ^ 10 * (wallVec12 (evenChart c) * 10 ^ 12 + wallFl12 c * wallVec12 (oddChart c)) := by
      intro c; fin_cases c <;> decide +kernel
    let v : Fin 5 → ℝ := fun c => (wallVec12 c : ℝ)
    have hv : ∀ c, 0 < v c := fun c => by dsimp [v]; fin_cases c <;> unfold wallVec12 <;> norm_num
    have hL : (1 / 2 : ℝ) * (2 : ℝ) ^ (-t_hi) * (21657832791 / 10 ^ 10 : ℝ) ≤ perronRadius t_hi := by
      apply le_perronRadius_of_vec hv
      intro c
      have hrow_c : (21657832791 / 10 ^ 10 : ℝ) * v c ≤ perronRowSum v t_hi c := by
        unfold perronRowSum
        have h1 : (wallFl12 c : ℝ) / 10 ^ 12 * v (oddChart c) ≤
            (oddDigit c : ℝ) ^ t_hi * v (oddChart c) :=
          mul_le_mul_of_nonneg_right (hfl_real c) (hv (oddChart c)).le
        have hr : ((21657832791 * (10 ^ 12 * wallVec12 c) : ℕ) : ℝ) ≤
            ((10 ^ 10 * (wallVec12 (evenChart c) * 10 ^ 12 + wallFl12 c * wallVec12 (oddChart c)) : ℕ) : ℝ) := by
          exact_mod_cast hrow_nat c
        push_cast at hr
        have hmid : (21657832791 / 10 ^ 10 : ℝ) * v c ≤
            v (evenChart c) + (wallFl12 c : ℝ) / 10 ^ 12 * v (oddChart c) := by
          dsimp [v]
          have hscale : (0 : ℝ) < (10 ^ 10 * 10 ^ 12 : ℝ) := by positivity
          have hmul : ((21657832791 / 10 ^ 10 : ℝ) * (wallVec12 c : ℝ)) * (10 ^ 10 * 10 ^ 12) ≤
              ((wallVec12 (evenChart c) : ℝ) +
                (wallFl12 c : ℝ) / 10 ^ 12 * (wallVec12 (oddChart c) : ℝ)) * (10 ^ 10 * 10 ^ 12) := by
            have hl : ((21657832791 / 10 ^ 10 : ℝ) * (wallVec12 c : ℝ)) * (10 ^ 10 * 10 ^ 12) =
                21657832791 * (10 ^ 12 * (wallVec12 c : ℝ)) := by ring
            have hr' : ((wallVec12 (evenChart c) : ℝ) +
                (wallFl12 c : ℝ) / 10 ^ 12 * (wallVec12 (oddChart c) : ℝ)) * (10 ^ 10 * 10 ^ 12) =
                10 ^ 10 * ((wallVec12 (evenChart c) : ℝ) * 10 ^ 12 +
                  (wallFl12 c : ℝ) * (wallVec12 (oddChart c) : ℝ)) := by ring
            rw [hl, hr']; norm_num at hr ⊢; exact hr
          exact le_of_mul_le_mul_right hmul hscale
        linarith
      have hfac : (0 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ (-t_hi) := by positivity
      calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-t_hi) * (21657832791 / 10 ^ 10 : ℝ) * v c
          = ((1 / 2 : ℝ) * (2 : ℝ) ^ (-t_hi)) * ((21657832791 / 10 ^ 10 : ℝ) * v c) := by ring
        _ ≤ ((1 / 2 : ℝ) * (2 : ℝ) ^ (-t_hi)) * perronRowSum v t_hi c :=
            mul_le_mul_of_nonneg_left hrow_c hfac.le
        _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-t_hi) * perronRowSum v t_hi c := by ring
    have hlog_mono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hL
    have hlog_lhs : 1 + Real.logb 2 ((1 / 2 : ℝ) * (2 : ℝ) ^ (-t_hi) * (21657832791 / 10 ^ 10 : ℝ)) =
        1 + Real.logb 2 ((21657832791 : ℝ) / 20000000000) - t_hi := by
      have hrew : (1 / 2 : ℝ) * (2 : ℝ) ^ (-t_hi) * (21657832791 / 10 ^ 10 : ℝ) =
          (2 : ℝ) ^ (-t_hi) * ((21657832791 : ℝ) / 20000000000) := by ring
      rw [hrew, Real.logb_mul (by positivity) (by norm_num),
        Real.logb_rpow (by norm_num) (by norm_num)]
      ring
    have hlog_gt := dec_logb2_gt_of_nat (a := 21657832791) (b := 20000000000)
      (num := 1148888) (den := 10 ^ 7) (by decide) (by decide) (by decide) (by decide +kernel)
    have habs : |t_hi - t_base| = t_hi - t_base := by
      dsimp [t_hi, t_base]; rw [abs_of_pos (by norm_num)]
    rw [habs]
    dsimp [H_base, θ, t_hi, t_base] at hlog_mono hlog_lhs ⊢
    norm_num at hlog_gt ⊢
    linarith
  -- 3. Log bounds for z = 1.00088819, H_2(0.45), H_2(0.4572)
  have hlz_lo : (12808185 : ℝ) / 10 ^ 10 < Real.logb 2 z := by
    have h := dec_logb2_gt_of_nat (a := 100088819) (b := 10 ^ 8)
      (num := 12808185) (den := 10 ^ 10) (by decide) (by decide) (by decide) (by decide +kernel)
    dsimp [z]; norm_num at h ⊢; exact h
  have hlz_hi : Real.logb 2 z < (12808186 : ℝ) / 10 ^ 10 := by
    have h := dec_logb2_lt_of_nat (a := 100088819) (b := 10 ^ 8)
      (num := 12808186) (den := 10 ^ 10) (by decide) (by decide) (by decide) (by decide +kernel)
    dsimp [z]; norm_num at h ⊢; exact h
  have hh2_45 : (992774 : ℝ) / 10 ^ 6 < binEntropy cut := by
    have h1 := dec_logb2_gt_of_nat (a := 10) (b := 9) (num := 152003) (den := 10 ^ 6)
      (by decide) (by decide) (by decide) (by decide +kernel)
    have h2 := dec_logb2_gt_of_nat (a := 20) (b := 11) (num := 862496) (den := 10 ^ 6)
      (by decide) (by decide) (by decide) (by decide +kernel)
    have he1 : -Real.logb 2 (45 / 100 : ℝ) = 1 + Real.logb 2 ((10 : ℝ) / 9) := by
      have hinv : -Real.logb 2 (45 / 100 : ℝ) = Real.logb 2 (2 * ((10 : ℝ) / 9)) := by
        unfold Real.logb; rw [← neg_div, ← Real.log_inv]; norm_num
      rw [hinv, Real.logb_mul (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)]
    have he2 : -Real.logb 2 (1 - 45 / 100 : ℝ) = Real.logb 2 ((20 : ℝ) / 11) := by
      unfold Real.logb; rw [← neg_div, ← Real.log_inv]; norm_num
    unfold binEntropy; dsimp [cut]
    rw [he1, he2]; norm_num at h1 h2 ⊢; linarith
  have hh2_soft : binEntropy (4572 / 10000 : ℝ) < (994709 : ℝ) / 10 ^ 6 := by
    have h1 := dec_logb2_lt_of_nat (a := 1250) (b := 1143) (num := 129103) (den := 10 ^ 6)
      (by decide) (by decide) (by decide) (by decide +kernel)
    have h2 := dec_logb2_lt_of_nat (a := 2500) (b := 1357) (num := 881508) (den := 10 ^ 6)
      (by decide) (by decide) (by decide) (by decide +kernel)
    have he1 : -Real.logb 2 (4572 / 10000 : ℝ) = 1 + Real.logb 2 ((1250 : ℝ) / 1143) := by
      have hinv : -Real.logb 2 (4572 / 10000 : ℝ) = Real.logb 2 (2 * ((1250 : ℝ) / 1143)) := by
        unfold Real.logb; rw [← neg_div, ← Real.log_inv]; norm_num
      rw [hinv, Real.logb_mul (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)]
    have he2 : -Real.logb 2 (1 - 4572 / 10000 : ℝ) = Real.logb 2 ((2500 : ℝ) / 1357) := by
      unfold Real.logb; rw [← neg_div, ← Real.log_inv]; norm_num
    unfold binEntropy
    rw [he1, he2]; norm_num at h1 h2 ⊢; linarith
  have hdir : H_base - H_min + t_hi * δ < 3001 / 10 ^ 8 := by
    dsimp [H_base, H_min, θ, t_hi, δ]; norm_num
  have hfar : (H_base - H_min + (1 - τ_lo - δ) * cut * Real.logb 2 z -
      (H_base + t_lo - t_base) * δ) / 2 < 2932 / 10 ^ 8 := by
    dsimp [H_base, H_min, θ, t_lo, t_base, δ, τ_lo, cut]
    linarith [hlz_hi]
  have hcls : (2 * (H_base - H_min) + H_base * τ_hi + (t_hi - t_lo) * δ -
      (1 - τ_hi - δ) * binEntropy cut) / 2 < 0 := by
    dsimp [H_base, H_min, θ, t_lo, t_hi, δ, τ_hi]
    linarith [hh2_45]
  refine ⟨ht10, ht12, hdir, hfar, hcls, ?_⟩
  refine ⟨by dsimp [θ, t_base]; norm_num, ?_⟩
  intro dl hdl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdl
  rcases hdl with rfl | rfl | rfl
  · have hmax : max (0 : ℝ) (-(1 / 10 ^ 9)) = 0 := max_eq_left (by norm_num)
    rw [hmax]; dsimp [θ, H_base, t_base]; constructor <;> linarith [hlz_lo, hh2_soft]
  · have hmax : max (0 : ℝ) 0 = 0 := max_self 0
    rw [hmax]; dsimp [θ, H_base, t_base]; constructor <;> linarith [hlz_lo, hh2_soft]
  · have hmax : max (0 : ℝ) (24167 / 10 ^ 8) = 24167 / 10 ^ 8 := max_eq_right (by norm_num)
    rw [hmax]; dsimp [θ, H_base, t_base]; constructor <;> linarith [hlz_lo, hh2_soft]

/-! ## 5. Propositions 11 & 12 Unconditional: Scale Benchmarks, Odd-Offset `T_c` Transfer, & Cycles -/

/-- **Proposition 11 (`prop:scales`):** All four ineffective Subspace scale benchmarks:
1. Ball-silence floor `k > 8 × 10^9` bits for all reals `δ_S > 0`, `N > 0`, and `k` satisfying `δ_S log_2 N < 10^{-9} k` and `log_2 N ≥ 8 / δ_S`;
2. Stage-1 counting witness at `k = 36,000,000,000`, `s = 22,713,482,485` (margin `∈ (0.1495, 0.1496)`);
3. `δ = 0` upper-bound persistence `2^{10^{-9} k} < 12 k` at `k = 3.8 × 10^{10}`;
4. Numerical arithmetic inequalities at `k = 5.5 × 10^{10}` (`δ_S = 1.48 × 10^{-10}`, exact norm)
   and `k = 1.5 × 10^{11}` (`δ_S = 5.4 × 10^{-11}`, generic norm); these certify the stated
   arithmetic conditions rather than an explicit onset threshold of the asymptotic wrap-separation
   theorem (whose height cutoff `H₀` in `SchlickeweiFivePlaceSubspace` remains existential). -/
theorem subspace_scale_benchmarks :
    -- (i) Ball-silence floor ~8 × 10^9 bits
    (∀ δ_S N k : ℝ, 0 < δ_S → 0 < N →
      δ_S * Real.logb 2 N < (1 / 10 ^ 9 : ℝ) * k →
      8 / δ_S ≤ Real.logb 2 N → (8 * 10 ^ 9 : ℝ) < k) ∧
    -- (ii) Stage-1 counting witness at k = 3.6 × 10^{10}, s = 22,713,482,485
    (let k_w : ℝ := 36000000000
     let s_w : ℝ := 22713482485
     let η₁ : ℝ := 1 / (2 * 10 ^ 6)
     let ε : ℝ := 1 / 10 ^ 9
     s_w * Real.logb 2 3 < (1 + η₁) * k_w ∧
     (1 + η₁) * k_w < (s_w + 1) * Real.logb 2 3 ∧
     (1495 : ℝ) / 10000 <
       Real.logb 2 (((199 : ℝ) / 100) ^ 2 * (3 * k_w / 4)) + s_w * Real.logb 2 3 +
         ε * k_w - (k_w + 18072) ∧
     Real.logb 2 (((199 : ℝ) / 100) ^ 2 * (3 * k_w / 4)) + s_w * Real.logb 2 3 +
         ε * k_w - (k_w + 18072) < (1496 : ℝ) / 10000) ∧
    -- (ii') δ = 0 persistence check 2^{ε k} < 12 k at k = 3.8 × 10^{10}
    ((2 : ℝ) ^ ((1 / 10 ^ 9 : ℝ) * 38000000000) < 12 * 38000000000) ∧
    -- (iii) Numerical arithmetic inequalities at k = 5.5 × 10^{10} & k = 1.5 × 10^{11}
    (let ε : ℝ := 1 / 10 ^ 9
     let η : ℝ := 5627 / 10 ^ 7
     let k₅₅ : ℝ := 55000000000
     let ds₅₅ : ℝ := 148 / 10 ^ 12
     let k₁₅₀ : ℝ := 150000000000
     let ds₁₅₀ : ℝ := 54 / 10 ^ 12
     Real.logb 2 (96 * k₅₅) < (ε - (3 / 2 + η) * ds₅₅) * k₅₅ ∧
     8 / ds₅₅ < (1 - ε) * k₅₅ ∧
     Real.logb 2 (96 * k₁₅₀) < (ε - (2 + η) * ds₁₅₀) * k₁₅₀ ∧
     8 / ds₁₅₀ < (1 - ε) * k₁₅₀) := by
  have hln2 := prime_logs_23d.1
  have hln3 := prime_logs_23d.2.1
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_3_lo : (1584962500721156 : ℝ) / 10 ^ 15 < Real.logb 2 3 := by
    unfold Real.logb; rw [lt_div_iff₀ hln2_pos]
    have h1 := mul_lt_mul_of_pos_left hln2.2 (by positivity : (0 : ℝ) < 1584962500721156 / 10 ^ 15)
    norm_num at h1 hln3 ⊢; linarith [hln3.1]
  have hlog2_3_hi : Real.logb 2 3 < (1584962500721157 : ℝ) / 10 ^ 15 := by
    unfold Real.logb; rw [div_lt_iff₀ hln2_pos]
    have h1 := mul_lt_mul_of_pos_left hln2.1 (by positivity : (0 : ℝ) < 1584962500721157 / 10 ^ 15)
    norm_num at h1 hln3 ⊢; linarith [hln3.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (i) Ball silence floor
    intro δ_S N k hδ _ hdec hball
    have hmul := mul_le_mul_of_nonneg_left hball hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at hmul
    linarith
  · -- (ii) Counting witness at k = 3.6 × 10^{10}
    have hfac_eq : ((199 : ℝ) / 100) ^ 2 * (3 * 36000000000 / 4) =
        ((2 : ℝ) ^ (35 : ℕ)) * 3 * ((106922700000 : ℝ) / 103079215104) := by norm_num
    have hlog_fac_eq : Real.logb 2 (((199 : ℝ) / 100) ^ 2 * (3 * 36000000000 / 4)) =
        35 + Real.logb 2 3 + Real.logb 2 ((106922700000 : ℝ) / 103079215104) := by
      rw [hfac_eq, Real.logb_mul (by positivity) (by norm_num),
        Real.logb_mul (by positivity) (by norm_num),
        Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      ring
    have hrem_lo := dec_logb2_gt_of_nat (a := 106922700000) (b := 103079215104)
      (num := 52814) (den := 10 ^ 6) (by decide) (by decide) (by decide) (by decide +kernel)
    have hrem_hi := dec_logb2_lt_of_nat (a := 106922700000) (b := 103079215104)
      (num := 52815) (den := 10 ^ 6) (by decide) (by decide) (by decide) (by decide +kernel)
    dsimp only
    rw [hlog_fac_eq]
    norm_num at hlog2_3_lo hlog2_3_hi hrem_lo hrem_hi ⊢
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · -- (ii') k = 3.8 × 10^{10}: 2^38 < 12 * 3.8e10
    have hexp : (1 / 10 ^ 9 : ℝ) * 38000000000 = (38 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    norm_num
  · -- (iii) Numerical arithmetic inequalities at k = 5.5 × 10^{10} & k = 1.5 × 10^{11}
    have h55_eq : Real.logb 2 (96 * (55000000000 : ℝ)) =
        42 + Real.logb 2 ((5280000000000 : ℝ) / 4398046511104) := by
      have hm : (96 : ℝ) * 55000000000 = (2 : ℝ) ^ (42 : ℕ) * ((5280000000000 : ℝ) / 4398046511104) := by
        norm_num
      rw [hm, Real.logb_mul (by positivity) (by norm_num), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      ring
    have h55_hi := dec_logb2_lt_of_nat (a := 5280000000000) (b := 4398046511104)
      (num := 2637) (den := 10 ^ 4) (by decide) (by decide) (by decide) (by decide +kernel)
    have h150_eq : Real.logb 2 (96 * (150000000000 : ℝ)) =
        43 + Real.logb 2 ((14400000000000 : ℝ) / 8796093022208) := by
      have hm : (96 : ℝ) * 150000000000 = (2 : ℝ) ^ (43 : ℕ) * ((14400000000000 : ℝ) / 8796093022208) := by
        norm_num
      rw [hm, Real.logb_mul (by positivity) (by norm_num), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      ring
    have h150_hi := dec_logb2_lt_of_nat (a := 14400000000000) (b := 8796093022208)
      (num := 7112) (den := 10 ^ 4) (by decide) (by decide) (by decide) (by decide +kernel)
    dsimp only
    refine ⟨?_, by norm_num, ?_, by norm_num⟩
    · rw [h55_eq]; norm_num at h55_hi ⊢; linarith
    · rw [h150_eq]; norm_num at h150_hi ⊢; linarith

/-! ### 5.1. Odd-Offset Decimal Family `T_c` (positive integer `c ≡ 1 (mod 10)`) -/

theorem Tc_one_eq_T10 : Tc 1 = T10 := rfl

theorem decMultC_one_eq_decMult (k n : ℕ) : decMultC 1 k n = decMult k n := by
  induction k with
  | zero => rfl
  | succ k ih => unfold decMultC decMult; rw [ih, Tc_one_eq_T10]

theorem decOffsetC_one_eq_decOffset (k n : ℕ) : decOffsetC 1 k n = decOffset k n := by
  induction k with
  | zero => rfl
  | succ k ih => unfold decOffsetC decOffset; rw [ih, Tc_one_eq_T10]

theorem decParityWordC_one_eq (k n : ℕ) : decParityWordC 1 k n = decParityWord k n := rfl

theorem two_mul_Tc_eq {c : ℕ} (hc : c % 10 = 1) (n : ℕ) :
    2 * Tc c n = branchMult (chartOf n) (decStepParity n) * n +
      if decStepParity n then c else 0 := by
  by_cases h : n % 2 = 0
  · have hp : decStepParity n = false := by simp [decStepParity, h]
    rw [hp]; simp only [Tc, h, ↓reduceIte, branchMult, Bool.false_eq_true, one_mul, add_zero]; omega
  · have hodd : n % 2 = 1 := by omega
    have hp : decStepParity n = true := by simp [decStepParity, hodd]
    have hmod10 := oddDigit_eq_mod_ten hodd
    have hda := oddDigit_odd (chartOf n)
    have hc_odd : c % 2 = 1 := by omega
    have hev : (oddDigit (chartOf n) * n + c) % 2 = 0 := by
      have : (oddDigit (chartOf n) * n) % 2 = 1 := by rw [Nat.mul_mod, hda, hodd]
      omega
    rw [hp]; simp only [Tc, h, ↓reduceIte, branchMult, hmod10]; omega

theorem chartOf_Tc {c : ℕ} (hc : c % 10 = 1) (n : ℕ) :
    chartOf (Tc c n) = stepChart (chartOf n) (decStepParity n) := by
  have h2 := two_mul_Tc_eq hc n
  by_cases h : n % 2 = 0
  · have hp : decStepParity n = false := by simp [decStepParity, h]
    rw [hp] at h2 ⊢
    simp only [stepChart, Bool.false_eq_true, ↓reduceIte, branchMult, one_mul, add_zero] at h2 ⊢
    ext; unfold chartOf evenChart; dsimp only; omega
  · have hodd : n % 2 = 1 := by omega
    have hp : decStepParity n = true := by simp [decStepParity, hodd]
    rw [hp] at h2 ⊢
    simp only [stepChart, ↓reduceIte, branchMult] at h2 ⊢
    ext; unfold chartOf oddChart; dsimp only
    have hc5 : c % 5 = 1 := by omega
    have hmul : (oddDigit (chartOf n) * n + c) % 5 =
        (oddDigit (chartOf n) * (n % 5) + 1) % 5 := by
      rw [Nat.add_mod, Nat.mul_mod, hc5]
      conv_rhs => rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    have h3 : (3 * (2 * Tc c n)) % 5 = Tc c n % 5 := by omega
    have h3' : (3 * (oddDigit (chartOf n) * n + c)) % 5 =
        (3 * (oddDigit (chartOf n) * (n % 5) + 1)) % 5 := by
      rw [Nat.mul_mod, hmul, ← Nat.mul_mod]
    rw [← h3, h2, h3']; rfl

theorem decMultC_odd (c k n : ℕ) : decMultC c k n % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => unfold decMultC; rw [Nat.mul_mod, ih, branchMult_odd]

theorem decMultC_pos (c k n : ℕ) : 0 < decMultC c k n := by
  have := decMultC_odd c k n; omega

/-- **Odd-offset `T_c` `k`-step affine formula (positive integer `c ≡ 1 (mod 10)`):**
`2^k · (Tc c)^[k] n = decMultC c k n · n + c · decOffsetC c k n`. -/
theorem two_pow_mul_iterate_Tc {c : ℕ} (hc : c % 10 = 1) (k n : ℕ) :
    2 ^ k * (Tc c)^[k] n = decMultC c k n * n + c * decOffsetC c k n := by
  induction k with
  | zero => simp [decMultC, decOffsetC]
  | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ, mul_assoc, two_mul_Tc_eq hc]
      unfold decMultC decOffsetC
      set a := branchMult (chartOf ((Tc c)^[k] n)) (decStepParity ((Tc c)^[k] n))
      set b := if decStepParity ((Tc c)^[k] n) then c else 0
      have h1 : 2 ^ k * (a * (Tc c)^[k] n + b) = a * (2 ^ k * (Tc c)^[k] n) + 2 ^ k * b := by ring
      rw [h1, ih]
      cases hp : decStepParity ((Tc c)^[k] n)
      · simp only [b, hp, Bool.false_eq_true, ↓reduceIte]; ring
      · simp only [b, hp, ↓reduceIte]; ring

theorem iterate_Tc_add_five_mul_two_pow {c : ℕ} (hc : c % 10 = 1) (k n q : ℕ) :
    (Tc c)^[k] (n + 5 * 2 ^ k * q) = (Tc c)^[k] n + 5 * decMultC c k n * q ∧
    (∀ j : Fin k, decStepParity ((Tc c)^[j.val] (n + 5 * 2 ^ k * q)) =
      decStepParity ((Tc c)^[j.val] n)) := by
  induction k generalizing q with
  | zero => refine ⟨by simp [decMultC], fun j => Fin.elim0 j⟩
  | succ k ih =>
      have hrewrite : n + 5 * 2 ^ (k + 1) * q = n + 5 * 2 ^ k * (2 * q) := by rw [pow_succ]; ring
      rw [hrewrite]
      obtain ⟨hiter, hbits⟩ := ih (2 * q)
      have hpar_k : decStepParity ((Tc c)^[k] (n + 5 * 2 ^ k * (2 * q))) =
          decStepParity ((Tc c)^[k] n) := by
        rw [hiter]; unfold decStepParity
        have hev : ((Tc c)^[k] n + 5 * decMultC c k n * (2 * q)) % 2 = (Tc c)^[k] n % 2 := by
          rw [show 5 * decMultC c k n * (2 * q) = 2 * (5 * decMultC c k n * q) by ring]; omega
        rw [hev]
      have hchart_k : chartOf ((Tc c)^[k] (n + 5 * 2 ^ k * (2 * q))) = chartOf ((Tc c)^[k] n) := by
        rw [hiter]
        have : (Tc c)^[k] n + 5 * decMultC c k n * (2 * q) =
            (Tc c)^[k] n + 5 * (decMultC c k n * (2 * q)) := by ring
        rw [this, chartOf_add_five_mul]
      have hstep : (Tc c)^[k + 1] (n + 5 * 2 ^ k * (2 * q)) =
          (Tc c)^[k + 1] n + 5 * decMultC c (k + 1) n * q := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        set a := branchMult (chartOf ((Tc c)^[k] n)) (decStepParity ((Tc c)^[k] n))
        have h2a := two_mul_Tc_eq hc ((Tc c)^[k] (n + 5 * 2 ^ k * (2 * q)))
        have h2b := two_mul_Tc_eq hc ((Tc c)^[k] n)
        rw [hchart_k, hpar_k, hiter] at h2a
        change 2 * Tc c ((Tc c)^[k] n + 5 * decMultC c k n * (2 * q)) =
            a * ((Tc c)^[k] n + 5 * decMultC c k n * (2 * q)) +
              if decStepParity ((Tc c)^[k] n) then c else 0 at h2a
        change 2 * Tc c ((Tc c)^[k] n) =
            a * (Tc c)^[k] n + if decStepParity ((Tc c)^[k] n) then c else 0 at h2b
        have hmul_succ : decMultC c (k + 1) n = decMultC c k n * a := rfl
        rw [hmul_succ, hiter]
        have h2eq : 2 * Tc c ((Tc c)^[k] n + 5 * decMultC c k n * (2 * q)) =
            2 * (Tc c ((Tc c)^[k] n) + 5 * (decMultC c k n * a) * q) := by
          have hadd : a * ((Tc c)^[k] n + 5 * decMultC c k n * (2 * q)) +
              (if decStepParity ((Tc c)^[k] n) then c else 0) =
              (a * (Tc c)^[k] n + if decStepParity ((Tc c)^[k] n) then c else 0) +
                2 * (5 * (decMultC c k n * a) * q) := by ring
          calc 2 * Tc c ((Tc c)^[k] n + 5 * decMultC c k n * (2 * q))
              = a * ((Tc c)^[k] n + 5 * decMultC c k n * (2 * q)) +
                  (if decStepParity ((Tc c)^[k] n) then c else 0) := h2a
            _ = (a * (Tc c)^[k] n + if decStepParity ((Tc c)^[k] n) then c else 0) +
                  2 * (5 * (decMultC c k n * a) * q) := hadd
            _ = 2 * Tc c ((Tc c)^[k] n) + 2 * (5 * (decMultC c k n * a) * q) := by rw [← h2b]
            _ = 2 * (Tc c ((Tc c)^[k] n) + 5 * (decMultC c k n * a) * q) := by ring
        omega
      refine ⟨hstep, fun j => ?_⟩
      by_cases hjk : j.val < k
      · exact hbits ⟨j.val, hjk⟩
      · have hj_eq : j.val = k := by omega
        rw [hj_eq]; exact hpar_k

theorem Tc_mod_five_two_pow_eq {c : ℕ} (hc : c % 10 = 1) {k n₁ n₂ : ℕ}
    (hch : chartOf n₁ = chartOf n₂) (hw : decParityWordC c k n₁ = decParityWordC c k n₂) :
    n₁ % (5 * 2 ^ k) = n₂ % (5 * 2 ^ k) := by
  have hmod5 : n₁ % 5 = n₂ % 5 := congrArg Fin.val hch
  have hmod2 : ∀ j ≤ k, n₁ % (2 ^ j) = n₂ % (2 ^ j) := by
    intro j hj
    induction j with
    | zero => simp only [pow_zero, Nat.mod_one]
    | succ j ih =>
        have hprev := ih (by omega)
        have h5j : n₁ % (5 * 2 ^ j) = n₂ % (5 * 2 ^ j) := by
          have hcop : Nat.Coprime 5 (2 ^ j) := Nat.Coprime.pow_right j (by decide)
          exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod5, hprev⟩
        set r := n₁ % (5 * 2 ^ j)
        set q₁ := n₁ / (5 * 2 ^ j)
        set q₂ := n₂ / (5 * 2 ^ j)
        have hn1 : n₁ = r + 5 * 2 ^ j * q₁ := by
          dsimp [r, q₁]; rw [add_comm]; exact (Nat.div_add_mod n₁ (5 * 2 ^ j)).symm
        have hn2 : n₂ = r + 5 * 2 ^ j * q₂ := by
          rw [show r = n₂ % (5 * 2 ^ j) from h5j]; dsimp [q₂]
          rw [add_comm]; exact (Nat.div_add_mod n₂ (5 * 2 ^ j)).symm
        have hj_eq : decStepParity ((Tc c)^[j] n₁) = decStepParity ((Tc c)^[j] n₂) :=
          congrFun hw ⟨j, hj⟩
        rw [hn1, hn2, (iterate_Tc_add_five_mul_two_pow hc j r q₁).1,
          (iterate_Tc_add_five_mul_two_pow hc j r q₂).1] at hj_eq
        have h5odd : (5 * decMultC c j r) % 2 = 1 := by rw [Nat.mul_mod, decMultC_odd]
        have hqmod : q₁ % 2 = q₂ % 2 := by
          unfold decStepParity at hj_eq
          have hq1 : ((Tc c)^[j] r + 5 * decMultC c j r * q₁) % 2 = ((Tc c)^[j] r % 2 + q₁ % 2) % 2 := by
            rw [Nat.add_mod, Nat.mul_mod (5 * decMultC c j r), h5odd, one_mul, Nat.mod_mod]
          have hq2 : ((Tc c)^[j] r + 5 * decMultC c j r * q₂) % 2 = ((Tc c)^[j] r % 2 + q₂ % 2) % 2 := by
            rw [Nat.add_mod, Nat.mul_mod (5 * decMultC c j r), h5odd, one_mul, Nat.mod_mod]
          rw [hq1, hq2] at hj_eq
          have hiff : (((Tc c)^[j] r % 2 + q₁ % 2) % 2 = 1) ↔ (((Tc c)^[j] r % 2 + q₂ % 2) % 2 = 1) := by
            constructor <;> intro h
            · have : ((((Tc c)^[j] r % 2 + q₁ % 2) % 2 == 1) : Bool) = true := beq_iff_eq.mpr h
              rw [hj_eq] at this; exact beq_iff_eq.mp this
            · have : ((((Tc c)^[j] r % 2 + q₂ % 2) % 2 == 1) : Bool) = true := beq_iff_eq.mpr h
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
          rw [h1', h2', hqmod, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
        have hdvd : 2 ^ (j + 1) ∣ 5 * 2 ^ (j + 1) := ⟨5, by ring⟩
        rw [← Nat.mod_mod_of_dvd n₁ hdvd, ← Nat.mod_mod_of_dvd n₂ hdvd, h5_2j1]
  have hcop : Nat.Coprime 5 (2 ^ k) := Nat.Coprime.pow_right k (by decide)
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod5, hmod2 k le_rfl⟩

/-- **Exact `T_c` 5-chart coding bijection modulo `5 · 2^k` for every positive integer `c ≡ 1 (mod 10)`.** -/
theorem Tc_coding_bijective {c : ℕ} (hc : c % 10 = 1) (k : ℕ) :
    Function.Bijective (fun x : Fin (5 * 2 ^ k) => (chartOf x.val, decParityWordC c k x.val)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hmod := Tc_mod_five_two_pow_eq hc (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
    rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hmod
    exact Fin.ext hmod
  · simp [Fintype.card_fin, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool]

/-- **Exact `T_c` never-dropping multiplier floor (positive integer `c ≡ 1 (mod 10)`):** for `ε > 0` and `n ≥ 1`, if
`(Tc c)^[r] n ≥ n` for `0 ≤ r ≤ j` and `n ≥ c / (2^ε - 1)`, then `decMultC c r n ≥ 2^{(1 - ε) r}` for `0 ≤ r ≤ j`. -/
theorem Tc_mult_floor_of_never_drops {c n j : ℕ} {ε : ℝ}
    (hc : c % 10 = 1) (hn : 1 ≤ n) (hε : 0 < ε)
    (hbig : (c : ℝ) / ((2 : ℝ) ^ ε - 1) ≤ (n : ℝ))
    (hnd : ∀ r ≤ j, n ≤ (Tc c)^[r] n) :
    ∀ r ≤ j, (2 : ℝ) ^ ((1 - ε) * (r : ℝ)) ≤ (decMultC c r n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2eps_gt1 : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hε
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ ε - 1 := sub_pos.mpr h2eps_gt1
  have hstep_le : (1 : ℝ) + (c : ℝ) / (n : ℝ) ≤ (2 : ℝ) ^ ε := by
    have h1 : (c : ℝ) / (n : ℝ) ≤ (2 : ℝ) ^ ε - 1 := by
      rw [div_le_iff₀ hn_pos]
      have hmul := mul_le_mul_of_nonneg_left hbig hden_pos.le
      rw [mul_div_cancel₀ _ hden_pos.ne'] at hmul
      linarith
    linarith
  have htelesc : ∀ r ≤ j,
      (2 : ℝ) ^ r * ((Tc c)^[r] n : ℝ) ≤
        (decMultC c r n : ℝ) * (n : ℝ) * (1 + (c : ℝ) / (n : ℝ)) ^ r := by
    intro r
    induction r with
    | zero => intro _; simp [decMultC]
    | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        have hxr_ge : (n : ℝ) ≤ ((Tc c)^[r] n : ℝ) := by exact_mod_cast hnd r (by omega)
        have h2eq : (2 : ℝ) * ((Tc c)^[r + 1] n : ℝ) =
            (branchMult (chartOf ((Tc c)^[r] n)) (decStepParity ((Tc c)^[r] n)) : ℝ) *
              ((Tc c)^[r] n : ℝ) + (if decStepParity ((Tc c)^[r] n) then (c : ℝ) else 0) := by
          rw [Function.iterate_succ_apply']
          have hnat := two_mul_Tc_eq hc ((Tc c)^[r] n)
          cases hp : decStepParity ((Tc c)^[r] n) <;>
            simp only [hp, Bool.false_eq_true, ↓reduceIte] at hnat ⊢ <;> exact_mod_cast hnat
        set A : ℕ := branchMult (chartOf ((Tc c)^[r] n)) (decStepParity ((Tc c)^[r] n))
        have hA_ge1 : (1 : ℝ) ≤ (A : ℝ) := by
          exact_mod_cast branchMult_pos (chartOf ((Tc c)^[r] n)) (decStepParity ((Tc c)^[r] n))
        have hstep_ineq :
            (2 : ℝ) * ((Tc c)^[r + 1] n : ℝ) ≤
              (A : ℝ) * ((Tc c)^[r] n : ℝ) * (1 + (c : ℝ) / (n : ℝ)) := by
          rw [h2eq]
          have hc_le : (c : ℝ) ≤ (A : ℝ) * ((Tc c)^[r] n : ℝ) * ((c : ℝ) / (n : ℝ)) := by
            have h1 : (n : ℝ) ≤ (A : ℝ) * ((Tc c)^[r] n : ℝ) := by nlinarith
            have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
            calc (c : ℝ) = (n : ℝ) * ((c : ℝ) / (n : ℝ)) := by field_simp [hn_pos.ne']
              _ ≤ (A : ℝ) * ((Tc c)^[r] n : ℝ) * ((c : ℝ) / (n : ℝ)) :=
                  mul_le_mul_of_nonneg_right h1 (div_nonneg hc0 hn_pos.le)
          have hadd : (A : ℝ) * ((Tc c)^[r] n : ℝ) * (1 + (c : ℝ) / (n : ℝ)) =
              (A : ℝ) * ((Tc c)^[r] n : ℝ) + (A : ℝ) * ((Tc c)^[r] n : ℝ) * ((c : ℝ) / (n : ℝ)) := by ring
          rw [hadd]
          split_ifs
          · linarith
          · have : 0 ≤ (A : ℝ) * ((Tc c)^[r] n : ℝ) * ((c : ℝ) / (n : ℝ)) := by positivity
            linarith
        have hmult_succ : (decMultC c (r + 1) n : ℝ) = (decMultC c r n : ℝ) * (A : ℝ) := by
          rw [show decMultC c (r + 1) n = decMultC c r n * A from rfl, Nat.cast_mul]
        rw [hmult_succ, pow_succ, pow_succ]
        calc
          (2 : ℝ) ^ r * 2 * ((Tc c)^[r + 1] n : ℝ)
            = (2 : ℝ) ^ r * (2 * ((Tc c)^[r + 1] n : ℝ)) := by ring
          _ ≤ (2 : ℝ) ^ r * ((A : ℝ) * ((Tc c)^[r] n : ℝ) * (1 + (c : ℝ) / (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hstep_ineq (by positivity)
          _ = (A : ℝ) * ((2 : ℝ) ^ r * ((Tc c)^[r] n : ℝ)) * (1 + (c : ℝ) / (n : ℝ)) := by ring
          _ ≤ (A : ℝ) * ((decMultC c r n : ℝ) * (n : ℝ) * (1 + (c : ℝ) / (n : ℝ)) ^ r) *
                (1 + (c : ℝ) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprev (by linarith)) (by positivity)
          _ = (decMultC c r n : ℝ) * (A : ℝ) * (n : ℝ) *
                ((1 + (c : ℝ) / (n : ℝ)) ^ r * (1 + (c : ℝ) / (n : ℝ))) := by ring
  intro r hr
  have ht := htelesc r hr
  have hge_n : (n : ℝ) ≤ ((Tc c)^[r] n : ℝ) := by exact_mod_cast hnd r hr
  have hlhs : (2 : ℝ) ^ r * (n : ℝ) ≤ (2 : ℝ) ^ r * ((Tc c)^[r] n : ℝ) :=
    mul_le_mul_of_nonneg_left hge_n (by positivity)
  have hrpow : (1 + (c : ℝ) / (n : ℝ)) ^ r ≤ (2 : ℝ) ^ (ε * (r : ℝ)) := by
    have h1 := pow_le_pow_left₀ (by positivity) hstep_le r
    have h2 : ((2 : ℝ) ^ ε) ^ r = (2 : ℝ) ^ (ε * (r : ℝ)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ε) r, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rwa [h2] at h1
  have hcomb := hlhs.trans (ht.trans (mul_le_mul_of_nonneg_left hrpow (by positivity)))
  have hcancel : (2 : ℝ) ^ r ≤ (decMultC c r n : ℝ) * (2 : ℝ) ^ (ε * (r : ℝ)) := by
    have hrew : (decMultC c r n : ℝ) * (n : ℝ) * (2 : ℝ) ^ (ε * (r : ℝ)) =
        ((decMultC c r n : ℝ) * (2 : ℝ) ^ (ε * (r : ℝ))) * (n : ℝ) := by ring
    rw [hrew] at hcomb
    exact le_of_mul_le_mul_right hcomb hn_pos
  have hdiv : (2 : ℝ) ^ r / (2 : ℝ) ^ (ε * (r : ℝ)) ≤ (decMultC c r n : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr hcancel
  have hexp : (2 : ℝ) ^ r / (2 : ℝ) ^ (ε * (r : ℝ)) = (2 : ℝ) ^ ((1 - ε) * (r : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  rwa [hexp] at hdiv

/-- **Exact `T_c` carry-transition invariance (`c` an odd integer):**
For odd `D`, `M`, `A`, `B`, dividing `D y = M x + c E` by odd `c` leaves the tracked 2-adic slope `s = (M D) mod 4` and
flip bit `f = (E D) mod 2` obeying the EXACT same transition law as `c = 1`. -/
theorem Tc_affine_step_carry_transition {c D M E x y x' y' A B a b : ℤ}
    (hc : c % 2 = 1) (hD : D % 2 = 1) (hM : M % 2 = 1) (hA : A % 2 = 1) (hB : B % 2 = 1)
    (hrel : D * y = M * x + c * E)
    (hx : 2 * x' = A * x + c * a) (hy : 2 * y' = B * y + c * b) :
    let D' : ℤ := D * A
    let M' : ℤ := M * B
    let num : ℤ := A * B * E + D * A * b - M * B * a
    let E' : ℤ := num / 2
    let s : ℤ := (M * D) % 4
    let o : ℤ := (E * D) % 4
    let s' : ℤ := (s * B * A) % 4
    b % 2 = (a + E) % 2 ∧
    D' % 2 = 1 ∧ M' % 2 = 1 ∧ num % 2 = 0 ∧
    D' * y' = M' * x' + c * E' ∧
    (M' * D') % 4 = s' ∧
    (B * o + b - s' * a) % 2 = 0 ∧
    (E' * D') % 2 = ((B * o + b - s' * a) / 2) % 2 := by
  intro D' M' num E' s o s'
  have hb : b % 2 = (a + E) % 2 := by
    have hax : (A * x) % 2 = x % 2 := by rw [Int.mul_emod, hA, one_mul, Int.emod_emod]
    have hca : (c * a) % 2 = a % 2 := by rw [Int.mul_emod, hc, one_mul, Int.emod_emod]
    have hby : (B * y) % 2 = y % 2 := by rw [Int.mul_emod, hB, one_mul, Int.emod_emod]
    have hcb : (c * b) % 2 = b % 2 := by rw [Int.mul_emod, hc, one_mul, Int.emod_emod]
    have hdy : (D * y) % 2 = y % 2 := by rw [Int.mul_emod, hD, one_mul, Int.emod_emod]
    have hmx : (M * x) % 2 = x % 2 := by rw [Int.mul_emod, hM, one_mul, Int.emod_emod]
    have hce : (c * E) % 2 = E % 2 := by rw [Int.mul_emod, hc, one_mul, Int.emod_emod]
    have hx_mod : (A * x + c * a) % 2 = 0 := by rw [← hx]; omega
    have hy_mod : (B * y + c * b) % 2 = 0 := by rw [← hy]; omega
    have hrel_mod : (D * y) % 2 = (M * x + c * E) % 2 := congrArg (· % 2) hrel
    rw [Int.add_emod, hax, hca] at hx_mod
    rw [Int.add_emod, hby, hcb] at hy_mod
    rw [hdy, Int.add_emod, hmx, hce] at hrel_mod
    omega
  have hD' : D' % 2 = 1 := by dsimp [D']; rw [Int.mul_emod, hD, hA]; norm_num
  have hM' : M' % 2 = 1 := by dsimp [M']; rw [Int.mul_emod, hM, hB]; norm_num
  have hnum_even : num % 2 = 0 := by
    have ha1 : (A * B * E) % 2 = E % 2 := by
      rw [Int.mul_emod (A * B), Int.mul_emod A, hA, hB]; omega
    have ha2 : (D * A * b) % 2 = b % 2 := by
      rw [Int.mul_emod (D * A), Int.mul_emod D, hD, hA]; omega
    have ha3 : (M * B * a) % 2 = a % 2 := by
      rw [Int.mul_emod (M * B), Int.mul_emod M, hM, hB]; omega
    dsimp [num]; omega
  have hrel' : D' * y' = M' * x' + c * E' := by
    have h2E' : 2 * E' = num := by dsimp [E']; omega
    have h2eq : 2 * (D' * y') = 2 * (M' * x' + c * E') := by
      calc 2 * (D' * y') = D * A * (2 * y') := by dsimp [D']; ring
        _ = D * A * (B * y + c * b) := by rw [hy]
        _ = A * B * (D * y) + c * (D * A * b) := by ring
        _ = A * B * (M * x + c * E) + c * (D * A * b) := by rw [hrel]
        _ = M * B * (A * x + c * a) + c * num := by dsimp [num]; ring
        _ = M * B * (2 * x') + c * (2 * E') := by rw [← hx, h2E']
        _ = 2 * (M' * x' + c * E') := by dsimp [M']; ring
    linarith
  have hs'_eq : (M' * D') % 4 = s' := by
    dsimp [M', D', s', s]
    have hcomm : M * B * (D * A) = (M * D) * B * A := by ring
    rw [hcomm]; simp [Int.mul_emod]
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
      have h1' : ((A * A) * B) % 4 = B % 4 := by rw [Int.mul_emod, hAA, one_mul, Int.emod_emod]
      rw [Int.mul_emod ((A * A) * B), h1', Int.mul_emod B, Int.emod_emod]
    have hterm2 : ((D' * D') * b) % 4 = b % 4 := by rw [Int.mul_emod, hDD, one_mul, Int.emod_emod]
    have hterm3 : ((M' * D') * a) % 4 = (s' * a) % 4 := by simp [Int.mul_emod, hs'_eq]
    omega
  have hshift_even : (B * o + b - s' * a) % 2 = 0 := by
    have : (2 * (E' * D')) % 4 = 0 ∨ (2 * (E' * D')) % 4 = 2 := by omega
    omega
  have hnext_f : (E' * D') % 2 = ((B * o + b - s' * a) / 2) % 2 := by omega
  exact ⟨hb, hD', hM', hnum_even, hrel', hs'_eq, hshift_even, hnext_f⟩

/-- **Explicit cycles of `T_1`, `T_21`, and `T_31` (Proposition 12, `prop:tc-transfer`):**
- `T_1`: fixed point `(1)` and 4-cycle `(5, 13, 20, 10)`.
- `T_21`: fixed point `(21)`, non-scaled 6-cycle `(1, 11, 16, 8, 4, 2)`, and 4-cycle `(9, 51, 36, 18)`.
- `T_31`: fixed point `(31)`, non-scaled 5-cycle `(1, 16, 8, 4, 2)`, and 7-cycle `(5, 28, 14, 7, 40, 20, 10)`. -/
theorem Tc_explicit_cycles :
    (Tc 1 1 = 1 ∧ Tc 1 5 = 13 ∧ Tc 1 13 = 20 ∧ Tc 1 20 = 10 ∧ Tc 1 10 = 5) ∧
    (Tc 21 21 = 21 ∧
      Tc 21 1 = 11 ∧ Tc 21 11 = 16 ∧ Tc 21 16 = 8 ∧ Tc 21 8 = 4 ∧ Tc 21 4 = 2 ∧ Tc 21 2 = 1 ∧
      Tc 21 9 = 51 ∧ Tc 21 51 = 36 ∧ Tc 21 36 = 18 ∧ Tc 21 18 = 9) ∧
    (Tc 31 31 = 31 ∧
      Tc 31 1 = 16 ∧ Tc 31 16 = 8 ∧ Tc 31 8 = 4 ∧ Tc 31 4 = 2 ∧ Tc 31 2 = 1 ∧
      Tc 31 5 = 28 ∧ Tc 31 28 = 14 ∧ Tc 31 14 = 7 ∧ Tc 31 7 = 40 ∧ Tc 31 40 = 20 ∧
      Tc 31 20 = 10 ∧ Tc 31 10 = 5) := by
  decide

end OuroborosTwoWindow
