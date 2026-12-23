/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import OuroborosTwoWindow.PerronAndScales
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic

/-!
# Five-Place Wrap Separation, Carry-Tree Pairing, & Main Stopping-Time Theorems

Formalizes the wrap-separation, carry-tree pairing, and main stopping-time theorems of Paper 2
(*Two-Window Passage and Correlated 2-Adic Carry Coupling for Decimal Ouroboros*), parameterized
solely by `SchlickeweiFivePlaceSubspace` (Schlickewei 1992, Compositio Math. 82, pp. 245–247,
eqs. (1.3)–(1.5) at `S = {∞, 2, 3, 5, 7}` — never axiomatized; full scope in `BARRIERS.md`):

1. **Five-place `{∞, 2, 3, 5, 7}` linear-form product & Lemma 16 (`five_place_wrap_separation`):**
   - `padicAbs`, `fivePlaceProduct`, `SchlickeweiFivePlaceSubspace`, `IsSmooth357`, primitive reduction
     (`primitive_fivePlaceProduct_le`), and, for large `k` and `r` (thresholds and windows: theorem
     docstring), modulo-`2^r` shift injectivity uniform in `{3, 5, 7}`-smooth `D` with `k⁻¹ log_2 D - 1 ≤ η`.
2. **Exact 60-state carry-tree pairing for every odd-offset map `T_c` (positive integer `c ≡ 1 (mod 10)`):**
   - Generalized `2`-adic affine carry transition tracking `o = (c · E · D) mod 4` (valid for all
     odd `c`, including `c ≡ 3 (mod 4)` such as `T_31`).
   - Exact identity equating the depth-`L` mismatch-weighted geometric-mean sum over all `2^L`
     shifted suffix lifts to `carryTreeSum` for an explicit `CarryTree L`, bounded uniformly by
     `carryVMax / carryVMin < 103 / 100`.
3. **Theorem 1 (`ouroboros_two_window_main`) & Proposition 12 (`ouroboros_Tc_two_window_bound`):**
   - High-product slice bound (`δ ≥ η`), second-window residue menu bound, Cauchy–Schwarz collision
     split, far-pair carry-tree bound, close-pair paired-product MGF + soft-lift + intercept bound,
     summation over `O(k^6)` slices with an `O(k)` per-slice factor (giving an `O(k^7)` prefactor
     absorbed by the exponential saving) via `paired_product_0052334_uniform_saving`, and dyadic
     shell summation yielding, for each fixed positive integer `c ≡ 1 (mod 10)`, a `c`-dependent shell threshold
     `k₀(c)` and constant `C_c > 0` such that:
     - `|S_{c,k}| ≤ 2^((1 - 0.0052334 - 10⁻⁸) k)` for all `k ≥ k₀(c)`, and
     - `N_{T_c}(X) ≤ C_c · X^0.9947666` for all natural numbers `X ≥ 1` (with `c = 1` giving Theorem 1).
-/

@[expose] public section

namespace OuroborosTwoWindow

/-! ## 1. Auxiliary Base-10 Alias (All 53 Spec Definitions Live in `OuroborosTwoWindow.Defs`) -/

/-- Base-10 never-dropping predicate `T10^[j] n ≥ n` for all `j ≥ 0`. -/
def NeverDrops (n : ℕ) : Prop :=
  NeverDropsC 1 n

/-! ## 2. Elementary Growth, `p`-Adic, & `{3, 5, 7}`-Smooth Infrastructure -/

private lemma bernoulli_real {h : ℝ} (hh : 0 ≤ h) :
    ∀ k : ℕ, 1 + (k : ℝ) * h ≤ (1 + h) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + h)
      have hsq : 0 ≤ (k : ℝ) * h * h := by positivity
      have hexp : (1 + (k : ℝ) * h) * (1 + h) = 1 + ((k : ℝ) + 1) * h + (k : ℝ) * h * h := by ring
      linarith

private lemma nat_le_two_rpow {c : ℝ} (hc : 0 < c) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (k : ℝ) ≤ (2 : ℝ) ^ (c * (k : ℝ)) := by
  set r : ℝ := (2 : ℝ) ^ (c / 2)
  have hr_gt1 : 1 < r := Real.one_lt_rpow (by norm_num) (by linarith)
  set h : ℝ := r - 1
  have hh_pos : 0 < h := sub_pos.mpr hr_gt1
  refine ⟨Nat.ceil (1 / h ^ 2), ?_⟩
  intro k hk
  have hk_ge : 1 / h ^ 2 ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hbern : 1 + (k : ℝ) * h ≤ r ^ k := by
    have h1 := bernoulli_real hh_pos.le k
    rwa [show (1 : ℝ) + h = r by dsimp [h]; ring] at h1
  have hrk1 : (k : ℝ) * h ≤ r ^ k := by linarith
  have hrk2 : 1 / h ≤ r ^ k := by
    have hkh : 1 / h ≤ (k : ℝ) * h := by
      have hmul := mul_le_mul_of_nonneg_right hk_ge hh_pos.le
      have hsimp : 1 / h ^ 2 * h = 1 / h := by field_simp [hh_pos.ne']; all_goals ring
      rwa [hsimp] at hmul
    linarith
  have hprod : (k : ℝ) ≤ r ^ k * r ^ k := by
    have hmul := mul_le_mul hrk1 hrk2 (by positivity) (by positivity)
    have hsimp : (k : ℝ) * h * (1 / h) = (k : ℝ) := by field_simp [hh_pos.ne']; all_goals ring
    rwa [hsimp] at hmul
  have hr2 : r ^ k * r ^ k = (2 : ℝ) ^ (c * (k : ℝ)) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  rwa [hr2] at hprod

private lemma poly_rpow_lt_const {A B α C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hα : 0 < α) (hC : 0 ≤ C) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → A * (k : ℝ) ^ C * (2 : ℝ) ^ (-α * (k : ℝ)) < B := by
  set d : ℕ := Nat.ceil C + 1
  have hd_pos : 0 < d := Nat.succ_pos _
  have hd_ge : C ≤ (d : ℝ) := by
    have h1 : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    have h2 : (Nat.ceil C : ℝ) ≤ (d : ℝ) := by dsimp [d]; push_cast; linarith
    exact h1.trans h2
  obtain ⟨K₁, hK₁⟩ := nat_le_two_rpow (c := α / (2 * (d : ℝ))) (by positivity)
  obtain ⟨K₂, hK₂⟩ := nat_le_two_rpow (c := α / 2) (by positivity)
  refine ⟨max (max K₁ K₂) (max 1 (Nat.ceil (A / B) + 1)), ?_⟩
  intro k hk
  have hk1 : K₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk2 : K₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk_ge1 : 1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk_ab : Nat.ceil (A / B) + 1 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hkr_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
  have hAB : A / B < (k : ℝ) := by
    have h1 : A / B ≤ (Nat.ceil (A / B) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (A / B) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_ab
    linarith
  have hA_lt : A < B * (k : ℝ) := ((div_lt_iff₀ hB).mp hAB).trans_eq (mul_comm _ _)
  have hkC_le : (k : ℝ) ^ C ≤ (k : ℝ) ^ d := by
    rw [← Real.rpow_natCast (k : ℝ) d]
    exact Real.rpow_le_rpow_of_exponent_le hkr_ge1 hd_ge
  have hkd_le : (k : ℝ) ^ d ≤ (2 : ℝ) ^ ((α / 2) * (k : ℝ)) := by
    have hbase := hK₁ k hk1
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg k) hbase d
    have hrhs : ((2 : ℝ) ^ (α / (2 * (d : ℝ)) * (k : ℝ))) ^ d = (2 : ℝ) ^ ((α / 2) * (k : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      have hdn : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      field_simp [hdn]; all_goals ring
    rwa [hrhs] at hpow
  have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ ((α / 2) * (k : ℝ)) := hK₂ k hk2
  have hprod_lt : A * (k : ℝ) ^ C < B * (2 : ℝ) ^ (α * (k : ℝ)) := by
    have h1 : A * (k : ℝ) ^ C < (B * (k : ℝ)) * (k : ℝ) ^ d := by
      have hkC_pos : 0 < (k : ℝ) ^ C := Real.rpow_pos_of_pos (by linarith) C
      have hlt1 : A * (k : ℝ) ^ C < (B * (k : ℝ)) * (k : ℝ) ^ C :=
        mul_lt_mul_of_pos_right hA_lt hkC_pos
      have hle2 : (B * (k : ℝ)) * (k : ℝ) ^ C ≤ (B * (k : ℝ)) * (k : ℝ) ^ d :=
        mul_le_mul_of_nonneg_left hkC_le (by positivity)
      exact lt_of_lt_of_le hlt1 hle2
    have h2 : (B * (k : ℝ)) * (k : ℝ) ^ d ≤ B * (2 : ℝ) ^ (α * (k : ℝ)) := by
      have hmul := mul_le_mul hk_le hkd_le (by positivity) (by positivity)
      have hcomb : (2 : ℝ) ^ ((α / 2) * (k : ℝ)) * (2 : ℝ) ^ ((α / 2) * (k : ℝ)) =
          (2 : ℝ) ^ (α * (k : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      rw [hcomb] at hmul
      calc (B * (k : ℝ)) * (k : ℝ) ^ d = B * ((k : ℝ) * (k : ℝ) ^ d) := by ring
        _ ≤ B * (2 : ℝ) ^ (α * (k : ℝ)) := mul_le_mul_of_nonneg_left hmul hB.le
    exact lt_of_lt_of_le h1 h2
  have h2neg_pos : (0 : ℝ) < (2 : ℝ) ^ (-α * (k : ℝ)) := by positivity
  have hmul := mul_lt_mul_of_pos_right hprod_lt h2neg_pos
  have hcancel : B * (2 : ℝ) ^ (α * (k : ℝ)) * (2 : ℝ) ^ (-α * (k : ℝ)) = B := by
    rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have : α * (k : ℝ) + -α * (k : ℝ) = 0 := by ring
    rw [this, Real.rpow_zero, mul_one]
  rwa [hcancel] at hmul

private lemma padicAbs_nonneg (p : ℕ) (x : ℤ) : 0 ≤ padicAbs p x := by
  unfold padicAbs; split_ifs <;> positivity

private lemma padicAbs_le_one {p : ℕ} (hp : 1 ≤ p) (x : ℤ) : padicAbs p x ≤ 1 := by
  unfold padicAbs
  split_ifs
  · norm_num
  · have h1 : (1 : ℝ) ≤ (p : ℝ) ^ padicValNat p x.natAbs :=
      one_le_pow₀ (by exact_mod_cast hp)
    exact inv_le_one_of_one_le₀ h1

private lemma padicAbs_mul {p : ℕ} [Fact p.Prime] (x y : ℤ) :
    padicAbs p (x * y) = padicAbs p x * padicAbs p y := by
  unfold padicAbs
  by_cases hx : x = 0
  · subst hx; simp
  · by_cases hy : y = 0
    · subst hy; simp
    · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      have hxa : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
      have hya : y.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy
      simp only [hx, hy, hxy, ↓reduceIte, Int.natAbs_mul]
      rw [padicValNat.mul hxa hya, pow_add, mul_inv]

private lemma padicAbs_le_of_pow_dvd {p : ℕ} [Fact p.Prime] {x : ℤ} {e : ℕ}
    (hx : x ≠ 0) (hdvd : (p : ℤ) ^ e ∣ x) :
    padicAbs p x ≤ ((p : ℝ) ^ e)⁻¹ := by
  unfold padicAbs
  simp only [hx, ↓reduceIte]
  have hp_gt1 : (1 : ℝ) ≤ (p : ℝ) := by
    have := (Fact.out : p.Prime).one_lt; exact_mod_cast this.le
  have hdvd_nat : p ^ e ∣ x.natAbs := by
    have : ((p ^ e : ℕ) : ℤ) ∣ x := by exact_mod_cast hdvd
    exact Int.natCast_dvd.mp this
  have hle : e ≤ padicValNat p x.natAbs :=
    (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hx)).mp hdvd_nat
  have hpow_le : (p : ℝ) ^ e ≤ (p : ℝ) ^ padicValNat p x.natAbs :=
    pow_le_pow_right₀ hp_gt1 hle
  have hpos : (0 : ℝ) < (p : ℝ) ^ e := by
    have := (Fact.out : p.Prime).pos; positivity
  exact inv_anti₀ hpos hpow_le

private lemma isSmooth357_coprime_two_pow {D : ℕ} (hD : IsSmooth357 D) (e : ℕ) :
    Nat.Coprime D (2 ^ e) := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm]
  apply Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr
  intro h2
  rcases hD.2 2 Nat.prime_two h2 with h | h | h <;> omega

private lemma isSmooth357_eq_prod {D : ℕ} (hD : IsSmooth357 D) :
    D = 3 ^ padicValNat 3 D * 5 ^ padicValNat 5 D * 7 ^ padicValNat 7 D := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h3 : 3 ^ padicValNat 3 D ∣ D := pow_padicValNat_dvd
  have h5 : 5 ^ padicValNat 5 D ∣ D := pow_padicValNat_dvd
  have h7 : 7 ^ padicValNat 7 D ∣ D := pow_padicValNat_dvd
  have hc35 : Nat.Coprime (3 ^ padicValNat 3 D) (5 ^ padicValNat 5 D) :=
    ((by decide : Nat.Coprime 3 5).pow_left _).pow_right _
  have hc35_7 : Nat.Coprime (3 ^ padicValNat 3 D * 5 ^ padicValNat 5 D) (7 ^ padicValNat 7 D) :=
    Nat.Coprime.mul_left (((by decide : Nat.Coprime 3 7).pow_left _).pow_right _)
      (((by decide : Nat.Coprime 5 7).pow_left _).pow_right _)
  have h35 : 3 ^ padicValNat 3 D * 5 ^ padicValNat 5 D ∣ D :=
    hc35.mul_dvd_of_dvd_of_dvd h3 h5
  have h357 : 3 ^ padicValNat 3 D * 5 ^ padicValNat 5 D * 7 ^ padicValNat 7 D ∣ D :=
    hc35_7.mul_dvd_of_dvd_of_dvd h35 h7
  rcases h357 with ⟨q, hq⟩
  have hq_eq : q = 1 := by
    by_contra hq1
    have hq_pos : 0 < q := by
      have := hD.1; rw [hq] at this; exact Nat.pos_of_mul_pos_left this
    have hp : q.minFac.Prime := Nat.minFac_prime hq1
    have hpdvdq : q.minFac ∣ q := Nat.minFac_dvd q
    have hpdvdD : q.minFac ∣ D := by rw [hq]; exact dvd_mul_of_dvd_right hpdvdq _
    rcases hD.2 q.minFac hp hpdvdD with h | h | h
    · have h3q : 3 ∣ q := h ▸ hpdvdq
      have h3pow : 3 ^ (padicValNat 3 D + 1) ∣ D := by
        rcases h3q with ⟨r, hr⟩
        refine ⟨5 ^ padicValNat 5 D * 7 ^ padicValNat 7 D * r, ?_⟩
        calc D = 3 ^ padicValNat 3 D * 5 ^ padicValNat 5 D * 7 ^ padicValNat 7 D * q := hq
          _ = 3 ^ padicValNat 3 D * 5 ^ padicValNat 5 D * 7 ^ padicValNat 7 D * (3 * r) := by rw [hr]
          _ = 3 ^ (padicValNat 3 D + 1) * (5 ^ padicValNat 5 D * 7 ^ padicValNat 7 D * r) := by rw [pow_succ]; ring
      have := (padicValNat_dvd_iff_le hD.1.ne').mp h3pow
      omega
    · have h5q : 5 ∣ q := h ▸ hpdvdq
      have h5pow : 5 ^ (padicValNat 5 D + 1) ∣ D := by
        rcases h5q with ⟨r, hr⟩
        refine ⟨3 ^ padicValNat 3 D * 7 ^ padicValNat 7 D * r, ?_⟩
        calc D = 3 ^ padicValNat 3 D * 5 ^ padicValNat 5 D * 7 ^ padicValNat 7 D * q := hq
          _ = 3 ^ padicValNat 3 D * 5 ^ padicValNat 5 D * 7 ^ padicValNat 7 D * (5 * r) := by rw [hr]
          _ = 5 ^ (padicValNat 5 D + 1) * (3 ^ padicValNat 3 D * 7 ^ padicValNat 7 D * r) := by rw [pow_succ]; ring
      have := (padicValNat_dvd_iff_le hD.1.ne').mp h5pow
      omega
    · have h7q : 7 ∣ q := h ▸ hpdvdq
      have h7pow : 7 ^ (padicValNat 7 D + 1) ∣ D := by
        rcases h7q with ⟨r, hr⟩
        refine ⟨3 ^ padicValNat 3 D * 5 ^ padicValNat 5 D * r, ?_⟩
        calc D = 3 ^ padicValNat 3 D * 5 ^ padicValNat 5 D * 7 ^ padicValNat 7 D * q := hq
          _ = 3 ^ padicValNat 3 D * 5 ^ padicValNat 5 D * 7 ^ padicValNat 7 D * (7 * r) := by rw [hr]
          _ = 7 ^ (padicValNat 7 D + 1) * (3 ^ padicValNat 3 D * 5 ^ padicValNat 5 D * r) := by rw [pow_succ]; ring
      have := (padicValNat_dvd_iff_le hD.1.ne').mp h7pow
      omega
  exact hq.trans (by rw [hq_eq, mul_one])

private lemma isSmooth357_padicAbs_prod_le {D : ℕ} (hD : IsSmooth357 D) {Z : ℤ}
    (hZ : Z ≠ 0) (hDZ : (D : ℤ) ∣ Z) :
    padicAbs 3 Z * padicAbs 5 Z * padicAbs 7 Z ≤ (D : ℝ)⁻¹ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hfac := isSmooth357_eq_prod hD
  have hd3 : (3 : ℤ) ^ padicValNat 3 D ∣ Z :=
    dvd_trans (by exact_mod_cast (pow_padicValNat_dvd : 3 ^ padicValNat 3 D ∣ D)) hDZ
  have hd5 : (5 : ℤ) ^ padicValNat 5 D ∣ Z :=
    dvd_trans (by exact_mod_cast (pow_padicValNat_dvd : 5 ^ padicValNat 5 D ∣ D)) hDZ
  have hd7 : (7 : ℤ) ^ padicValNat 7 D ∣ Z :=
    dvd_trans (by exact_mod_cast (pow_padicValNat_dvd : 7 ^ padicValNat 7 D ∣ D)) hDZ
  have hp3 := padicAbs_le_of_pow_dvd hZ hd3
  have hp5 := padicAbs_le_of_pow_dvd hZ hd5
  have hp7 := padicAbs_le_of_pow_dvd hZ hd7
  have hmul := mul_le_mul (mul_le_mul hp3 hp5 (padicAbs_nonneg _ _) (by positivity))
    hp7 (padicAbs_nonneg _ _) (by positivity)
  have hrhs : ((3 : ℝ) ^ padicValNat 3 D)⁻¹ * ((5 : ℝ) ^ padicValNat 5 D)⁻¹ *
      ((7 : ℝ) ^ padicValNat 7 D)⁻¹ = (D : ℝ)⁻¹ := by
    have hDr : (D : ℝ) = (3 : ℝ) ^ padicValNat 3 D * (5 : ℝ) ^ padicValNat 5 D *
        (7 : ℝ) ^ padicValNat 7 D := by exact_mod_cast hfac
    rw [hDr, mul_inv, mul_inv]
  simp only [Nat.cast_ofNat] at hmul
  rwa [hrhs] at hmul

private lemma nat_mul_padicAbs_2357_ge_one {g : ℕ} (hg : 0 < g) :
    1 ≤ (g : ℝ) * padicAbs 2 (g : ℤ) * padicAbs 3 (g : ℤ) *
        padicAbs 5 (g : ℤ) * padicAbs 7 (g : ℤ) := by
  have hg_ne : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg.ne'
  have h2 : 2 ^ padicValNat 2 g ∣ g := pow_padicValNat_dvd
  have h3 : 3 ^ padicValNat 3 g ∣ g := pow_padicValNat_dvd
  have h5 : 5 ^ padicValNat 5 g ∣ g := pow_padicValNat_dvd
  have h7 : 7 ^ padicValNat 7 g ∣ g := pow_padicValNat_dvd
  have hc23 : Nat.Coprime (2 ^ padicValNat 2 g) (3 ^ padicValNat 3 g) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have h23 : 2 ^ padicValNat 2 g * 3 ^ padicValNat 3 g ∣ g := hc23.mul_dvd_of_dvd_of_dvd h2 h3
  have hc23_5 : Nat.Coprime (2 ^ padicValNat 2 g * 3 ^ padicValNat 3 g) (5 ^ padicValNat 5 g) :=
    Nat.Coprime.mul_left (((by decide : Nat.Coprime 2 5).pow_left _).pow_right _)
      (((by decide : Nat.Coprime 3 5).pow_left _).pow_right _)
  have h235 : 2 ^ padicValNat 2 g * 3 ^ padicValNat 3 g * 5 ^ padicValNat 5 g ∣ g :=
    hc23_5.mul_dvd_of_dvd_of_dvd h23 h5
  have hc235_7 :
      Nat.Coprime (2 ^ padicValNat 2 g * 3 ^ padicValNat 3 g * 5 ^ padicValNat 5 g)
        (7 ^ padicValNat 7 g) :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (((by decide : Nat.Coprime 2 7).pow_left _).pow_right _)
        (((by decide : Nat.Coprime 3 7).pow_left _).pow_right _))
      (((by decide : Nat.Coprime 5 7).pow_left _).pow_right _)
  have h2357 :
      2 ^ padicValNat 2 g * 3 ^ padicValNat 3 g * 5 ^ padicValNat 5 g * 7 ^ padicValNat 7 g ∣ g :=
    hc235_7.mul_dvd_of_dvd_of_dvd h235 h7
  have hle : (2 : ℝ) ^ padicValNat 2 g * (3 : ℝ) ^ padicValNat 3 g *
      (5 : ℝ) ^ padicValNat 5 g * (7 : ℝ) ^ padicValNat 7 g ≤ (g : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hg h2357
  unfold padicAbs
  simp only [hg_ne, ↓reduceIte, Int.natAbs_natCast]
  have hp2 : (0 : ℝ) < (2 : ℝ) ^ padicValNat 2 g := by positivity
  have hp3 : (0 : ℝ) < (3 : ℝ) ^ padicValNat 3 g := by positivity
  have hp5 : (0 : ℝ) < (5 : ℝ) ^ padicValNat 5 g := by positivity
  have hp7 : (0 : ℝ) < (7 : ℝ) ^ padicValNat 7 g := by positivity
  calc (1 : ℝ) =
      ((2 : ℝ) ^ padicValNat 2 g * (3 : ℝ) ^ padicValNat 3 g *
        (5 : ℝ) ^ padicValNat 5 g * (7 : ℝ) ^ padicValNat 7 g) *
        ((2 : ℝ) ^ padicValNat 2 g)⁻¹ * ((3 : ℝ) ^ padicValNat 3 g)⁻¹ *
        ((5 : ℝ) ^ padicValNat 5 g)⁻¹ * ((7 : ℝ) ^ padicValNat 7 g)⁻¹ := by
        field_simp [hp2.ne', hp3.ne', hp5.ne', hp7.ne']; all_goals ring
    _ ≤ (g : ℝ) * ((2 : ℝ) ^ padicValNat 2 g)⁻¹ * ((3 : ℝ) ^ padicValNat 3 g)⁻¹ *
        ((5 : ℝ) ^ padicValNat 5 g)⁻¹ * ((7 : ℝ) ^ padicValNat 7 g)⁻¹ := by
        gcongr

private lemma primitive_fivePlaceProduct_le {X Z : ℤ} (hX : X ≠ 0) (hZ : Z ≠ 0) :
    let g : ℕ := Int.gcd X Z
    let x : ℤ := X / (g : ℤ)
    let z : ℤ := Z / (g : ℤ)
    0 < g ∧
    (g : ℤ) * x = X ∧
    (g : ℤ) * z = Z ∧
    Int.gcd x z = 1 ∧
    x ≠ 0 ∧ z ≠ 0 ∧
    (X ≠ Z → x ≠ z) ∧
    fivePlaceProduct x z ≤ fivePlaceProduct X Z := by
  intro g x z
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left Z.natAbs (Int.natAbs_pos.mpr hX)
  have hXg : (g : ℤ) * x = X := Int.mul_ediv_cancel' (Int.gcd_dvd_left X Z)
  have hZg : (g : ℤ) * z = Z := Int.mul_ediv_cancel' (Int.gcd_dvd_right X Z)
  have hx_ne : x ≠ 0 := fun h0 => hX (by rw [← hXg, h0, mul_zero])
  have hz_ne : z ≠ 0 := fun h0 => hZ (by rw [← hZg, h0, mul_zero])
  have hprim : Int.gcd x z = 1 := by
    change Nat.gcd x.natAbs z.natAbs = 1
    set d := Nat.gcd x.natAbs z.natAbs
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left z.natAbs (Int.natAbs_pos.mpr hx_ne)
    have hmulX : g * x.natAbs = X.natAbs := by
      have := congrArg Int.natAbs hXg; simpa [Int.natAbs_mul] using this
    have hmulZ : g * z.natAbs = Z.natAbs := by
      have := congrArg Int.natAbs hZg; simpa [Int.natAbs_mul] using this
    have hgd_dvd : g * d ∣ g := Nat.dvd_gcd
      (by rw [← hmulX]; exact Nat.mul_dvd_mul_left g (Nat.gcd_dvd_left _ _))
      (by rw [← hmulZ]; exact Nat.mul_dvd_mul_left g (Nat.gcd_dvd_right _ _))
    have hle := Nat.le_of_dvd hg_pos hgd_dvd
    have : d ≤ 1 := Nat.le_of_mul_le_mul_left (hle.trans_eq (Nat.mul_one g).symm) hg_pos
    omega
  have hne : X ≠ Z → x ≠ z := fun hXZ hxz => hXZ (by rw [← hXg, ← hZg, hxz])
  have hprod : fivePlaceProduct x z ≤ fivePlaceProduct X Z := by
    unfold fivePlaceProduct
    have hXr : (X : ℝ) = (g : ℝ) * (x : ℝ) := by exact_mod_cast hXg.symm
    have hZr : (Z : ℝ) = (g : ℝ) * (z : ℝ) := by exact_mod_cast hZg.symm
    have hXZeq : X * Z = (g : ℤ) * (g : ℤ) * (x * z) := by rw [← hXg, ← hZg]; ring
    rw [hXr, hZr, hXZeq,
      padicAbs_mul ((g : ℤ) * (g : ℤ)) (x * z), padicAbs_mul (g : ℤ) (g : ℤ),
      padicAbs_mul ((g : ℤ) * (g : ℤ)) (x * z), padicAbs_mul (g : ℤ) (g : ℤ),
      padicAbs_mul ((g : ℤ) * (g : ℤ)) (x * z), padicAbs_mul (g : ℤ) (g : ℤ),
      padicAbs_mul ((g : ℤ) * (g : ℤ)) (x * z), padicAbs_mul (g : ℤ) (g : ℤ)]
    have hg_r : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
    have hscale :
        |(g : ℝ) * (x : ℝ) - (g : ℝ) * (z : ℝ)| * |(g : ℝ) * (z : ℝ)| *
          (padicAbs 2 (g : ℤ) * padicAbs 2 (g : ℤ) * padicAbs 2 (x * z)) *
          (padicAbs 3 (g : ℤ) * padicAbs 3 (g : ℤ) * padicAbs 3 (x * z)) *
          (padicAbs 5 (g : ℤ) * padicAbs 5 (g : ℤ) * padicAbs 5 (x * z)) *
          (padicAbs 7 (g : ℤ) * padicAbs 7 (g : ℤ) * padicAbs 7 (x * z)) =
        ((g : ℝ) * padicAbs 2 (g : ℤ) * padicAbs 3 (g : ℤ) *
            padicAbs 5 (g : ℤ) * padicAbs 7 (g : ℤ)) ^ 2 *
          (|(x : ℝ) - (z : ℝ)| * |(z : ℝ)| * padicAbs 2 (x * z) * padicAbs 3 (x * z) *
            padicAbs 5 (x * z) * padicAbs 7 (x * z)) := by
      rw [← mul_sub, abs_mul, abs_mul, abs_of_pos hg_r]; ring
    rw [hscale]
    have hge1 : 1 ≤ ((g : ℝ) * padicAbs 2 (g : ℤ) * padicAbs 3 (g : ℤ) *
        padicAbs 5 (g : ℤ) * padicAbs 7 (g : ℤ)) ^ 2 := by
      have := nat_mul_padicAbs_2357_ge_one hg_pos; nlinarith
    have hnn : 0 ≤ |(x : ℝ) - (z : ℝ)| * |(z : ℝ)| * padicAbs 2 (x * z) * padicAbs 3 (x * z) *
        padicAbs 5 (x * z) * padicAbs 7 (x * z) := by
      have := padicAbs_nonneg 2 (x * z)
      have := padicAbs_nonneg 3 (x * z)
      have := padicAbs_nonneg 5 (x * z)
      have := padicAbs_nonneg 7 (x * z)
      positivity
    exact le_mul_of_one_le_left hnn hge1
  exact ⟨hg_pos, hXg, hZg, hprim, hx_ne, hz_ne, hne, hprod⟩

private lemma branchMult_isSmooth357 (ch : Fin 5) (b : Bool) :
    IsSmooth357 (branchMult ch b) := by
  refine ⟨branchMult_pos ch b, fun p hp hdiv => ?_⟩
  cases b
  · simp only [branchMult, Bool.false_eq_true, ↓reduceIte] at hdiv
    exact absurd (Nat.le_of_dvd (by decide) hdiv) (by have := hp.two_le; omega)
  · fin_cases ch <;> simp only [branchMult, oddDigit, ↓reduceIte] at hdiv
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hdiv
      exact Or.inr (Or.inl this)
    · exact absurd (Nat.le_of_dvd (by decide) hdiv) (by have := hp.two_le; omega)
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp hdiv
      exact Or.inr (Or.inr this)
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdiv
      exact Or.inl this
    · have h3 : p ∣ 3 := by
        have : p ∣ 3 * 3 := hdiv
        rcases hp.dvd_mul.mp this with h | h <;> exact h
      exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)

private lemma decMultC_isSmooth357 (c k n : ℕ) : IsSmooth357 (decMultC c k n) := by
  induction k with
  | zero =>
      simp only [decMultC]
      refine ⟨by decide, fun p hp hdiv => ?_⟩
      exact absurd (Nat.le_of_dvd (by decide) hdiv) (by have := hp.two_le; omega)
  | succ k ih =>
      rw [show decMultC c (k + 1) n =
        decMultC c k n * branchMult (chartOf ((Tc c)^[k] n)) (decStepParity ((Tc c)^[k] n)) from rfl]
      have hb := branchMult_isSmooth357 (chartOf ((Tc c)^[k] n)) (decStepParity ((Tc c)^[k] n))
      refine ⟨Nat.mul_pos ih.1 hb.1, fun p hp hdiv => ?_⟩
      rcases hp.dvd_mul.mp hdiv with h1 | h2
      · exact ih.2 p hp h1
      · exact hb.2 p hp h2

private lemma nat_dvd_sub_of_mod_eq {m a b : ℕ} (hle : b ≤ a) (h : a % m = b % m) :
    m ∣ a - b := by
  refine ⟨a / m - b / m, ?_⟩
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  have hdiv : b / m ≤ a / m := Nat.div_le_div_right hle
  have hmod : (a % m : ℤ) = (b % m : ℤ) := by exact_mod_cast h
  zify [hle, hdiv] at ha hb ⊢
  rw [mul_sub]
  linarith

private lemma int_dvd_sub_of_nat_mod_eq {m a b : ℕ} (h : a % m = b % m) :
    (m : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
  refine ⟨(a / m : ℤ) - (b / m : ℤ), ?_⟩
  have ha : (m : ℤ) * (a / m : ℤ) + (a % m : ℤ) = (a : ℤ) := by exact_mod_cast Nat.div_add_mod a m
  have hb : (m : ℤ) * (b / m : ℤ) + (b % m : ℤ) = (b : ℤ) := by exact_mod_cast Nat.div_add_mod b m
  have hmod : (a % m : ℤ) = (b % m : ℤ) := by exact_mod_cast h
  rw [mul_sub]
  linarith

private lemma decMultC_padicVal_bounds (c k n : ℕ) :
    padicValNat 3 (decMultC c k n) ≤ 2 * k ∧
    padicValNat 5 (decMultC c k n) ≤ k ∧
    padicValNat 7 (decMultC c k n) ≤ k := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hstep : ∀ (ch : Fin 5) (b : Bool),
      padicValNat 3 (branchMult ch b) ≤ 2 ∧
      padicValNat 5 (branchMult ch b) ≤ 1 ∧
      padicValNat 7 (branchMult ch b) ≤ 1 := by
    intro ch b
    have h3 : ∀ m : ℕ, m ∈ ([1, 3, 5, 7, 9] : List ℕ) →
        padicValNat 3 m ≤ 2 ∧ padicValNat 5 m ≤ 1 ∧ padicValNat 7 m ≤ 1 := by
      intro m hm
      have hne : m ≠ 0 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
      refine ⟨?_, ?_, ?_⟩
      · by_contra hgt; push Not at hgt
        have hd : 3 ^ 3 ∣ m := (padicValNat_dvd_iff_le hne).mpr hgt
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> omega
      · by_contra hgt; push Not at hgt
        have hd : 5 ^ 2 ∣ m := (padicValNat_dvd_iff_le hne).mpr hgt
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> omega
      · by_contra hgt; push Not at hgt
        have hd : 7 ^ 2 ∣ m := (padicValNat_dvd_iff_le hne).mpr hgt
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> omega
    apply h3
    fin_cases ch <;> cases b <;> decide
  induction k with
  | zero =>
      simp [decMultC]
  | succ k ih =>
      rw [show decMultC c (k + 1) n =
        decMultC c k n * branchMult (chartOf ((Tc c)^[k] n)) (decStepParity ((Tc c)^[k] n)) from rfl]
      have hne1 : decMultC c k n ≠ 0 := (decMultC_pos c k n).ne'
      have hne2 : branchMult (chartOf ((Tc c)^[k] n)) (decStepParity ((Tc c)^[k] n)) ≠ 0 :=
        (branchMult_pos _ _).ne'
      have hs := hstep (chartOf ((Tc c)^[k] n)) (decStepParity ((Tc c)^[k] n))
      rw [padicValNat.mul hne1 hne2, padicValNat.mul hne1 hne2, padicValNat.mul hne1 hne2]
      omega

private lemma card_image_decMultC_le (c k : ℕ) (S : Finset ℕ) :
    (S.image (decMultC c k)).card ≤ (2 * k + 1) * (k + 1) * (k + 1) := by
  set T : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range (2 * k + 1)) ×ˢ ((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1)))
  have hTcard : T.card = (2 * k + 1) * (k + 1) * (k + 1) := by
    dsimp [T]; rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range]
    ring
  let φ : ℕ → ℕ × ℕ × ℕ := fun D => (padicValNat 3 D, padicValNat 5 D, padicValNat 7 D)
  have hsub : (S.image (decMultC c k)).image φ ⊆ T := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨D, hD, rfl⟩
    rcases Finset.mem_image.mp hD with ⟨n, _, rfl⟩
    have hb := decMultC_padicVal_bounds c k n
    dsimp [T, φ]
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_range, Finset.mem_range, Finset.mem_range]
    dsimp only
    omega
  have hinj : Set.InjOn φ ((S.image (decMultC c k)) : Set ℕ) := by
    intro D₁ h1 D₂ h2 heq
    rcases Finset.mem_image.mp h1 with ⟨n₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨n₂, _, rfl⟩
    have hsm1 := isSmooth357_eq_prod (decMultC_isSmooth357 c k n₁)
    have hsm2 := isSmooth357_eq_prod (decMultC_isSmooth357 c k n₂)
    dsimp [φ] at heq
    rcases Prod.mk.inj heq with ⟨hv3, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hv5, hv7⟩
    rw [hsm1, hsm2, hv3, hv5, hv7]
  calc (S.image (decMultC c k)).card
      = ((S.image (decMultC c k)).image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ T.card := Finset.card_le_card hsub
    _ = (2 * k + 1) * (k + 1) * (k + 1) := hTcard

/-! ## 3. Lemma 16: Five-Place Wrap Separation at `S = {∞, 2, 3, 5, 7}` -/

private lemma nat_coprime_div_gcd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) := by
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  set d := Nat.gcd (a / g) (b / g)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _
    (Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg_pos)
  have ha_eq : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb_eq : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hgd_dvd : g * d ∣ g := Nat.dvd_gcd
    (by rw [← ha_eq]; exact Nat.mul_dvd_mul_left g (Nat.gcd_dvd_left _ _))
    (by rw [← hb_eq]; exact Nat.mul_dvd_mul_left g (Nat.gcd_dvd_right _ _))
  have hle := Nat.le_of_dvd hg_pos hgd_dvd
  have hd1 : d ≤ 1 := Nat.le_of_mul_le_mul_left (hle.trans_eq (Nat.mul_one g).symm) hg_pos
  change d = 1; omega

private lemma five_place_wrap_contradiction
    {η σ C H₀ δ_S minGap : ℝ} {R_sub k D m r₀ : ℕ} {slopes : Fin R_sub → ℚ} {t a : ℤ}
    (hC : 1 ≤ C) (hδS_pos : 0 < δ_S) (hδS_le : δ_S * (2 + η) ≤ σ / 2)
    (hk_pos : (0 : ℝ) < (k : ℝ)) (hD : IsSmooth357 D) (hD_pos : (0 : ℝ) < (D : ℝ))
    (hD_le : (D : ℝ) ≤ (2 : ℝ) ^ ((1 + η) * (k : ℝ)))
    (ht_ne : t ≠ 0) (ha_ne : a ≠ 0)
    (ht_le : |(t : ℝ)| ≤ 2 * C * (D : ℝ) * (2 : ℝ) ^ (-(m : ℝ)))
    (hk3 : 16 * C * (k : ℝ) ^ C * (2 : ℝ) ^ (-(σ / 2) * (k : ℝ)) < (20 * C ^ 2) ^ (-δ_S / 2))
    (h2m_big : 4 * C * max 1 H₀ < (2 : ℝ) ^ m)
    (hcover : ∀ x z : ℤ, Int.gcd x z = 1 → x ≠ 0 → z ≠ 0 → x ≠ z →
      H₀ ≤ max |(x : ℝ)| |(z : ℝ)| →
      fivePlaceProduct x z < ((x : ℝ) ^ 2 + (z : ℝ) ^ 2) ^ (-δ_S / 2) →
      ∃ i : Fin R_sub, (z : ℚ) / (x : ℚ) = slopes i)
    (hminGap_le : ∀ i : Fin R_sub, slopes i ≠ 1 → minGap ≤ |(slopes i : ℝ) - 1|)
    (hX_ne : t * (2 : ℤ) ^ (k + m - r₀) ≠ 0)
    (hZ_ne : a * (D : ℤ) ≠ 0)
    (hXZ_ne : t * (2 : ℤ) ^ (k + m - r₀) ≠ a * (D : ℤ))
    (hratio_small : |((a * (D : ℤ) : ℤ) : ℝ) / ((t * (2 : ℤ) ^ (k + m - r₀) : ℤ) : ℝ) - 1| < min (1 / 2) minGap)
    (hZ_le_2X : |((a * (D : ℤ) : ℤ) : ℝ)| ≤ 2 * |((t * (2 : ℤ) ^ (k + m - r₀) : ℤ) : ℝ)|)
    (h5prod_XZ : fivePlaceProduct (t * (2 : ℤ) ^ (k + m - r₀)) (a * (D : ℤ)) ≤
      16 * C * (k : ℝ) ^ C * (2 : ℝ) ^ (-σ * (k : ℝ))) :
    False := by
  set X : ℤ := t * (2 : ℤ) ^ (k + m - r₀)
  set Z : ℤ := a * (D : ℤ)
  change X ≠ 0 at hX_ne
  change Z ≠ 0 at hZ_ne
  change X ≠ Z at hXZ_ne
  change |(Z : ℝ) / (X : ℝ) - 1| < min (1 / 2) minGap at hratio_small
  change |(Z : ℝ)| ≤ 2 * |(X : ℝ)| at hZ_le_2X
  change fivePlaceProduct X Z ≤ 16 * C * (k : ℝ) ^ C * (2 : ℝ) ^ (-σ * (k : ℝ)) at h5prod_XZ
  have hM_pos : (0 : ℝ) < (2 : ℝ) ^ (k + m - r₀) := by positivity
  have hXabs : |(X : ℝ)| = |(t : ℝ)| * (2 : ℝ) ^ (k + m - r₀) := by
    have hXr : (X : ℝ) = (t : ℝ) * (2 : ℝ) ^ (k + m - r₀) := by
      change ((t * (2 : ℤ) ^ (k + m - r₀) : ℤ) : ℝ) = _; push_cast; rfl
    rw [hXr, abs_mul, abs_of_pos hM_pos]
  obtain ⟨hg_pos, hXg, hZg, hprim, hx_ne, hz_ne, hxz_ne, h5prim⟩ :=
    primitive_fivePlaceProduct_le hX_ne hZ_ne
  set g : ℕ := Int.gcd X Z
  set x : ℤ := X / (g : ℤ)
  set z : ℤ := Z / (g : ℤ)
  have hH_le : H₀ ≤ max |(x : ℝ)| |(z : ℝ)| := by
    set Mnat : ℕ := 2 ^ (k + m - r₀)
    have hMnat_pos : 0 < Mnat := by positivity
    set g₂ : ℕ := Nat.gcd g Mnat
    have hg₂_pos : 0 < g₂ := Nat.gcd_pos_of_pos_left Mnat hg_pos
    have hmulX : g * x.natAbs = t.natAbs * Mnat := by
      have := congrArg Int.natAbs hXg
      simpa [X, Mnat, Int.natAbs_mul] using this
    have hmulZ : g * z.natAbs = a.natAbs * D := by
      have := congrArg Int.natAbs hZg
      simpa [Z, Int.natAbs_mul] using this
    have hg₂_dvd_a : g₂ ∣ a.natAbs := by
      have h1 : g₂ ∣ a.natAbs * D := dvd_trans (Nat.gcd_dvd_left g Mnat) ⟨z.natAbs, hmulZ.symm⟩
      have hcop : Nat.Coprime g₂ D :=
        (isSmooth357_coprime_two_pow hD (k + m - r₀)).symm.coprime_dvd_left (Nat.gcd_dvd_right g Mnat)
      exact hcop.dvd_of_dvd_mul_right h1
    have hg₂_le_a : (g₂ : ℝ) ≤ |(a : ℝ)| := by
      have ha_cast : (a.natAbs : ℝ) = |(a : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [← ha_cast]; exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr ha_ne) hg₂_dvd_a
    have ha_le : |(a : ℝ)| ≤ 4 * C * (2 : ℝ) ^ (-(m : ℝ)) * (Mnat : ℝ) := by
      have hZr : |(Z : ℝ)| = |(a : ℝ)| * (D : ℝ) := by
        have : (Z : ℝ) = (a : ℝ) * (D : ℝ) := by change ((a * (D : ℤ) : ℤ) : ℝ) = _; push_cast; rfl
        rw [this, abs_mul, abs_of_pos hD_pos]
      have h1 : |(a : ℝ)| * (D : ℝ) ≤ 2 * (|(t : ℝ)| * (Mnat : ℝ)) := by
        rw [← hZr]; simpa [Mnat, hXabs] using hZ_le_2X
      have h2 : 2 * (|(t : ℝ)| * (Mnat : ℝ)) ≤ (4 * C * (2 : ℝ) ^ (-(m : ℝ)) * (Mnat : ℝ)) * (D : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right ht_le (by positivity : (0 : ℝ) ≤ 2 * (Mnat : ℝ))
        have hl : |(t : ℝ)| * (2 * (Mnat : ℝ)) = 2 * (|(t : ℝ)| * (Mnat : ℝ)) := by ring
        have hr : 2 * C * (D : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) * (2 * (Mnat : ℝ)) =
            (4 * C * (2 : ℝ) ^ (-(m : ℝ)) * (Mnat : ℝ)) * (D : ℝ) := by ring
        rwa [hl, hr] at hm
      exact le_of_mul_le_mul_right (h1.trans h2) hD_pos
    have hcop_div : Nat.Coprime (g / g₂) (Mnat / g₂) := nat_coprime_div_gcd hg_pos hMnat_pos
    have hMdiv_dvd_x : Mnat / g₂ ∣ x.natAbs := by
      have hg_eq : g₂ * (g / g₂) = g := Nat.mul_div_cancel' (Nat.gcd_dvd_left g Mnat)
      have hM_eq : g₂ * (Mnat / g₂) = Mnat := Nat.mul_div_cancel' (Nat.gcd_dvd_right g Mnat)
      have hmul' : (g / g₂) * x.natAbs = t.natAbs * (Mnat / g₂) := by
        have : g₂ * ((g / g₂) * x.natAbs) = g₂ * (t.natAbs * (Mnat / g₂)) := by
          calc g₂ * ((g / g₂) * x.natAbs) = (g₂ * (g / g₂)) * x.natAbs := by ring
            _ = g * x.natAbs := by rw [hg_eq]
            _ = t.natAbs * Mnat := hmulX
            _ = t.natAbs * (g₂ * (Mnat / g₂)) := by rw [hM_eq]
            _ = g₂ * (t.natAbs * (Mnat / g₂)) := by ring
        exact Nat.eq_of_mul_eq_mul_left hg₂_pos this
      exact hcop_div.symm.dvd_of_dvd_mul_left ⟨t.natAbs, hmul'.trans (Nat.mul_comm _ _)⟩
    have hM_le_g2x : (Mnat : ℝ) ≤ (g₂ : ℝ) * |(x : ℝ)| := by
      have hM_eq : g₂ * (Mnat / g₂) = Mnat := Nat.mul_div_cancel' (Nat.gcd_dvd_right g Mnat)
      have hle_nat : Mnat / g₂ ≤ x.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hx_ne) hMdiv_dvd_x
      have hle_prod : Mnat ≤ g₂ * x.natAbs := by rw [← hM_eq]; exact Nat.mul_le_mul_left g₂ hle_nat
      have hx_cast : (x.natAbs : ℝ) = |(x : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [← hx_cast]; exact_mod_cast hle_prod
    have hx_ge : (2 : ℝ) ^ m / (4 * C) ≤ |(x : ℝ)| := by
      have h1 : (Mnat : ℝ) ≤ (4 * C * (2 : ℝ) ^ (-(m : ℝ)) * (Mnat : ℝ)) * |(x : ℝ)| :=
        hM_le_g2x.trans (mul_le_mul_of_nonneg_right (hg₂_le_a.trans ha_le) (abs_nonneg _))
      have hMnat_r : (0 : ℝ) < (Mnat : ℝ) := Nat.cast_pos.mpr hMnat_pos
      have h2 : (1 : ℝ) ≤ 4 * C * (2 : ℝ) ^ (-(m : ℝ)) * |(x : ℝ)| := by
        have : (Mnat : ℝ) * 1 ≤ (Mnat : ℝ) * (4 * C * (2 : ℝ) ^ (-(m : ℝ)) * |(x : ℝ)|) := by
          rw [mul_one]; exact h1.trans_eq (by ring)
        exact le_of_mul_le_mul_left this hMnat_r
      have hneg : (2 : ℝ) ^ (-(m : ℝ)) = ((2 : ℝ) ^ m)⁻¹ := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      rw [hneg] at h2
      rw [div_le_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
      have hsimp : (2 : ℝ) ^ m * (4 * C * ((2 : ℝ) ^ m)⁻¹ * |(x : ℝ)|) = |(x : ℝ)| * (4 * C) := by
        field_simp [show (2 : ℝ) ^ m ≠ 0 by positivity]; all_goals ring
      rw [mul_one, hsimp] at hm
      exact hm
    have hH0_le_x : H₀ ≤ |(x : ℝ)| := by
      have h1 : H₀ ≤ max 1 H₀ := le_max_right _ _
      have h2 : max 1 H₀ < (2 : ℝ) ^ m / (4 * C) := by
        rw [lt_div_iff₀ (by positivity), mul_comm]; exact h2m_big
      linarith
    exact hH0_le_x.trans (le_max_left _ _)
  have hnorm_le : (x : ℝ) ^ 2 + (z : ℝ) ^ 2 ≤
      (20 * C ^ 2) * (2 : ℝ) ^ (2 * (2 + η) * (k : ℝ)) := by
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    have hg_pos_r : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
    have hXr : (X : ℝ) = (g : ℝ) * (x : ℝ) := by exact_mod_cast hXg.symm
    have hZr : (Z : ℝ) = (g : ℝ) * (z : ℝ) := by exact_mod_cast hZg.symm
    have hx_le_X : |(x : ℝ)| ≤ |(X : ℝ)| := by
      rw [hXr, abs_mul, abs_of_pos hg_pos_r]; exact le_mul_of_one_le_left (abs_nonneg _) hg1
    have hz_le_Z : |(z : ℝ)| ≤ |(Z : ℝ)| := by
      rw [hZr, abs_mul, abs_of_pos hg_pos_r]; exact le_mul_of_one_le_left (abs_nonneg _) hg1
    have hX_ub : |(X : ℝ)| ≤ 2 * C * (2 : ℝ) ^ ((2 + η) * (k : ℝ)) := by
      rw [hXabs]
      have h1 : |(t : ℝ)| * (2 : ℝ) ^ (k + m - r₀) ≤
          2 * C * (D : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (k + m) := by
        have hMle : (2 : ℝ) ^ (k + m - r₀) ≤ (2 : ℝ) ^ (k + m) :=
          pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
        exact mul_le_mul ht_le hMle (by positivity) (by positivity)
      have h2 : (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (k + m) = (2 : ℝ) ^ k := by
        rw [← Real.rpow_natCast (2 : ℝ) (k + m), ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; push_cast; ring
      have h3 : (D : ℝ) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ ((2 + η) * (k : ℝ)) := by
        calc (D : ℝ) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ ((1 + η) * (k : ℝ)) * (2 : ℝ) ^ (k : ℝ) := by
              rw [Real.rpow_natCast]; exact mul_le_mul_of_nonneg_right hD_le (by positivity)
          _ = (2 : ℝ) ^ ((2 + η) * (k : ℝ)) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      calc |(t : ℝ)| * (2 : ℝ) ^ (k + m - r₀)
          ≤ 2 * C * (D : ℝ) * ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (k + m)) := h1.trans_eq (by ring)
        _ = 2 * C * ((D : ℝ) * (2 : ℝ) ^ k) := by rw [h2]; ring
        _ ≤ 2 * C * (2 : ℝ) ^ ((2 + η) * (k : ℝ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    have hsq : (x : ℝ) ^ 2 + (z : ℝ) ^ 2 ≤ 5 * |(X : ℝ)| ^ 2 := by
      have hx2 : (x : ℝ) ^ 2 ≤ |(X : ℝ)| ^ 2 := by
        rw [← sq_abs (x : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) hx_le_X 2
      have hz2 : (z : ℝ) ^ 2 ≤ 4 * |(X : ℝ)| ^ 2 := by
        rw [← sq_abs (z : ℝ)]
        have : |(z : ℝ)| ≤ 2 * |(X : ℝ)| := hz_le_Z.trans hZ_le_2X
        exact (pow_le_pow_left₀ (abs_nonneg _) this 2).trans_eq (by ring)
      linarith
    have hX2 : |(X : ℝ)| ^ 2 ≤ (4 * C ^ 2) * (2 : ℝ) ^ (2 * (2 + η) * (k : ℝ)) := by
      have h1 : |(X : ℝ)| ^ 2 ≤ (2 * C * (2 : ℝ) ^ ((2 + η) * (k : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hX_ub 2
      have h2 : (2 * C * (2 : ℝ) ^ ((2 + η) * (k : ℝ))) ^ 2 =
          (4 * C ^ 2) * (2 : ℝ) ^ (2 * (2 + η) * (k : ℝ)) := by
        rw [mul_pow, show (2 * C) ^ 2 = 4 * C ^ 2 by ring,
          ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 2; push_cast; ring
      exact h1.trans_eq h2
    exact hsq.trans ((mul_le_mul_of_nonneg_left hX2 (by norm_num : (0 : ℝ) ≤ 5)).trans_eq (by ring))
  have h5lt : fivePlaceProduct x z < ((x : ℝ) ^ 2 + (z : ℝ) ^ 2) ^ (-δ_S / 2) := by
    have hxz_pos : 0 < (x : ℝ) ^ 2 + (z : ℝ) ^ 2 := by
      have hx2 : 0 < (x : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hx_ne)
      positivity
    have hlb : (20 * C ^ 2) ^ (-δ_S / 2) * (2 : ℝ) ^ (-δ_S * (2 + η) * (k : ℝ)) ≤
        ((x : ℝ) ^ 2 + (z : ℝ) ^ 2) ^ (-δ_S / 2) := by
      have h1 := Real.rpow_le_rpow_of_nonpos hxz_pos hnorm_le (by linarith : -δ_S / 2 ≤ 0)
      have h2 : ((20 * C ^ 2) * (2 : ℝ) ^ (2 * (2 + η) * (k : ℝ))) ^ (-δ_S / 2) =
          (20 * C ^ 2) ^ (-δ_S / 2) * (2 : ℝ) ^ (-δ_S * (2 + η) * (k : ℝ)) := by
        rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 20 * C ^ 2)
            (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * (2 + η) * (k : ℝ))),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 2; ring
      rwa [h2] at h1
    have hlt_mid : 16 * C * (k : ℝ) ^ C * (2 : ℝ) ^ (-σ * (k : ℝ)) <
        (20 * C ^ 2) ^ (-δ_S / 2) * (2 : ℝ) ^ (-δ_S * (2 + η) * (k : ℝ)) := by
      have h2e : (2 : ℝ) ^ (-σ * (k : ℝ)) ≤
          (2 : ℝ) ^ (-(σ / 2) * (k : ℝ)) * (2 : ℝ) ^ (-δ_S * (2 + η) * (k : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h1 : -σ ≤ -(σ / 2) - δ_S * (2 + η) := by linarith [hδS_le]
        exact (mul_le_mul_of_nonneg_right h1 hk_pos.le).trans_eq (by ring)
      have h1 : 16 * C * (k : ℝ) ^ C * (2 : ℝ) ^ (-σ * (k : ℝ)) ≤
          (16 * C * (k : ℝ) ^ C * (2 : ℝ) ^ (-(σ / 2) * (k : ℝ))) *
            (2 : ℝ) ^ (-δ_S * (2 + η) * (k : ℝ)) := by
        have := mul_le_mul_of_nonneg_left h2e (by positivity : 0 ≤ 16 * C * (k : ℝ) ^ C)
        exact this.trans_eq (by ring)
      have h2 := mul_lt_mul_of_pos_right hk3
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-δ_S * (2 + η) * (k : ℝ)))
      exact lt_of_le_of_lt h1 h2
    exact lt_of_le_of_lt (h5prim.trans h5prod_XZ) (lt_of_lt_of_le hlt_mid hlb)
  obtain ⟨i, hi⟩ := hcover x z hprim hx_ne hz_ne (hxz_ne hXZ_ne) hH_le h5lt
  have hsi_ne1 : slopes i ≠ 1 := by
    intro h1
    rw [h1] at hi
    have hxq : (x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hx_ne
    have hzxq : (z : ℚ) = (x : ℚ) := (div_eq_one_iff_eq hxq).mp hi
    exact hxz_ne hXZ_ne (by exact_mod_cast hzxq.symm)
  have hgap_le := hminGap_le i hsi_ne1
  have hratio_eq : (Z : ℝ) / (X : ℝ) = (slopes i : ℝ) := by
    have hXr : (X : ℝ) = (g : ℝ) * (x : ℝ) := by exact_mod_cast hXg.symm
    have hZr : (Z : ℝ) = (g : ℝ) * (z : ℝ) := by exact_mod_cast hZg.symm
    have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hir : (z : ℝ) / (x : ℝ) = (slopes i : ℝ) := by exact_mod_cast hi
    rw [hXr, hZr, mul_div_mul_left _ _ hg_ne, hir]
  rw [hratio_eq] at hratio_small
  have hlt_mg : |(slopes i : ℝ) - 1| < minGap := lt_of_lt_of_le hratio_small (min_le_right _ _)
  linarith

/-- **Lemma 16 (`lem:separation`):** Conditional solely on `SchlickeweiFivePlaceSubspace`,
for any `0 < τ < 1`, `ε, η, σ > 0` with `τ + η + ε + σ < 1`, and `C ≥ 1`, there exists `k₀`
such that for all `k ≥ k₀`, with `m := ⌊(1 - τ) k⌋`, every `{3, 5, 7}`-smooth `D` with `k⁻¹ log_2 D - 1 ≤ η`, every
`r ≥ r₀ := ⌈(τ + max 0 (k⁻¹ log_2 D - 1) + ε + σ) k⌉`, and every real `0 ≤ R ≤ k^C · 2^{ε k}`, reduction modulo `2^r` is
injective on the integers `d` with `|d - t · 2^{k+m} / D| ≤ R` for some integer `t`, `|t| ≤ C D 2^{-m}`. -/
theorem five_place_wrap_separation
    (hsub : SchlickeweiFivePlaceSubspace)
    {τ ε η σ C : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε : 0 < ε) (hη : 0 < η) (hσ : 0 < σ)
    (hsum : τ + η + ε + σ < 1) (hC : 1 ≤ C) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ D : ℕ, IsSmooth357 D →
        Real.logb 2 (D : ℝ) / (k : ℝ) - 1 ≤ η →
        let m : ℕ := Nat.floor ((1 - τ) * (k : ℝ))
        let ω : ℝ := Real.logb 2 (D : ℝ) / (k : ℝ) - 1
        let r₀ : ℕ := Nat.ceil ((τ + max 0 ω + ε + σ) * (k : ℝ))
        ∀ r : ℕ, r₀ ≤ r →
          ∀ R : ℝ, 0 ≤ R → R ≤ (k : ℝ) ^ C * (2 : ℝ) ^ (ε * (k : ℝ)) →
            ∀ d₁ d₂ t₁ t₂ : ℤ,
              |(d₁ : ℝ) - (t₁ : ℝ) * (2 : ℝ) ^ (k + m) / (D : ℝ)| ≤ R →
              |(d₂ : ℝ) - (t₂ : ℝ) * (2 : ℝ) ^ (k + m) / (D : ℝ)| ≤ R →
              |(t₁ : ℝ)| ≤ C * (D : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) →
              |(t₂ : ℝ)| ≤ C * (D : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) →
              (2 : ℤ) ^ r ∣ (d₁ - d₂) →
              d₁ = d₂ := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  set δ_S : ℝ := min (1 / 2 : ℝ) (σ / (2 * (2 + η)))
  have hδS_pos : 0 < δ_S := lt_min (by norm_num) (div_pos hσ (by linarith))
  have hδS_le : δ_S * (2 + η) ≤ σ / 2 := by
    have h1 : δ_S ≤ σ / (2 * (2 + η)) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 2 + η)
    have hsimp : σ / (2 * (2 + η)) * (2 + η) = σ / 2 := by field_simp [show (2 + η) ≠ 0 by linarith]; all_goals ring
    rwa [hsimp] at hmul
  obtain ⟨H₀, R_sub, slopes, hcover⟩ := hsub δ_S hδS_pos
  -- Minimum nonzero gap |(slopes i : ℝ) - 1| across all finitely many slopes ≠ 1:
  set badIdx : Finset (Fin R_sub) := Finset.univ.filter (fun i => slopes i ≠ 1)
  set minGap : ℝ :=
    if h : badIdx.Nonempty then
      (badIdx.image (fun i => |(slopes i : ℝ) - 1|)).min' (Finset.Nonempty.image h _)
    else 1
  have hminGap_pos : 0 < minGap := by
    dsimp [minGap]
    split_ifs with h
    · have hmem := Finset.min'_mem (badIdx.image (fun i => |(slopes i : ℝ) - 1|)) (Finset.Nonempty.image h _)
      rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
      rw [← heq]
      have hne : slopes i ≠ 1 := (Finset.mem_filter.mp hi).2
      have hner : (slopes i : ℝ) ≠ 1 := by exact_mod_cast hne
      exact abs_pos.mpr (sub_ne_zero.mpr hner)
    · norm_num
  have hminGap_le : ∀ i : Fin R_sub, slopes i ≠ 1 → minGap ≤ |(slopes i : ℝ) - 1| := by
    intro i hi
    have hmem : i ∈ badIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hne : badIdx.Nonempty := ⟨i, hmem⟩
    dsimp [minGap]
    rw [dite_eq_left hne]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
  -- Gather all finite thresholds K₁..K₅ depending ONLY on (τ, ε, η, σ, C, H₀, minGap):
  have hgap1 : 0 < 1 - τ - η - ε := by linarith
  have hgap2 : 0 < 1 - τ := by linarith
  have hgap3 : 0 < (2 - τ) - (τ + η + ε + σ) := by linarith
  obtain ⟨K₁, hK₁⟩ := poly_rpow_lt_const (A := 2) (B := 1) (α := τ + σ) (C := C)
    (by norm_num) (by norm_num) (by linarith) (by linarith)
  obtain ⟨K₂, hK₂⟩ := poly_rpow_lt_const (A := 4) (B := min (1 / 2) minGap) (α := 1 - τ - η - ε) (C := C)
    (by norm_num) (lt_min (by norm_num) hminGap_pos) hgap1 (by linarith)
  obtain ⟨K₃, hK₃⟩ := poly_rpow_lt_const (A := 16 * C) (B := (20 * C ^ 2) ^ (-δ_S / 2)) (α := σ / 2) (C := C)
    (by positivity) (by positivity) (by linarith) (by linarith)
  obtain ⟨K₄, hK₄⟩ := poly_rpow_lt_const (A := 8 * C * max 1 H₀) (B := 1) (α := 1 - τ) (C := 0)
    (by have : 0 < max (1 : ℝ) H₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _); positivity)
    (by norm_num) hgap2 le_rfl
  set K₅ : ℕ := Nat.ceil (3 / ((2 - τ) - (τ + η + ε + σ))) + 1
  refine ⟨max (max (max K₁ K₂) (max K₃ K₄)) (max K₅ 2), ?_⟩
  intro k hk D hD hDω m ω r₀ r hr R hR0 hR d₁ d₂ t₁ t₂ hloc1 hloc2 ht1 ht2 hdiv
  have hkK1 : K₁ ≤ k := by omega
  have hkK2 : K₂ ≤ k := by omega
  have hkK3 : K₃ ≤ k := by omega
  have hkK4 : K₄ ≤ k := by omega
  have hkK5 : K₅ ≤ k := by omega
  have hk_ge2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD.1
  have hD_eq : (D : ℝ) = (2 : ℝ) ^ ((1 + ω) * (k : ℝ)) := by
    dsimp [ω]
    have hexp : (1 + (Real.logb 2 (D : ℝ) / (k : ℝ) - 1)) * (k : ℝ) = Real.logb 2 (D : ℝ) := by
      field_simp [hk_pos.ne']; all_goals ring
    rw [hexp, Real.rpow_logb (by norm_num) (by norm_num) hD_pos]
  have hD_le : (D : ℝ) ≤ (2 : ℝ) ^ ((1 + η) * (k : ℝ)) := by
    rw [hD_eq]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (by linarith : 1 + ω ≤ 1 + η) hk_pos.le
  have hm_gt : (1 - τ) * (k : ℝ) - 1 < (m : ℝ) := by
    dsimp [m]; have := Nat.lt_floor_add_one ((1 - τ) * (k : ℝ)); linarith
  have hm_le : (m : ℝ) ≤ (1 - τ) * (k : ℝ) := by
    dsimp [m]; exact Nat.floor_le (mul_nonneg hgap2.le hk_pos.le)
  have hr0_ge : (τ + max 0 ω + ε + σ) * (k : ℝ) ≤ (r₀ : ℝ) := by
    dsimp [r₀]; exact Nat.le_ceil _
  have hr0_lt : (r₀ : ℝ) < (τ + max 0 ω + ε + σ) * (k : ℝ) + 1 := by
    dsimp [r₀]
    have hnn : 0 ≤ (τ + max 0 ω + ε + σ) * (k : ℝ) := by
      have : 0 ≤ max 0 ω := le_max_left _ _; positivity
    exact Nat.ceil_lt_add_one hnn
  have hr0_le_km : r₀ ≤ k + m := by
    have hmax_le : max 0 ω ≤ η := max_le hη.le hDω
    have h3 : 3 / ((2 - τ) - (τ + η + ε + σ)) < (k : ℝ) := by
      have h1 : 3 / ((2 - τ) - (τ + η + ε + σ)) ≤ (Nat.ceil (3 / ((2 - τ) - (τ + η + ε + σ))) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (3 / ((2 - τ) - (τ + η + ε + σ))) : ℝ) + 1 ≤ (k : ℝ) := by
        dsimp [K₅] at hkK5; exact_mod_cast hkK5
      linarith
    have hmul := (div_lt_iff₀ hgap3).mp h3
    have hlt : (r₀ : ℝ) < ((k + m : ℕ) : ℝ) := by
      push_cast
      have hmaxk : (τ + max 0 ω + ε + σ) * (k : ℝ) ≤ (τ + η + ε + σ) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hk_pos.le
      have hid : (k : ℝ) * ((2 - τ) - (τ + η + ε + σ)) =
          (k : ℝ) + (1 - τ) * (k : ℝ) - (τ + η + ε + σ) * (k : ℝ) := by ring
      linarith
    exact_mod_cast hlt.le
  -- Assume for contradiction d₁ ≠ d₂:
  by_contra hdne
  have hdiv0 : (2 : ℤ) ^ r₀ ∣ (d₁ - d₂) :=
    dvd_trans (pow_dvd_pow (2 : ℤ) hr) hdiv
  rcases hdiv0 with ⟨a, ha_eq⟩
  have ha_ne : a ≠ 0 := by
    intro h0; rw [h0, mul_zero] at ha_eq; exact hdne (sub_eq_zero.mp ha_eq)
  set t : ℤ := t₁ - t₂
  have hdiff_loc : |(d₁ : ℝ) - (d₂ : ℝ) - (t : ℝ) * (2 : ℝ) ^ (k + m) / (D : ℝ)| ≤ 2 * R := by
    have hsplit : (d₁ : ℝ) - (d₂ : ℝ) - (t : ℝ) * (2 : ℝ) ^ (k + m) / (D : ℝ) =
        ((d₁ : ℝ) - (t₁ : ℝ) * (2 : ℝ) ^ (k + m) / (D : ℝ)) -
        ((d₂ : ℝ) - (t₂ : ℝ) * (2 : ℝ) ^ (k + m) / (D : ℝ)) := by
      have : (t : ℝ) = (t₁ : ℝ) - (t₂ : ℝ) := by dsimp [t]; push_cast; rfl
      rw [this]; ring
    rw [hsplit]
    calc |_ - _| ≤ |(d₁ : ℝ) - (t₁ : ℝ) * (2 : ℝ) ^ (k + m) / (D : ℝ)| +
            |(d₂ : ℝ) - (t₂ : ℝ) * (2 : ℝ) ^ (k + m) / (D : ℝ)| := abs_sub _ _
      _ ≤ R + R := add_le_add hloc1 hloc2
      _ = 2 * R := by ring
  have h2R_lt : 2 * R < (2 : ℝ) ^ r₀ := by
    have hk1 := hK₁ k hkK1
    have hr0_lb : (τ + ε + σ) * (k : ℝ) ≤ (r₀ : ℝ) :=
      (mul_le_mul_of_nonneg_right (by linarith [le_max_left (0 : ℝ) ω]) hk_pos.le).trans hr0_ge
    have hpow_ge : (2 : ℝ) ^ ((τ + ε + σ) * (k : ℝ)) ≤ (2 : ℝ) ^ r₀ := by
      rw [← Real.rpow_natCast (2 : ℝ) r₀]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hr0_lb
    have hmul : 2 * R ≤ 2 * (k : ℝ) ^ C * (2 : ℝ) ^ (ε * (k : ℝ)) :=
      (mul_le_mul_of_nonneg_left hR (by norm_num)).trans_eq (by ring)
    have hlt1 : 2 * (k : ℝ) ^ C * (2 : ℝ) ^ (ε * (k : ℝ)) < (2 : ℝ) ^ ((τ + ε + σ) * (k : ℝ)) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ ((τ + ε + σ) * (k : ℝ)) := by positivity
      have hm := mul_lt_mul_of_pos_right hk1 hpos
      have hlhs : 2 * (k : ℝ) ^ C * (2 : ℝ) ^ (-(τ + σ) * (k : ℝ)) *
          (2 : ℝ) ^ ((τ + ε + σ) * (k : ℝ)) = 2 * (k : ℝ) ^ C * (2 : ℝ) ^ (ε * (k : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 2; ring
      rw [hlhs, one_mul] at hm
      exact hm
    exact lt_of_le_of_lt hmul (lt_of_lt_of_le hlt1 hpow_ge)
  have ht_ne : t ≠ 0 := by
    intro ht0
    have ht0r : (t : ℝ) = 0 := by exact_mod_cast ht0
    have h1 : |(d₁ : ℝ) - (d₂ : ℝ)| ≤ 2 * R := by simpa [ht0r] using hdiff_loc
    have hmodr : (d₁ : ℝ) - (d₂ : ℝ) = (2 : ℝ) ^ r₀ * (a : ℝ) := by exact_mod_cast ha_eq
    rw [hmodr, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ r₀)] at h1
    have ha1 : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha_ne
    have hge : (2 : ℝ) ^ r₀ ≤ (2 : ℝ) ^ r₀ * |(a : ℝ)| := by
      calc (2 : ℝ) ^ r₀ = (2 : ℝ) ^ r₀ * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ r₀ * |(a : ℝ)| := mul_le_mul_of_nonneg_left ha1 (by positivity)
    linarith
  have ht_le : |(t : ℝ)| ≤ 2 * C * (D : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := by
    have : (t : ℝ) = (t₁ : ℝ) - (t₂ : ℝ) := by dsimp [t]; push_cast; rfl
    rw [this]
    calc |(t₁ : ℝ) - (t₂ : ℝ)| ≤ |(t₁ : ℝ)| + |(t₂ : ℝ)| := abs_sub _ _
      _ ≤ C * (D : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) + C * (D : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) :=
          add_le_add ht1 ht2
      _ = 2 * C * (D : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := by ring
  set M : ℤ := (2 : ℤ) ^ (k + m - r₀)
  set X : ℤ := t * M
  set Z : ℤ := a * (D : ℤ)
  have hM_pos : (0 : ℝ) < (2 : ℝ) ^ (k + m - r₀) := by positivity
  have hX_ne : X ≠ 0 := mul_ne_zero ht_ne (by positivity)
  have hZ_ne : Z ≠ 0 := mul_ne_zero ha_ne (Int.natCast_ne_zero.mpr hD.1.ne')
  have hZX_le : |(Z : ℝ) - (X : ℝ)| ≤ 2 * R * (D : ℝ) / (2 : ℝ) ^ r₀ := by
    have h2r0_pos : (0 : ℝ) < (2 : ℝ) ^ r₀ := by positivity
    have hscale : (Z : ℝ) - (X : ℝ) = ((D : ℝ) / (2 : ℝ) ^ r₀) *
        ((d₁ : ℝ) - (d₂ : ℝ) - (t : ℝ) * (2 : ℝ) ^ (k + m) / (D : ℝ)) := by
      have hmodr : (d₁ : ℝ) - (d₂ : ℝ) = (2 : ℝ) ^ r₀ * (a : ℝ) := by exact_mod_cast ha_eq
      have hpow : (2 : ℝ) ^ (k + m) = (2 : ℝ) ^ (k + m - r₀) * (2 : ℝ) ^ r₀ := by
        rw [← pow_add, Nat.sub_add_cancel hr0_le_km]
      have hXr : (X : ℝ) = (t : ℝ) * (2 : ℝ) ^ (k + m - r₀) := by
        change ((t * (2 : ℤ) ^ (k + m - r₀) : ℤ) : ℝ) = _; push_cast; rfl
      have hZr : (Z : ℝ) = (a : ℝ) * (D : ℝ) := by
        change ((a * (D : ℤ) : ℤ) : ℝ) = _; push_cast; rfl
      rw [hmodr, hpow, hXr, hZr]; field_simp [h2r0_pos.ne', hD_pos.ne']; all_goals ring
    rw [hscale, abs_mul, abs_of_pos (div_pos hD_pos h2r0_pos)]
    calc (D : ℝ) / (2 : ℝ) ^ r₀ * |(d₁ : ℝ) - (d₂ : ℝ) - (t : ℝ) * (2 : ℝ) ^ (k + m) / (D : ℝ)|
        ≤ (D : ℝ) / (2 : ℝ) ^ r₀ * (2 * R) := mul_le_mul_of_nonneg_left hdiff_loc (by positivity)
      _ = 2 * R * (D : ℝ) / (2 : ℝ) ^ r₀ := by ring
  have hXabs : |(X : ℝ)| = |(t : ℝ)| * (2 : ℝ) ^ (k + m - r₀) := by
    have hXr : (X : ℝ) = (t : ℝ) * (2 : ℝ) ^ (k + m - r₀) := by
      change ((t * (2 : ℤ) ^ (k + m - r₀) : ℤ) : ℝ) = _; push_cast; rfl
    rw [hXr, abs_mul, abs_of_pos hM_pos]
  have hX_ge_M : (2 : ℝ) ^ (k + m - r₀) ≤ |(X : ℝ)| := by
    rw [hXabs]
    have ht1' : (1 : ℝ) ≤ |(t : ℝ)| := by exact_mod_cast Int.one_le_abs ht_ne
    exact le_mul_of_one_le_left hM_pos.le ht1'
  have hratio_small : |(Z : ℝ) / (X : ℝ) - 1| < min (1 / 2) minGap := by
    have hXr_ne : (X : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hX_ne
    have h1 : |(Z : ℝ) / (X : ℝ) - 1| = |(Z : ℝ) - (X : ℝ)| / |(X : ℝ)| := by
      rw [← abs_div]; congr 1; field_simp [hXr_ne]; all_goals ring
    rw [h1]
    have h2 : |(Z : ℝ) - (X : ℝ)| / |(X : ℝ)| ≤ 2 * R * (D : ℝ) / (2 : ℝ) ^ (k + m) := by
      have hpow : (2 : ℝ) ^ r₀ * (2 : ℝ) ^ (k + m - r₀) = (2 : ℝ) ^ (k + m) := by
        rw [← pow_add, Nat.add_sub_of_le hr0_le_km]
      calc |(Z : ℝ) - (X : ℝ)| / |(X : ℝ)|
          ≤ (2 * R * (D : ℝ) / (2 : ℝ) ^ r₀) / (2 : ℝ) ^ (k + m - r₀) :=
            div_le_div₀ (by positivity) hZX_le hM_pos hX_ge_M
        _ = 2 * R * (D : ℝ) / ((2 : ℝ) ^ r₀ * (2 : ℝ) ^ (k + m - r₀)) := by
            rw [div_div]
        _ = 2 * R * (D : ℝ) / (2 : ℝ) ^ (k + m) := by rw [hpow]
    have h2km_ge : (2 : ℝ) ^ ((2 - τ) * (k : ℝ) - 1) ≤ (2 : ℝ) ^ (k + m) := by
      rw [← Real.rpow_natCast (2 : ℝ) (k + m)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast; linarith [show (2 - τ) * (k : ℝ) = (k : ℝ) + (1 - τ) * (k : ℝ) by ring]
    have h3 : 2 * R * (D : ℝ) / (2 : ℝ) ^ (k + m) ≤
        4 * (k : ℝ) ^ C * (2 : ℝ) ^ (-(1 - τ - η - ε) * (k : ℝ)) := by
      have hnum : 2 * R * (D : ℝ) ≤ 2 * ((k : ℝ) ^ C * (2 : ℝ) ^ (ε * (k : ℝ))) *
          (2 : ℝ) ^ ((1 + η) * (k : ℝ)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hR (by norm_num)) hD_le hD_pos.le (by positivity)
      have hdiv_le : 2 * R * (D : ℝ) / (2 : ℝ) ^ (k + m) ≤
          (2 * ((k : ℝ) ^ C * (2 : ℝ) ^ (ε * (k : ℝ))) * (2 : ℝ) ^ ((1 + η) * (k : ℝ))) /
            (2 : ℝ) ^ ((2 - τ) * (k : ℝ) - 1) :=
        div_le_div₀ (by positivity) hnum (by positivity) h2km_ge
      have hsimp : (2 * ((k : ℝ) ^ C * (2 : ℝ) ^ (ε * (k : ℝ))) * (2 : ℝ) ^ ((1 + η) * (k : ℝ))) /
          (2 : ℝ) ^ ((2 - τ) * (k : ℝ) - 1) =
          4 * (k : ℝ) ^ C * (2 : ℝ) ^ (-(1 - τ - η - ε) * (k : ℝ)) := by
        have hsub : (2 : ℝ) ^ ((2 - τ) * (k : ℝ) - 1) = (2 : ℝ) ^ ((2 - τ) * (k : ℝ)) / 2 := by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        rw [hsub, div_div_eq_mul_div]
        have hcomb : (2 : ℝ) ^ (ε * (k : ℝ)) * (2 : ℝ) ^ ((1 + η) * (k : ℝ)) /
            (2 : ℝ) ^ ((2 - τ) * (k : ℝ)) = (2 : ℝ) ^ (-(1 - τ - η - ε) * (k : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
        calc 2 * ((k : ℝ) ^ C * (2 : ℝ) ^ (ε * (k : ℝ))) * (2 : ℝ) ^ ((1 + η) * (k : ℝ)) * 2 /
              (2 : ℝ) ^ ((2 - τ) * (k : ℝ))
            = 4 * (k : ℝ) ^ C * ((2 : ℝ) ^ (ε * (k : ℝ)) * (2 : ℝ) ^ ((1 + η) * (k : ℝ)) /
                (2 : ℝ) ^ ((2 - τ) * (k : ℝ))) := by ring
          _ = 4 * (k : ℝ) ^ C * (2 : ℝ) ^ (-(1 - τ - η - ε) * (k : ℝ)) := by rw [hcomb]
      exact hdiv_le.trans_eq hsimp
    exact lt_of_le_of_lt (h2.trans h3) (hK₂ k hkK2)
  have hZ_le_2X : |(Z : ℝ)| ≤ 2 * |(X : ℝ)| := by
    have hhalf : |(Z : ℝ) / (X : ℝ) - 1| < 1 / 2 := lt_of_lt_of_le hratio_small (min_le_left _ _)
    have hXr_ne : (X : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hX_ne
    have h1 : |(Z : ℝ) / (X : ℝ)| ≤ 3 / 2 := by
      have := abs_sub_abs_le_abs_sub ((Z : ℝ) / (X : ℝ)) 1
      rw [abs_one] at this; linarith
    rw [abs_div] at h1
    have := (div_le_iff₀ (abs_pos.mpr hXr_ne)).mp h1
    linarith
  -- Show 2^m > 4 C * max 1 H₀ (used both for X ≠ Z and primitive height H₀ ≤ |x|):
  have h2m_big : 4 * C * max 1 H₀ < (2 : ℝ) ^ m := by
    have hk4 := hK₄ k hkK4
    simp only [Real.rpow_zero, mul_one] at hk4
    have hmul := mul_lt_mul_of_pos_right hk4 (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((1 - τ) * (k : ℝ)))
    have hcancel : 8 * C * max 1 H₀ * (2 : ℝ) ^ (-(1 - τ) * (k : ℝ)) *
        (2 : ℝ) ^ ((1 - τ) * (k : ℝ)) = 8 * C * max 1 H₀ := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have : -(1 - τ) * (k : ℝ) + (1 - τ) * (k : ℝ) = 0 := by ring
      rw [this, Real.rpow_zero, mul_one]
    rw [hcancel, one_mul] at hmul
    have hm_pow : (2 : ℝ) ^ ((1 - τ) * (k : ℝ)) / 2 < (2 : ℝ) ^ m := by
      have hsub : (2 : ℝ) ^ ((1 - τ) * (k : ℝ) - 1) = (2 : ℝ) ^ ((1 - τ) * (k : ℝ)) / 2 := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      rw [← hsub, ← Real.rpow_natCast (2 : ℝ) m]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hm_gt
    linarith [show 8 * C * max 1 H₀ = 2 * (4 * C * max 1 H₀) by ring]
  have hXZ_ne : X ≠ Z := by
    intro hEq
    have habs : t.natAbs * 2 ^ (k + m - r₀) = a.natAbs * D := by
      have := congrArg Int.natAbs hEq
      simpa [X, Z, M, Int.natAbs_mul] using this
    have hdvd : D ∣ t.natAbs * 2 ^ (k + m - r₀) := ⟨a.natAbs, habs.trans (Nat.mul_comm _ _)⟩
    have hDdvd : D ∣ t.natAbs := (isSmooth357_coprime_two_pow hD _).dvd_of_dvd_mul_right hdvd
    have hDle : (D : ℝ) ≤ |(t : ℝ)| := by
      have : (t.natAbs : ℝ) = |(t : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [← this]; exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr ht_ne) hDdvd
    have h1 : (D : ℝ) ≤ 2 * C * (D : ℝ) / (2 : ℝ) ^ m := by
      have hneg : (2 : ℝ) ^ (-(m : ℝ)) = ((2 : ℝ) ^ m)⁻¹ := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      rw [hneg, ← div_eq_mul_inv] at ht_le
      exact hDle.trans ht_le
    have h2 : (2 : ℝ) ^ m ≤ 2 * C := by
      have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mp h1
      have : (D : ℝ) * (2 : ℝ) ^ m ≤ (D : ℝ) * (2 * C) := hmul.trans_eq (by ring)
      exact le_of_mul_le_mul_left this hD_pos
    have h3 : 1 ≤ max (1 : ℝ) H₀ := le_max_left _ _
    have h4 : 4 * C ≤ 4 * C * max 1 H₀ := le_mul_of_one_le_right (by linarith) h3
    linarith
  -- Five-place product bound for (X, Z):
  have h5prod_XZ : fivePlaceProduct X Z ≤ 16 * C * (k : ℝ) ^ C * (2 : ℝ) ^ (-σ * (k : ℝ)) := by
    have hXZ_ne' : X * Z ≠ 0 := mul_ne_zero hX_ne hZ_ne
    have h2dvd : (2 : ℤ) ^ (k + m - r₀) ∣ X * Z := dvd_mul_of_dvd_left ⟨t, by ring⟩ Z
    have hp2 : padicAbs 2 (X * Z) ≤ ((2 : ℝ) ^ (k + m - r₀))⁻¹ :=
      padicAbs_le_of_pow_dvd hXZ_ne' h2dvd
    have hp357 : padicAbs 3 (X * Z) * padicAbs 5 (X * Z) * padicAbs 7 (X * Z) ≤ (D : ℝ)⁻¹ := by
      rw [padicAbs_mul X Z, padicAbs_mul X Z, padicAbs_mul X Z]
      have h3x := padicAbs_le_one (by decide : 1 ≤ 3) X
      have h5x := padicAbs_le_one (by decide : 1 ≤ 5) X
      have h7x := padicAbs_le_one (by decide : 1 ≤ 7) X
      have hle_Z : padicAbs 3 X * padicAbs 3 Z * (padicAbs 5 X * padicAbs 5 Z) *
          (padicAbs 7 X * padicAbs 7 Z) ≤ padicAbs 3 Z * padicAbs 5 Z * padicAbs 7 Z := by
        have h1 : padicAbs 3 X * padicAbs 3 Z ≤ padicAbs 3 Z :=
          mul_le_of_le_one_left (padicAbs_nonneg _ _) h3x
        have h2 : padicAbs 5 X * padicAbs 5 Z ≤ padicAbs 5 Z :=
          mul_le_of_le_one_left (padicAbs_nonneg _ _) h5x
        have h3 : padicAbs 7 X * padicAbs 7 Z ≤ padicAbs 7 Z :=
          mul_le_of_le_one_left (padicAbs_nonneg _ _) h7x
        exact mul_le_mul (mul_le_mul h1 h2 (mul_nonneg (padicAbs_nonneg _ _) (padicAbs_nonneg _ _))
          (padicAbs_nonneg _ _)) h3 (mul_nonneg (padicAbs_nonneg _ _) (padicAbs_nonneg _ _))
          (mul_nonneg (padicAbs_nonneg _ _) (padicAbs_nonneg _ _))
      exact hle_Z.trans (isSmooth357_padicAbs_prod_le hD hZ_ne ⟨a, by dsimp [Z]; ring⟩)
    have hXZ_abs : |(X : ℝ) - (Z : ℝ)| ≤ 2 * R * (D : ℝ) / (2 : ℝ) ^ r₀ := by
      rw [abs_sub_comm]; exact hZX_le
    have hZ_abs : |(Z : ℝ)| ≤ 2 * (|(t : ℝ)| * (2 : ℝ) ^ (k + m - r₀)) := by
      rwa [hXabs] at hZ_le_2X
    have h2r0_pos : (0 : ℝ) < (2 : ℝ) ^ r₀ := by positivity
    unfold fivePlaceProduct
    have hstep1 :
        |(X : ℝ) - (Z : ℝ)| * |(Z : ℝ)| * padicAbs 2 (X * Z) *
            padicAbs 3 (X * Z) * padicAbs 5 (X * Z) * padicAbs 7 (X * Z) ≤
          (2 * R * (D : ℝ) / (2 : ℝ) ^ r₀) * (2 * (|(t : ℝ)| * (2 : ℝ) ^ (k + m - r₀))) *
            ((2 : ℝ) ^ (k + m - r₀))⁻¹ * (D : ℝ)⁻¹ := by
      have ha : |(X : ℝ) - (Z : ℝ)| * |(Z : ℝ)| ≤
          (2 * R * (D : ℝ) / (2 : ℝ) ^ r₀) * (2 * (|(t : ℝ)| * (2 : ℝ) ^ (k + m - r₀))) :=
        mul_le_mul hXZ_abs hZ_abs (abs_nonneg _) (by positivity)
      have hb : padicAbs 2 (X * Z) * (padicAbs 3 (X * Z) * padicAbs 5 (X * Z) * padicAbs 7 (X * Z)) ≤
          ((2 : ℝ) ^ (k + m - r₀))⁻¹ * (D : ℝ)⁻¹ :=
        mul_le_mul hp2 hp357
          (mul_nonneg (mul_nonneg (padicAbs_nonneg _ _) (padicAbs_nonneg _ _)) (padicAbs_nonneg _ _))
          (by positivity)
      have hmul := mul_le_mul ha hb
        (mul_nonneg (padicAbs_nonneg _ _)
          (mul_nonneg (mul_nonneg (padicAbs_nonneg _ _) (padicAbs_nonneg _ _)) (padicAbs_nonneg _ _)))
        (by positivity)
      linarith [show |(X : ℝ) - (Z : ℝ)| * |(Z : ℝ)| * padicAbs 2 (X * Z) *
          padicAbs 3 (X * Z) * padicAbs 5 (X * Z) * padicAbs 7 (X * Z) =
          (|(X : ℝ) - (Z : ℝ)| * |(Z : ℝ)|) *
          (padicAbs 2 (X * Z) * (padicAbs 3 (X * Z) * padicAbs 5 (X * Z) * padicAbs 7 (X * Z))) by ring,
        show (2 * R * (D : ℝ) / (2 : ℝ) ^ r₀) * (2 * (|(t : ℝ)| * (2 : ℝ) ^ (k + m - r₀))) *
          ((2 : ℝ) ^ (k + m - r₀))⁻¹ * (D : ℝ)⁻¹ =
          ((2 * R * (D : ℝ) / (2 : ℝ) ^ r₀) * (2 * (|(t : ℝ)| * (2 : ℝ) ^ (k + m - r₀)))) *
          (((2 : ℝ) ^ (k + m - r₀))⁻¹ * (D : ℝ)⁻¹) by ring]
    have hstep2 :
        (2 * R * (D : ℝ) / (2 : ℝ) ^ r₀) * (2 * (|(t : ℝ)| * (2 : ℝ) ^ (k + m - r₀))) *
            ((2 : ℝ) ^ (k + m - r₀))⁻¹ * (D : ℝ)⁻¹ = 4 * R * |(t : ℝ)| / (2 : ℝ) ^ r₀ := by
      field_simp [hM_pos.ne', hD_pos.ne', h2r0_pos.ne']; all_goals ring
    have hstep3 : 4 * R * |(t : ℝ)| / (2 : ℝ) ^ r₀ ≤
        8 * C * R * (D : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) / (2 : ℝ) ^ r₀ := by
      have hmul := mul_le_mul_of_nonneg_left ht_le (by positivity : 0 ≤ 4 * R)
      have hdiv := div_le_div_of_nonneg_right hmul h2r0_pos.le
      exact hdiv.trans_eq (by ring)
    have hstep4 : 8 * C * R * (D : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) / (2 : ℝ) ^ r₀ ≤
        16 * C * (k : ℝ) ^ C * (2 : ℝ) ^ (-σ * (k : ℝ)) := by
      have h2m_neg : (2 : ℝ) ^ (-(m : ℝ)) ≤ 2 * (2 : ℝ) ^ (-(1 - τ) * (k : ℝ)) := by
        have h1 : (2 : ℝ) ^ (-(m : ℝ)) ≤ (2 : ℝ) ^ (1 - (1 - τ) * (k : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h2 : (2 : ℝ) ^ (1 - (1 - τ) * (k : ℝ)) = 2 * (2 : ℝ) ^ (-(1 - τ) * (k : ℝ)) := by
          rw [show (1 : ℝ) - (1 - τ) * (k : ℝ) = 1 + (-(1 - τ) * (k : ℝ)) by ring,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        rwa [h2] at h1
      have h2r0_lb : (2 : ℝ) ^ ((τ + ω + ε + σ) * (k : ℝ)) ≤ (2 : ℝ) ^ r₀ := by
        rw [← Real.rpow_natCast (2 : ℝ) r₀]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        exact (mul_le_mul_of_nonneg_right (by linarith [le_max_right (0 : ℝ) ω]) hk_pos.le).trans hr0_ge
      have hnum : 8 * C * R * (D : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) ≤
          8 * C * ((k : ℝ) ^ C * (2 : ℝ) ^ (ε * (k : ℝ))) *
            (2 : ℝ) ^ ((1 + ω) * (k : ℝ)) * (2 * (2 : ℝ) ^ (-(1 - τ) * (k : ℝ))) := by
        rw [← hD_eq]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by positivity)) hD_pos.le)
          h2m_neg (by positivity) (by positivity)
      have hdiv := div_le_div₀ (by positivity) hnum (by positivity) h2r0_lb
      have hsimp :
          8 * C * ((k : ℝ) ^ C * (2 : ℝ) ^ (ε * (k : ℝ))) * (2 : ℝ) ^ ((1 + ω) * (k : ℝ)) *
              (2 * (2 : ℝ) ^ (-(1 - τ) * (k : ℝ))) / (2 : ℝ) ^ ((τ + ω + ε + σ) * (k : ℝ)) =
            16 * C * (k : ℝ) ^ C * (2 : ℝ) ^ (-σ * (k : ℝ)) := by
        have hcomb : (2 : ℝ) ^ (ε * (k : ℝ)) * (2 : ℝ) ^ ((1 + ω) * (k : ℝ)) *
            (2 : ℝ) ^ (-(1 - τ) * (k : ℝ)) / (2 : ℝ) ^ ((τ + ω + ε + σ) * (k : ℝ)) =
            (2 : ℝ) ^ (-σ * (k : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
        calc 8 * C * ((k : ℝ) ^ C * (2 : ℝ) ^ (ε * (k : ℝ))) * (2 : ℝ) ^ ((1 + ω) * (k : ℝ)) *
                (2 * (2 : ℝ) ^ (-(1 - τ) * (k : ℝ))) / (2 : ℝ) ^ ((τ + ω + ε + σ) * (k : ℝ))
            = 16 * C * (k : ℝ) ^ C *
                ((2 : ℝ) ^ (ε * (k : ℝ)) * (2 : ℝ) ^ ((1 + ω) * (k : ℝ)) *
                  (2 : ℝ) ^ (-(1 - τ) * (k : ℝ)) / (2 : ℝ) ^ ((τ + ω + ε + σ) * (k : ℝ))) := by ring
          _ = 16 * C * (k : ℝ) ^ C * (2 : ℝ) ^ (-σ * (k : ℝ)) := by rw [hcomb]
      exact hdiv.trans_eq hsimp
    exact (hstep1.trans (by rw [hstep2]; exact hstep3)).trans hstep4
  exact five_place_wrap_contradiction hC hδS_pos hδS_le hk_pos hD hD_pos hD_le ht_ne ha_ne ht_le
    (hK₃ k hkK3) h2m_big hcover hminGap_le hX_ne hZ_ne hXZ_ne hratio_small hZ_le_2X h5prod_XZ

/-! ## 4. Word-Level Bridge, Cauchy–Schwarz, & Exact 60-State Carry-Tree Pairing -/

private def orbitWordC (c : ℕ) : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, n => decStepParity n :: orbitWordC c k (Tc c n)

private def wordOfFn : {L : ℕ} → (Fin L → Bool) → List Bool
  | 0, _ => []
  | _ + 1, w => w 0 :: wordOfFn (fun i => w i.succ)

private lemma orbitWordC_length (c k n : ℕ) : (orbitWordC c k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [orbitWordC, ih]

private lemma wordOfFn_length {L : ℕ} (w : Fin L → Bool) : (wordOfFn w).length = L := by
  induction L with
  | zero => rfl
  | succ L ih => simp [wordOfFn, ih]

private lemma wordOfFn_injective {L : ℕ} : Function.Injective (@wordOfFn L) := by
  induction L with
  | zero => intro w₁ w₂ _; funext i; exact Fin.elim0 i
  | succ L ih =>
      intro w₁ w₂ h
      simp only [wordOfFn, List.cons.injEq] at h
      have htail := ih h.2
      funext i
      refine Fin.cases h.1 (fun j => congrFun htail j) i

private lemma wordOfFn_decParityWordC (c k n : ℕ) :
    wordOfFn (decParityWordC c k n) = orbitWordC c k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      simp only [wordOfFn, orbitWordC, decParityWordC, Fin.val_zero, Function.iterate_zero, id_eq]
      congr 1
      have heq : (fun i : Fin k => decStepParity ((Tc c)^[i.succ.val] n)) =
          decParityWordC c k (Tc c n) := by
        funext i
        simp only [decParityWordC, Fin.val_succ, Function.iterate_succ_apply]
      rw [heq, ih]

private lemma decMultC_succ_left (c k n : ℕ) :
    decMultC c (k + 1) n =
      branchMult (chartOf n) (decStepParity n) * decMultC c k (Tc c n) := by
  induction k with
  | zero => simp [decMultC]
  | succ k ih =>
      rw [show decMultC c (k + 2) n =
          decMultC c (k + 1) n * branchMult (chartOf ((Tc c)^[k + 1] n)) (decStepParity ((Tc c)^[k + 1] n)) from rfl,
        show decMultC c (k + 1) (Tc c n) =
          decMultC c k (Tc c n) * branchMult (chartOf ((Tc c)^[k] (Tc c n))) (decStepParity ((Tc c)^[k] (Tc c n))) from rfl,
        ih, Function.iterate_succ_apply]
      ring

private lemma decMultC_add (c r L n : ℕ) :
    decMultC c (r + L) n = decMultC c r n * decMultC c L ((Tc c)^[r] n) := by
  induction L with
  | zero => simp [decMultC]
  | succ L ih =>
      rw [← Nat.add_assoc]
      rw [show decMultC c (r + L + 1) n =
          decMultC c (r + L) n * branchMult (chartOf ((Tc c)^[r + L] n)) (decStepParity ((Tc c)^[r + L] n)) from rfl,
        show decMultC c (L + 1) ((Tc c)^[r] n) =
          decMultC c L ((Tc c)^[r] n) *
            branchMult (chartOf ((Tc c)^[L] ((Tc c)^[r] n))) (decStepParity ((Tc c)^[L] ((Tc c)^[r] n))) from rfl,
        ih, show (Tc c)^[r + L] n = (Tc c)^[L] ((Tc c)^[r] n) by
          rw [Nat.add_comm r L, Function.iterate_add_apply]]
      ring

private lemma wordChart_orbitWordC {c : ℕ} (hc : c % 10 = 1) (k n : ℕ) :
    wordChart (chartOf n) (orbitWordC c k n) = chartOf ((Tc c)^[k] n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      simp only [orbitWordC, wordChart, Function.iterate_succ_apply]
      rw [← chartOf_Tc hc n, ih]

private lemma wordMult_orbitWordC {c : ℕ} (hc : c % 10 = 1) (k n : ℕ) :
    wordMult (chartOf n) (orbitWordC c k n) = decMultC c k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      simp only [orbitWordC, wordMult]
      rw [← chartOf_Tc hc n, ih, decMultC_succ_left]

private lemma decMultC_add_five_mul_two_pow {c : ℕ} (hc : c % 10 = 1) (k n q : ℕ) :
    decMultC c k (n + 5 * 2 ^ k * q) = decMultC c k n := by
  rw [← wordMult_orbitWordC hc, ← wordMult_orbitWordC hc, ← wordOfFn_decParityWordC,
    ← wordOfFn_decParityWordC]
  have hch : chartOf (n + 5 * 2 ^ k * q) = chartOf n := by
    rw [show n + 5 * 2 ^ k * q = n + 5 * (2 ^ k * q) by ring]; exact chartOf_add_five_mul _ _
  have hw : decParityWordC c k (n + 5 * 2 ^ k * q) = decParityWordC c k n := by
    funext j; exact (iterate_Tc_add_five_mul_two_pow hc k n q).2 j
  rw [hch, hw]

private lemma decOffsetC_eq_of_chart_word {c : ℕ} (hc : c % 10 = 1) {k n₁ n₂ : ℕ}
    (hch : chartOf n₁ = chartOf n₂) (hw : decParityWordC c k n₁ = decParityWordC c k n₂) :
    decOffsetC c k n₁ = decOffsetC c k n₂ := by
  have hstep : ∀ (j : ℕ) (a b : ℕ), chartOf a = chartOf b → decParityWordC c j a = decParityWordC c j b →
      decOffsetC c j a = decOffsetC c j b := by
    intro j
    induction j with
    | zero => intro _ _ _ _; rfl
    | succ j ih =>
        intro a b hab hwb
        have hpar : decStepParity a = decStepParity b := by
          have := congrFun hwb 0
          simpa [decParityWordC] using this
        have hw' : decParityWordC c j (Tc c a) = decParityWordC c j (Tc c b) := by
          funext i
          have := congrFun hwb i.succ
          simpa [decParityWordC, Function.iterate_succ_apply] using this
        have hch' : chartOf (Tc c a) = chartOf (Tc c b) := by
          rw [chartOf_Tc hc, chartOf_Tc hc, hab, hpar]
        have hih := ih (Tc c a) (Tc c b) hch' hw'
        -- Also need decMultC c j (Tc c a) = decMultC c j (Tc c b) and left-recurrence for decOffsetC:
        have hleft : ∀ m x, decOffsetC c (m + 1) x =
            2 * decOffsetC c m (Tc c x) +
              (if decStepParity x then decMultC c m (Tc c x) else 0) := by
          intro m
          induction m with
          | zero => intro x; simp [decOffsetC, decMultC]
          | succ m ihm =>
              intro x
              rw [show decOffsetC c (m + 2) x =
                  decOffsetC c (m + 1) x * branchMult (chartOf ((Tc c)^[m + 1] x)) (decStepParity ((Tc c)^[m + 1] x)) +
                    if decStepParity ((Tc c)^[m + 1] x) then 2 ^ (m + 1) else 0 from rfl,
                show decOffsetC c (m + 1) (Tc c x) =
                  decOffsetC c m (Tc c x) * branchMult (chartOf ((Tc c)^[m] (Tc c x))) (decStepParity ((Tc c)^[m] (Tc c x))) +
                    if decStepParity ((Tc c)^[m] (Tc c x)) then 2 ^ m else 0 from rfl,
                show decMultC c (m + 1) (Tc c x) =
                  decMultC c m (Tc c x) * branchMult (chartOf ((Tc c)^[m] (Tc c x))) (decStepParity ((Tc c)^[m] (Tc c x))) from rfl,
                ihm x, Function.iterate_succ_apply]
              cases hp : decStepParity x <;>
              cases hpm : decStepParity ((Tc c)^[m] (Tc c x)) <;>
                simp only [Bool.false_eq_true, ↓reduceIte, pow_succ] <;> ring
        have hM : decMultC c j (Tc c a) = decMultC c j (Tc c b) := by
          rw [← wordMult_orbitWordC hc, ← wordMult_orbitWordC hc, ← wordOfFn_decParityWordC,
            ← wordOfFn_decParityWordC, hch', hw']
        rw [hleft j a, hleft j b, hih, hpar, hM]
  exact hstep k n₁ n₂ hch hw

private lemma decOffsetC_div_decMultC_eq_sum (c k n : ℕ) :
    (decOffsetC c k n : ℝ) / (decMultC c k n : ℝ) =
      ∑ r ∈ Finset.range k,
        if decStepParity ((Tc c)^[r] n) then (2 : ℝ) ^ r / (decMultC c (r + 1) n : ℝ) else 0 := by
  induction k with
  | zero => simp [decOffsetC, decMultC]
  | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      set a : ℕ := branchMult (chartOf ((Tc c)^[k] n)) (decStepParity ((Tc c)^[k] n))
      have ha_pos : (0 : ℝ) < (a : ℝ) :=
        Nat.cast_pos.mpr (branchMult_pos _ _)
      have hOff : decOffsetC c (k + 1) n =
          decOffsetC c k n * a + if decStepParity ((Tc c)^[k] n) then 2 ^ k else 0 := rfl
      have hMul : decMultC c (k + 1) n = decMultC c k n * a := rfl
      rw [hOff, hMul]
      cases hp : decStepParity ((Tc c)^[k] n)
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_mul]
        rw [mul_div_mul_right _ _ ha_pos.ne']
      · simp only [↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [add_div, mul_div_mul_right _ _ ha_pos.ne']

private lemma Tc_intercept_bound_of_mult_floor {c n j : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hfloor : ∀ r ≤ j, (2 : ℝ) ^ ((1 - ε) * (r : ℝ)) ≤ (decMultC c r n : ℝ)) :
    (decOffsetC c j n : ℝ) / (decMultC c j n : ℝ) ≤ (j : ℝ) * (2 : ℝ) ^ (ε * (j : ℝ)) := by
  rw [decOffsetC_div_decMultC_eq_sum]
  have hterm : ∀ r ∈ Finset.range j,
      (if decStepParity ((Tc c)^[r] n) then (2 : ℝ) ^ r / (decMultC c (r + 1) n : ℝ) else 0) ≤
        (2 : ℝ) ^ (ε * (j : ℝ)) := by
    intro r hr
    have hrj : r + 1 ≤ j := Finset.mem_range.mp hr
    split_ifs
    · have hfl := hfloor (r + 1) hrj
      have h1 : (2 : ℝ) ^ r / (decMultC c (r + 1) n : ℝ) ≤
          (2 : ℝ) ^ r / (2 : ℝ) ^ ((1 - ε) * ((r + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfl
      have h2 : (2 : ℝ) ^ r / (2 : ℝ) ^ ((1 - ε) * ((r + 1 : ℕ) : ℝ)) =
          (2 : ℝ) ^ (ε * ((r + 1 : ℕ) : ℝ) - 1) := by
        rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1; push_cast; ring
      have h3 : (2 : ℝ) ^ (ε * ((r + 1 : ℕ) : ℝ) - 1) ≤ (2 : ℝ) ^ (ε * (j : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hrj_r : ((r + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hrj
        linarith [mul_le_mul_of_nonneg_left hrj_r hε.le]
      exact h1.trans (by rw [h2]; exact h3)
    · positivity
  calc ∑ r ∈ Finset.range j,
          (if decStepParity ((Tc c)^[r] n) then (2 : ℝ) ^ r / (decMultC c (r + 1) n : ℝ) else 0)
      ≤ ∑ _r ∈ Finset.range j, (2 : ℝ) ^ (ε * (j : ℝ)) := Finset.sum_le_sum hterm
    _ = (j : ℝ) * (2 : ℝ) ^ (ε * (j : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private def listHamming : List Bool → List Bool → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => (if a ≠ b then 1 else 0) + listHamming as bs

private def finSuccBoolEquiv (L : ℕ) : (Fin (L + 1) → Bool) ≃ Bool × (Fin L → Bool) where
  toFun w := (w 0, fun i => w i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv w := by funext i; refine Fin.cases (by simp) (fun j => by simp) i
  right_inv p := Prod.ext (by simp) (by funext i; simp)

private lemma sum_lawWordProb_eq_one {P : Fin 5 → Bool → ℝ}
    (hsum : ∀ ch, P ch false + P ch true = 1) :
    ∀ (L : ℕ) (ch : Fin 5), ∑ w : Fin L → Bool, lawWordProb P ch (wordOfFn w) = 1 := by
  intro L
  induction L with
  | zero =>
      intro ch
      have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext w; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact Fin.elim0 i
      rw [huniq, Finset.sum_singleton]; rfl
  | succ L ih =>
      intro ch
      rw [Fintype.sum_equiv (finSuccBoolEquiv L)
        (fun w => lawWordProb P ch (wordOfFn w))
        (fun p => P ch p.1 * lawWordProb P (stepChart ch p.1) (wordOfFn p.2))
        (fun w => by simp [finSuccBoolEquiv, wordOfFn, lawWordProb])]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [← Finset.mul_sum, ih]
      have := hsum ch
      linarith

private lemma sum_pairedMismatchMGF_eq (P : Fin 5 → Bool → ℝ) (w : ℝ) :
    ∀ (L : ℕ) (i j : Fin 5),
      ∑ u : Fin L → Bool, ∑ v : Fin L → Bool,
        lawWordProb P i (wordOfFn u) * lawWordProb P j (wordOfFn v) *
          w ^ listHamming (wordOfFn u) (wordOfFn v) =
        pairedMismatchMGF P w L i j := by
  intro L
  induction L with
  | zero =>
      intro i j
      simp [wordOfFn, lawWordProb, listHamming, pairedMismatchMGF]
  | succ L ih =>
      intro i j
      rw [Fintype.sum_equiv (finSuccBoolEquiv L)
        _ (fun p : Bool × (Fin L → Bool) =>
          ∑ v : Fin (L + 1) → Bool,
            P i p.1 * lawWordProb P (stepChart i p.1) (wordOfFn p.2) *
              lawWordProb P j (wordOfFn v) *
              w ^ listHamming (p.1 :: wordOfFn p.2) (wordOfFn v))
        (fun u => by simp [finSuccBoolEquiv, wordOfFn, lawWordProb])]
      have hinner : ∀ (a : Bool) (u' : Fin L → Bool),
          (∑ v : Fin (L + 1) → Bool,
            P i a * lawWordProb P (stepChart i a) (wordOfFn u') *
              lawWordProb P j (wordOfFn v) *
              w ^ listHamming (a :: wordOfFn u') (wordOfFn v)) =
          ∑ b : Bool, ∑ v' : Fin L → Bool,
            (if a ≠ b then w else 1) * P i a * P j b *
              (lawWordProb P (stepChart i a) (wordOfFn u') *
                lawWordProb P (stepChart j b) (wordOfFn v') *
                w ^ listHamming (wordOfFn u') (wordOfFn v')) := by
        intro a u'
        rw [Fintype.sum_equiv (finSuccBoolEquiv L) _
          (fun q : Bool × (Fin L → Bool) =>
            (if a ≠ q.1 then w else 1) * P i a * P j q.1 *
              (lawWordProb P (stepChart i a) (wordOfFn u') *
                lawWordProb P (stepChart j q.1) (wordOfFn q.2) *
                w ^ listHamming (wordOfFn u') (wordOfFn q.2)))
          (fun v => by
            have h1 : (finSuccBoolEquiv L v).1 = v 0 := rfl
            have h2 : (finSuccBoolEquiv L v).2 = fun i => v i.succ := rfl
            rw [h1, h2]
            simp only [wordOfFn, lawWordProb, listHamming]
            by_cases hne : a ≠ v 0
            · rw [ite_eq_left hne, ite_eq_left hne, pow_add, pow_one]; ring
            · simp only [hne, ↓reduceIte, zero_add]; ring)]
        rw [Fintype.sum_prod_type]
      rw [Fintype.sum_prod_type]
      simp_rw [hinner]
      rw [Fintype.sum_bool]
      simp only [Fintype.sum_bool, Finset.sum_add_distrib]
      have hfac : ∀ (a b : Bool),
          ∑ u' : Fin L → Bool, ∑ v' : Fin L → Bool,
            (if a ≠ b then w else 1) * P i a * P j b *
              (lawWordProb P (stepChart i a) (wordOfFn u') *
                lawWordProb P (stepChart j b) (wordOfFn v') *
                w ^ listHamming (wordOfFn u') (wordOfFn v')) =
          (if a ≠ b then w else 1) * P i a * P j b *
            pairedMismatchMGF P w L (stepChart i a) (stepChart j b) := by
        intro a b
        simp_rw [← Finset.mul_sum, ih]
      rw [hfac true true, hfac true false, hfac false true, hfac false false]
      rw [show pairedMismatchMGF P w (L + 1) i j =
          P i false * P j false * pairedMismatchMGF P w L (evenChart i) (evenChart j) +
          P i true * P j true * pairedMismatchMGF P w L (oddChart i) (oddChart j) +
          w * (P i false * P j true * pairedMismatchMGF P w L (evenChart i) (oddChart j) +
               P i true * P j false * pairedMismatchMGF P w L (oddChart i) (evenChart j)) from rfl]
      simp only [stepChart, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        Bool.true_eq_false, Bool.false_eq_true]
      ring

private lemma nat_sq_sum_le_card_mul_sum_sq {ι : Type*} (S : Finset ι) (c : ι → ℕ) :
    (∑ i ∈ S, c i) ^ 2 ≤ S.card * ∑ i ∈ S, c i ^ 2 := by
  have hnn : (0 : ℤ) ≤ ∑ i ∈ S, ∑ j ∈ S, ((c i : ℤ) - (c j : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (∑ i ∈ S, ∑ j ∈ S, ((c i : ℤ) - (c j : ℤ)) ^ 2) =
      2 * (S.card : ℤ) * (∑ i ∈ S, (c i : ℤ) ^ 2) - 2 * (∑ i ∈ S, (c i : ℤ)) ^ 2 := by
    have h1 : ∀ i ∈ S, ∑ j ∈ S, ((c i : ℤ) - (c j : ℤ)) ^ 2 =
        (S.card : ℤ) * (c i : ℤ) ^ 2 - 2 * (c i : ℤ) * (∑ j ∈ S, (c j : ℤ)) +
          ∑ j ∈ S, (c j : ℤ) ^ 2 := by
      intro i _
      calc ∑ j ∈ S, ((c i : ℤ) - (c j : ℤ)) ^ 2
          = ∑ j ∈ S, ((c i : ℤ) ^ 2 - 2 * (c i : ℤ) * (c j : ℤ) + (c j : ℤ) ^ 2) :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ = (∑ _j ∈ S, (c i : ℤ) ^ 2) - (∑ j ∈ S, 2 * (c i : ℤ) * (c j : ℤ)) +
            ∑ j ∈ S, (c j : ℤ) ^ 2 := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : (∑ i ∈ S, 2 * (c i : ℤ) * (∑ j ∈ S, (c j : ℤ))) = 2 * (∑ i ∈ S, (c i : ℤ)) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
    rw [hmid]; ring
  rw [hexp] at hnn
  exact_mod_cast (by linarith : (∑ i ∈ S, (c i : ℤ)) ^ 2 ≤ (S.card : ℤ) * (∑ i ∈ S, (c i : ℤ) ^ 2))

private lemma card_sq_le_card_mul_collisions {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (S : Finset β) (f : α → β) (hf : ∀ a ∈ A, f a ∈ S) :
    A.card ^ 2 ≤ S.card * ((A ×ˢ A).filter (fun p => f p.1 = f p.2)).card := by
  have hcol : ((A ×ˢ A).filter (fun p => f p.1 = f p.2)).card =
      ∑ y ∈ S, (A.filter (fun a => f a = y)).card ^ 2 := by
    have hpart : (A ×ˢ A).filter (fun p => f p.1 = f p.2) =
        S.biUnion (fun y => (A.filter (fun a => f a = y)) ×ˢ (A.filter (fun a => f a = y))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨ha, hb⟩, hfab⟩; exact ⟨f a, hf a ha, ⟨ha, rfl⟩, ⟨hb, hfab.symm⟩⟩
      · rintro ⟨y, _, ⟨ha, hfa⟩, ⟨hb, hfb⟩⟩; exact ⟨⟨ha, hb⟩, hfa.trans hfb.symm⟩
    rw [hpart, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun y _ => by rw [Finset.card_product, sq]
    · intro y₁ _ y₂ _ hne
      simp only [Function.onFun]; rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2; simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
      exact hne (h1.1.2.symm.trans h2.1.2)
  have hcard : A.card = ∑ y ∈ S, (A.filter (fun a => f a = y)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext a; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ha => ⟨f a, hf a ha, ha, rfl⟩, fun ⟨_, _, ha, _⟩ => ha⟩
    · intro y₁ _ y₂ _ hne
      simp only [Function.onFun]; rw [Finset.disjoint_left]
      intro a h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  rw [hcol, hcard]
  exact nat_sq_sum_le_card_mul_sum_sq S (fun y => (A.filter (fun a => f a = y)).card)

private lemma Tc_close_pair_intermediate_card_le {D : ℕ} (hD : D % 2 = 1)
    (B L m U yTarget : ℕ) :
    ((Finset.range (U + 1)).filter
      (fun y => (D * y + B) % 2 ^ (L + m) = yTarget % 2 ^ (L + m))).card ≤
      U / 2 ^ (L + m) + 1 := by
  set M := 2 ^ (L + m)
  set S := (Finset.range (U + 1)).filter (fun y => (D * y + B) % M = yTarget % M)
  have hcop : Nat.Coprime D M := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm]
    exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (fun h => by omega)
  have hsub : S.image (fun y => y / M) ⊆ Finset.range (U / M + 1) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨y, hy, rfl⟩
    rw [Finset.mem_range]
    have hyU : y ≤ U := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hyU)
  have hinj : Set.InjOn (fun y => y / M) (S : Set ℕ) := by
    intro y₁ hy₁ y₂ hy₂ hdiv
    dsimp only at hdiv
    have hm1 := (Finset.mem_filter.mp hy₁).2
    have hm2 := (Finset.mem_filter.mp hy₂).2
    have hmeq : D * y₁ + B ≡ D * y₂ + B [MOD M] := hm1.trans hm2.symm
    have hrem : y₁ % M = y₂ % M :=
      Nat.ModEq.cancel_left_of_coprime hcop.symm (Nat.ModEq.add_right_cancel' B hmeq)
    have h1 := Nat.div_add_mod y₁ M
    have h2 := Nat.div_add_mod y₂ M
    rw [hdiv, hrem] at h1; omega
  calc S.card = (S.image (fun y => y / M)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (U / M + 1)).card := Finset.card_le_card hsub
    _ = U / M + 1 := Finset.card_range _

/-- Generalized `T_c` carry step for arbitrary odd `c` (tracking `o = (c · E · D) mod 4` using
`c² ≡ 1 (mod 4)` so no divisibility `c ∣ E` is needed, covering `c ≡ 3 (mod 4)` such as `T_31`). -/
private lemma Tc_carry_step_general {c D M E x y x' y' A B a b : ℤ}
    (hc : c % 2 = 1) (hD : D % 2 = 1) (hM : M % 2 = 1) (hA : A % 2 = 1) (hB : B % 2 = 1)
    (hrel : D * y = M * x + E)
    (hx : 2 * x' = A * x + c * a) (hy : 2 * y' = B * y + c * b) :
    let D' : ℤ := D * A
    let M' : ℤ := M * B
    let num : ℤ := A * B * E + c * (D * A * b - M * B * a)
    let E' : ℤ := num / 2
    let s : ℤ := (M * D) % 4
    let o : ℤ := (c * E * D) % 4
    let s' : ℤ := (s * B * A) % 4
    b % 2 = (a + E) % 2 ∧
    D' % 2 = 1 ∧ M' % 2 = 1 ∧ num % 2 = 0 ∧
    D' * y' = M' * x' + E' ∧
    (M' * D') % 4 = s' ∧
    E' % 2 = ((B * o + b - s' * a) / 2) % 2 := by
  intro D' M' num E' s o s'
  have hb : b % 2 = (a + E) % 2 := by
    have hax : (A * x) % 2 = x % 2 := by rw [Int.mul_emod, hA, one_mul, Int.emod_emod]
    have hca : (c * a) % 2 = a % 2 := by rw [Int.mul_emod, hc, one_mul, Int.emod_emod]
    have hby : (B * y) % 2 = y % 2 := by rw [Int.mul_emod, hB, one_mul, Int.emod_emod]
    have hcb : (c * b) % 2 = b % 2 := by rw [Int.mul_emod, hc, one_mul, Int.emod_emod]
    have hdy : (D * y) % 2 = y % 2 := by rw [Int.mul_emod, hD, one_mul, Int.emod_emod]
    have hmx : (M * x) % 2 = x % 2 := by rw [Int.mul_emod, hM, one_mul, Int.emod_emod]
    have hx_m : (A * x + c * a) % 2 = 0 := by rw [← hx]; omega
    have hy_m : (B * y + c * b) % 2 = 0 := by rw [← hy]; omega
    have hrm : (D * y) % 2 = (M * x + E) % 2 := congrArg (· % 2) hrel
    rw [Int.add_emod, hax, hca] at hx_m
    rw [Int.add_emod, hby, hcb] at hy_m
    rw [hdy, Int.add_emod, hmx] at hrm
    omega
  have hD' : D' % 2 = 1 := by dsimp [D']; rw [Int.mul_emod, hD, hA]; norm_num
  have hM' : M' % 2 = 1 := by dsimp [M']; rw [Int.mul_emod, hM, hB]; norm_num
  have hnum_even : num % 2 = 0 := by
    have h1 : (A * B * E) % 2 = E % 2 := by rw [Int.mul_emod (A * B), Int.mul_emod A, hA, hB]; omega
    have h2 : (D * A * b) % 2 = b % 2 := by rw [Int.mul_emod (D * A), Int.mul_emod D, hD, hA]; omega
    have h3 : (M * B * a) % 2 = a % 2 := by rw [Int.mul_emod (M * B), Int.mul_emod M, hM, hB]; omega
    have h4 : (c * (D * A * b - M * B * a)) % 2 = (b - a) % 2 := by
      rw [Int.mul_emod, hc, one_mul, Int.emod_emod, Int.sub_emod, h2, h3, ← Int.sub_emod]
    dsimp [num]; rw [Int.add_emod, h1, h4]; omega
  have hrel' : D' * y' = M' * x' + E' := by
    have h2E' : 2 * E' = num := by dsimp [E']; omega
    have h2eq : 2 * (D' * y') = 2 * (M' * x' + E') := by
      calc 2 * (D' * y') = D * A * (2 * y') := by dsimp [D']; ring
        _ = D * A * (B * y + c * b) := by rw [hy]
        _ = A * B * (D * y) + c * D * A * b := by ring
        _ = A * B * (M * x + E) + c * D * A * b := by rw [hrel]
        _ = M * B * (A * x + c * a) + num := by dsimp [num]; ring
        _ = M * B * (2 * x') + 2 * E' := by rw [← hx, h2E']
        _ = 2 * (M' * x' + E') := by dsimp [M']; ring
    linarith
  have hs'_eq : (M' * D') % 4 = s' := by
    dsimp [M', D', s', s]
    rw [show M * B * (D * A) = (M * D) * B * A by ring]; simp [Int.mul_emod]
  have hshift_mod4 : (2 * (c * E' * D')) % 4 = (B * o + b - s' * a) % 4 := by
    have h2E' : 2 * E' = num := by dsimp [E']; omega
    have hprod : 2 * (c * E' * D') =
        (A * A) * B * (c * E * D) + (c * c) * (D' * D') * b - (c * c) * (M' * D') * a := by
      calc 2 * (c * E' * D') = c * (2 * E') * D' := by ring
        _ = c * num * (D * A) := by rw [h2E']
        _ = (A * A) * B * (c * E * D) + (c * c) * (D' * D') * b - (c * c) * (M' * D') * a := by
            dsimp [num, D', M']; ring
    rw [hprod]
    have hcc : (c * c) % 4 = 1 := odd_sq_mod_four hc
    have hAA : (A * A) % 4 = 1 := odd_sq_mod_four hA
    have hDD : (D' * D') % 4 = 1 := odd_sq_mod_four hD'
    have hterm1 : ((A * A) * B * (c * E * D)) % 4 = (B * o) % 4 := by
      dsimp [o]
      have h1 : ((A * A) * B) % 4 = B % 4 := by rw [Int.mul_emod, hAA, one_mul, Int.emod_emod]
      rw [Int.mul_emod ((A * A) * B), h1, Int.mul_emod B, Int.emod_emod]
    have hterm2 : ((c * c) * (D' * D') * b) % 4 = b % 4 := by
      have h1 : ((c * c) * (D' * D')) % 4 = 1 := by rw [Int.mul_emod, hcc, hDD]; decide
      rw [Int.mul_emod ((c * c) * (D' * D')), h1, one_mul, Int.emod_emod]
    have hterm3 : ((c * c) * (M' * D') * a) % 4 = (s' * a) % 4 := by
      have h1 : ((c * c) * (M' * D')) % 4 = s' % 4 := by
        rw [Int.mul_emod, hcc, one_mul, hs'_eq]
      rw [Int.mul_emod ((c * c) * (M' * D')), h1, Int.mul_emod s', Int.emod_emod]
    rw [Int.sub_emod, Int.add_emod, hterm1, hterm2, hterm3, ← Int.add_emod, ← Int.sub_emod]
  have hcE'D'_mod2 : (c * E' * D') % 2 = E' % 2 := by
    rw [Int.mul_emod (c * E'), hD', mul_one, Int.emod_emod, Int.mul_emod, hc, one_mul, Int.emod_emod]
  have : (2 * (c * E' * D')) % 4 = 0 ∨ (2 * (c * E' * D')) % 4 = 2 := by omega
  have hnext_f : E' % 2 = ((B * o + b - s' * a) / 2) % 2 := by omega
  exact ⟨hb, hD', hM', hnum_even, hrel', hs'_eq, hnext_f⟩

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ u ∈ Finset.range (2 * N), f u =
      (∑ v ∈ Finset.range N, f (2 * v)) + ∑ v ∈ Finset.range N, f (2 * v + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ, Finset.sum_range_succ]
      abel

/-- **Exact 60-State Carry-Tree Pairing for `Tc c` (positive integer `c ≡ 1 (mod 10)`):**
For any depth `L`, odd `D, M`, and starting pair `(x₀, y₀)` satisfying `D · y₀ = M · x₀ + E`,
the mismatch-weighted geometric-mean sum over all `2^L` shifted suffix lifts
`(x₀ + 5 D u, y₀ + 5 M u)` equals `carryTreeSum` for an explicit `CarryTree L`. -/
private lemma Tc_carry_tree_pairing {c : ℕ} (hc : c % 10 = 1) :
    ∀ (L : ℕ) (D M x₀ y₀ : ℕ) (E : ℤ),
      D % 2 = 1 → M % 2 = 1 → (D : ℤ) * (y₀ : ℤ) = (M : ℤ) * (x₀ : ℤ) + E →
      ∃ tree : CarryTree L,
        ∑ u ∈ Finset.range (2 ^ L),
          (1002064 / 10 ^ 6 : ℝ) ^ listHamming (orbitWordC c L (x₀ + 5 * D * u))
            (orbitWordC c L (y₀ + 5 * M * u)) *
          Real.sqrt (lawWordProb suffixProb (chartOf x₀) (orbitWordC c L (x₀ + 5 * D * u)) *
                     lawWordProb suffixProb (chartOf y₀) (orbitWordC c L (y₀ + 5 * M * u))) =
        carryTreeSum (chartOf x₀) (chartOf y₀) (((M : ℤ) * (D : ℤ)) % 4 == 3)
          (E % 2 == 1) tree := by
  have hc2 : (c : ℤ) % 2 = 1 := by omega
  intro L
  induction L with
  | zero =>
      intro D M x₀ y₀ E _ _ _
      refine ⟨CarryTree.leaf, ?_⟩
      simp [orbitWordC, listHamming, lawWordProb, carryTreeSum]
  | succ L ih =>
      intro D M x₀ y₀ E hD hM hrel
      set i : Fin 5 := chartOf x₀
      set j : Fin 5 := chartOf y₀
      set sIsThree : Bool := (((M : ℤ) * (D : ℤ)) % 4 == 3)
      set flip : Bool := (E % 2 == 1)
      set oVal : ℤ := ((c : ℤ) * E * (D : ℤ)) % 4
      set oHigh : Bool := decide (2 ≤ oVal)
      have hs_eq : (if sIsThree then (3 : ℤ) else 1) = ((M : ℤ) * (D : ℤ)) % 4 := by
        have hMD_odd : ((M : ℤ) * (D : ℤ)) % 2 = 1 := by
          rw [Int.mul_emod, show (M : ℤ) % 2 = 1 by omega, show (D : ℤ) % 2 = 1 by omega]; decide
        dsimp [sIsThree]
        by_cases h3 : ((M : ℤ) * (D : ℤ)) % 4 = 3
        · simp [h3]
        · have h1 : ((M : ℤ) * (D : ℤ)) % 4 = 1 := by omega
          simp [h1]
      have ho_eq : (if flip then (1 : ℤ) else 0) + (if oHigh then 2 else 0) = oVal := by
        have ho_bounds : 0 ≤ oVal ∧ oVal < 4 :=
          ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
        have ho_mod2 : oVal % 2 = E % 2 := by
          dsimp [oVal]
          have hmod : (((c : ℤ) * E * (D : ℤ)) % 4) % 2 = ((c : ℤ) * E * (D : ℤ)) % 2 := by omega
          rw [hmod, Int.mul_emod ((c : ℤ) * E), show (D : ℤ) % 2 = 1 by omega, mul_one,
            Int.emod_emod, Int.mul_emod, hc2, one_mul, Int.emod_emod]
        dsimp [flip, oHigh]
        by_cases hf : E % 2 = 1 <;> by_cases ho : 2 ≤ oVal <;> simp [hf, ho] <;> omega
      -- Helper processing one parity branch (a : Bool) from a representative (xa, ya) with
      -- decStepParity xa = a, chartOf xa = i, chartOf ya = j, D * ya = M * xa + E:
      have hbranch : ∀ (a : Bool) (xa ya : ℕ),
          chartOf xa = i → chartOf ya = j → decStepParity xa = a →
          (D : ℤ) * (ya : ℤ) = (M : ℤ) * (xa : ℤ) + E →
          ∃ tSub : CarryTree L,
            ∑ v ∈ Finset.range (2 ^ L),
              (1002064 / 10 ^ 6 : ℝ) ^ listHamming
                (orbitWordC c (L + 1) (xa + 5 * D * (2 * v)))
                (orbitWordC c (L + 1) (ya + 5 * M * (2 * v))) *
              Real.sqrt (lawWordProb suffixProb i (orbitWordC c (L + 1) (xa + 5 * D * (2 * v))) *
                         lawWordProb suffixProb j (orbitWordC c (L + 1) (ya + 5 * M * (2 * v)))) =
            (if flip then (1002064 / 10 ^ 6 : ℝ) else 1) *
              (Real.sqrt (suffixProb i a * suffixProb j (xor a flip)) *
                carryTreeSum (stepChart i a) (stepChart j (xor a flip))
                  (carryNextS i j sIsThree flip a) (carryNextF i j sIsThree flip oHigh a) tSub) := by
        intro a xa ya hxa_ch hya_ch hxa_par hrel_a
        set b : Bool := xor a flip
        have hya_par : decStepParity ya = b := by
          have hrel_m : ((D : ℤ) * (ya : ℤ)) % 2 = ((M : ℤ) * (xa : ℤ) + E) % 2 :=
            congrArg (· % 2) hrel_a
          have h1 : ((D : ℤ) * (ya : ℤ)) % 2 = (ya : ℤ) % 2 := by
            rw [Int.mul_emod, show (D : ℤ) % 2 = 1 by omega, one_mul, Int.emod_emod]
          have h2 : ((M : ℤ) * (xa : ℤ)) % 2 = (xa : ℤ) % 2 := by
            rw [Int.mul_emod, show (M : ℤ) % 2 = 1 by omega, one_mul, Int.emod_emod]
          rw [h1, Int.add_emod, h2] at hrel_m
          have hya_m : ya % 2 = (xa % 2 + (if flip then 1 else 0)) % 2 := by
            dsimp [flip]; by_cases hf : E % 2 = 1 <;> simp [hf] <;> omega
          have hxa_m : xa % 2 = if a then 1 else 0 := by
            unfold decStepParity at hxa_par
            cases a <;>
              simp only [beq_eq_false_iff_ne, beq_iff_eq, Bool.false_eq_true, ↓reduceIte] at hxa_par ⊢ <;>
              omega
          unfold decStepParity; dsimp [b]
          rw [hya_m, hxa_m]
          cases a <;> cases flip <;> rfl
        set A : ℕ := branchMult i a
        set B : ℕ := branchMult j b
        have hA_odd : A % 2 = 1 := branchMult_odd i a
        have hB_odd : B % 2 = 1 := branchMult_odd j b
        have hx1 : 2 * (Tc c xa : ℤ) = (A : ℤ) * (xa : ℤ) + (c : ℤ) * (if a then 1 else 0) := by
          have h := two_mul_Tc_eq hc xa
          rw [hxa_ch, hxa_par] at h
          cases a <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one] at h ⊢ <;>
            exact_mod_cast h
        have hy1 : 2 * (Tc c ya : ℤ) = (B : ℤ) * (ya : ℤ) + (c : ℤ) * (if b then 1 else 0) := by
          have h := two_mul_Tc_eq hc ya
          rw [hya_ch, hya_par] at h
          dsimp only [B]
          cases hb : b <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one] at h ⊢ <;>
            exact_mod_cast h
        have hstep := Tc_carry_step_general hc2 (by omega : (D : ℤ) % 2 = 1)
          (by omega : (M : ℤ) % 2 = 1) (by omega : (A : ℤ) % 2 = 1)
          (by omega : (B : ℤ) % 2 = 1) hrel_a hx1 hy1
        set E' : ℤ := ((A : ℤ) * (B : ℤ) * E + (c : ℤ) * ((D : ℤ) * (A : ℤ) * (if b then 1 else 0) -
          (M : ℤ) * (B : ℤ) * (if a then 1 else 0))) / 2
        have hD'_odd : (D * A) % 2 = 1 := by rw [Nat.mul_mod, hD, hA_odd]
        have hM'_odd : (M * B) % 2 = 1 := by rw [Nat.mul_mod, hM, hB_odd]
        have hrel' : ((D * A : ℕ) : ℤ) * (Tc c ya : ℤ) = ((M * B : ℕ) : ℤ) * (Tc c xa : ℤ) + E' := by
          push_cast; exact hstep.2.2.2.2.1
        obtain ⟨tSub, htSub⟩ := ih (D * A) (M * B) (Tc c xa) (Tc c ya) E' hD'_odd hM'_odd hrel'
        -- Match next charts, next s, next f with carryNextS and carryNextF:
        have hch_x' : chartOf (Tc c xa) = stepChart i a := by rw [chartOf_Tc hc, hxa_ch, hxa_par]
        have hch_y' : chartOf (Tc c ya) = stepChart j b := by rw [chartOf_Tc hc, hya_ch, hya_par]
        have hs'_match : ((((M * B : ℕ) : ℤ) * ((D * A : ℕ) : ℤ)) % 4 == 3) =
            carryNextS i j sIsThree flip a := by
          have hs' := hstep.2.2.2.2.2.1
          push_cast
          rw [hs', ← hs_eq]
          unfold carryNextS
          change (((if sIsThree then (3 : ℤ) else 1) * (B : ℤ) * (A : ℤ)) % 4 == 3) =
            (((if sIsThree then (3 : ℕ) else 1) * B * A) % 4 == 3)
          have h4_eq : ∀ n : ℕ, (((n : ℤ) % 4) == 3) = ((n % 4) == 3) := by
            intro n
            have hcast : ((n % 4 : ℕ) : ℤ) = (n : ℤ) % 4 := by push_cast; rfl
            rw [← hcast]
            by_cases h3 : n % 4 = 3
            · simp [h3]
            · have hne : ((n % 4 : ℕ) : ℤ) ≠ 3 := by exact_mod_cast h3
              simp only [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h3]
          cases sIsThree <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · simpa [Nat.cast_mul] using h4_eq (1 * B * A)
          · simpa [Nat.cast_mul] using h4_eq (3 * B * A)
        have hf'_match : (E' % 2 == 1) = carryNextF i j sIsThree flip oHigh a := by
          have hf' := hstep.2.2.2.2.2.2
          rw [hf']
          unfold carryNextF
          dsimp only
          rw [hs_eq, ho_eq]
        -- Show one step of Tc on xa + 5*D*(2*v) and ya + 5*M*(2*v):
        have hstep_v : ∀ v : ℕ,
            decStepParity (xa + 5 * D * (2 * v)) = a ∧
            decStepParity (ya + 5 * M * (2 * v)) = b ∧
            Tc c (xa + 5 * D * (2 * v)) = Tc c xa + 5 * (D * A) * v ∧
            Tc c (ya + 5 * M * (2 * v)) = Tc c ya + 5 * (M * B) * v := by
          intro v
          have hpx : decStepParity (xa + 5 * D * (2 * v)) = a := by
            rw [← hxa_par]; unfold decStepParity
            have : (xa + 5 * D * (2 * v)) % 2 = xa % 2 := by
              rw [show xa + 5 * D * (2 * v) = xa + 2 * (5 * D * v) by ring]; omega
            rw [this]
          have hpy : decStepParity (ya + 5 * M * (2 * v)) = b := by
            rw [← hya_par]; unfold decStepParity
            have : (ya + 5 * M * (2 * v)) % 2 = ya % 2 := by
              rw [show ya + 5 * M * (2 * v) = ya + 2 * (5 * M * v) by ring]; omega
            rw [this]
          have hchx : chartOf (xa + 5 * D * (2 * v)) = i := by
            rw [show xa + 5 * D * (2 * v) = xa + 5 * (D * (2 * v)) by ring, chartOf_add_five_mul, hxa_ch]
          have hchy : chartOf (ya + 5 * M * (2 * v)) = j := by
            rw [show ya + 5 * M * (2 * v) = ya + 5 * (M * (2 * v)) by ring, chartOf_add_five_mul, hya_ch]
          have hTx : Tc c (xa + 5 * D * (2 * v)) = Tc c xa + 5 * (D * A) * v := by
            have h2a := two_mul_Tc_eq hc (xa + 5 * D * (2 * v))
            have h2b := two_mul_Tc_eq hc xa
            rw [hchx, hpx] at h2a
            rw [hxa_ch, hxa_par] at h2b
            have : A * (xa + 5 * D * (2 * v)) = A * xa + 2 * (5 * (D * A) * v) := by ring
            dsimp only [A] at this ⊢
            rw [this] at h2a
            omega
          have hTy : Tc c (ya + 5 * M * (2 * v)) = Tc c ya + 5 * (M * B) * v := by
            have h2a := two_mul_Tc_eq hc (ya + 5 * M * (2 * v))
            have h2b := two_mul_Tc_eq hc ya
            rw [hchy, hpy] at h2a
            rw [hya_ch, hya_par] at h2b
            have : B * (ya + 5 * M * (2 * v)) = B * ya + 2 * (5 * (M * B) * v) := by ring
            dsimp only [B] at this ⊢
            rw [this] at h2a
            omega
          exact ⟨hpx, hpy, hTx, hTy⟩
        refine ⟨tSub, ?_⟩
        rw [hch_x', hch_y', hs'_match, hf'_match] at htSub
        rw [← htSub, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        obtain ⟨hpx, hpy, hTx, hTy⟩ := hstep_v v
        simp only [orbitWordC, hpx, hpy, hTx, hTy, listHamming, lawWordProb]
        have hprob_nn : 0 ≤ suffixProb i a * suffixProb j b :=
          mul_nonneg (perron_prob_pos suffixVec_pos _ i a).le (perron_prob_pos suffixVec_pos _ j b).le
        have hsqrt_mul :
            Real.sqrt (suffixProb i a * lawWordProb suffixProb (stepChart i a)
                (orbitWordC c L (Tc c xa + 5 * (D * A) * v)) *
              (suffixProb j b * lawWordProb suffixProb (stepChart j b)
                (orbitWordC c L (Tc c ya + 5 * (M * B) * v)))) =
            Real.sqrt (suffixProb i a * suffixProb j b) *
              Real.sqrt (lawWordProb suffixProb (stepChart i a)
                  (orbitWordC c L (Tc c xa + 5 * (D * A) * v)) *
                lawWordProb suffixProb (stepChart j b)
                  (orbitWordC c L (Tc c ya + 5 * (M * B) * v))) := by
          rw [← Real.sqrt_mul hprob_nn]; congr 1; ring
        dsimp only [b] at hsqrt_mul ⊢
        rw [hsqrt_mul]
        rcases (show flip = false ∨ flip = true from
            (fun x : Bool => by cases x <;> simp) flip) with hff | hft
        · have hnot : ¬ (a ≠ xor a flip) := by rw [hff]; cases a <;> decide
          have hnf : ¬ (flip = true) := by rw [hff]; decide
          rw [if_neg hnot, if_neg hnf, zero_add, one_mul]; ring
        · have hne : a ≠ xor a flip := by rw [hft]; cases a <;> decide
          rw [ite_eq_left hne, ite_eq_left hft, pow_add, pow_one]; ring
      -- Split Finset.range (2^(L+1)) into even 2*v and odd 2*v+1 and route each to hbranch:
      have hch_x1 : chartOf (x₀ + 5 * D) = i := chartOf_add_five_mul x₀ D
      have hch_y1 : chartOf (y₀ + 5 * M) = j := chartOf_add_five_mul y₀ M
      have hrel1 : (D : ℤ) * ((y₀ + 5 * M : ℕ) : ℤ) = (M : ℤ) * ((x₀ + 5 * D : ℕ) : ℤ) + E := by
        push_cast; rw [mul_add, mul_add, hrel]; ring
      have hpar1 : decStepParity (x₀ + 5 * D) = !(decStepParity x₀) := by
        unfold decStepParity
        have h5D : (5 * D) % 2 = 1 := by rw [Nat.mul_mod, hD]
        by_cases h0 : x₀ % 2 = 0
        · have h1 : (x₀ + 5 * D) % 2 = 1 := by rw [Nat.add_mod, h0, h5D]
          simp [h0, h1]
        · have h0' : x₀ % 2 = 1 := by omega
          have h1 : (x₀ + 5 * D) % 2 = 0 := by rw [Nat.add_mod, h0', h5D]
          simp [h0', h1]
      have hsplit_sum :
          ∑ u ∈ Finset.range (2 ^ (L + 1)),
            (1002064 / 10 ^ 6 : ℝ) ^ listHamming (orbitWordC c (L + 1) (x₀ + 5 * D * u))
              (orbitWordC c (L + 1) (y₀ + 5 * M * u)) *
            Real.sqrt (lawWordProb suffixProb i (orbitWordC c (L + 1) (x₀ + 5 * D * u)) *
                       lawWordProb suffixProb j (orbitWordC c (L + 1) (y₀ + 5 * M * u))) =
          (∑ v ∈ Finset.range (2 ^ L),
            (1002064 / 10 ^ 6 : ℝ) ^ listHamming (orbitWordC c (L + 1) (x₀ + 5 * D * (2 * v)))
              (orbitWordC c (L + 1) (y₀ + 5 * M * (2 * v))) *
            Real.sqrt (lawWordProb suffixProb i (orbitWordC c (L + 1) (x₀ + 5 * D * (2 * v))) *
                       lawWordProb suffixProb j (orbitWordC c (L + 1) (y₀ + 5 * M * (2 * v))))) +
          (∑ v ∈ Finset.range (2 ^ L),
            (1002064 / 10 ^ 6 : ℝ) ^ listHamming (orbitWordC c (L + 1) ((x₀ + 5 * D) + 5 * D * (2 * v)))
              (orbitWordC c (L + 1) ((y₀ + 5 * M) + 5 * M * (2 * v))) *
            Real.sqrt (lawWordProb suffixProb i (orbitWordC c (L + 1) ((x₀ + 5 * D) + 5 * D * (2 * v))) *
                       lawWordProb suffixProb j (orbitWordC c (L + 1) ((y₀ + 5 * M) + 5 * M * (2 * v))))) := by
        rw [pow_succ', sum_range_two_mul]
        congr 1
        apply Finset.sum_congr rfl; intro v _
        have hx' : x₀ + 5 * D * (2 * v + 1) = (x₀ + 5 * D) + 5 * D * (2 * v) := by ring
        have hy' : y₀ + 5 * M * (2 * v + 1) = (y₀ + 5 * M) + 5 * M * (2 * v) := by ring
        rw [hx', hy']
      cases hp0 : decStepParity x₀
      · rw [hp0] at hpar1
        obtain ⟨tL, htL⟩ := hbranch false x₀ y₀ rfl rfl hp0 hrel
        obtain ⟨tR, htR⟩ := hbranch true (x₀ + 5 * D) (y₀ + 5 * M) hch_x1 hch_y1 hpar1 hrel1
        refine ⟨CarryTree.node oHigh tL tR, ?_⟩
        change ∑ u ∈ Finset.range (2 ^ (L + 1)), _ = _
        rw [hsplit_sum, htL, htR]
        rw [show carryTreeSum i j sIsThree flip (CarryTree.node oHigh tL tR) =
            (if flip then (1002064 / 10 ^ 6 : ℝ) else 1) *
              (Real.sqrt (suffixProb i false * suffixProb j (xor false flip)) *
                carryTreeSum (stepChart i false) (stepChart j (xor false flip))
                  (carryNextS i j sIsThree flip false) (carryNextF i j sIsThree flip oHigh false) tL +
               Real.sqrt (suffixProb i true * suffixProb j (xor true flip)) *
                carryTreeSum (stepChart i true) (stepChart j (xor true flip))
                  (carryNextS i j sIsThree flip true) (carryNextF i j sIsThree flip oHigh true) tR) from rfl]
        ring
      · rw [hp0] at hpar1
        obtain ⟨tR, htR⟩ := hbranch true x₀ y₀ rfl rfl hp0 hrel
        obtain ⟨tL, htL⟩ := hbranch false (x₀ + 5 * D) (y₀ + 5 * M) hch_x1 hch_y1 hpar1 hrel1
        refine ⟨CarryTree.node oHigh tL tR, ?_⟩
        change ∑ u ∈ Finset.range (2 ^ (L + 1)), _ = _
        rw [hsplit_sum, htR, htL]
        rw [show carryTreeSum i j sIsThree flip (CarryTree.node oHigh tL tR) =
            (if flip then (1002064 / 10 ^ 6 : ℝ) else 1) *
              (Real.sqrt (suffixProb i false * suffixProb j (xor false flip)) *
                carryTreeSum (stepChart i false) (stepChart j (xor false flip))
                  (carryNextS i j sIsThree flip false) (carryNextF i j sIsThree flip oHigh false) tL +
               Real.sqrt (suffixProb i true * suffixProb j (xor true flip)) *
                carryTreeSum (stepChart i true) (stepChart j (xor true flip))
                  (carryNextS i j sIsThree flip true) (carryNextF i j sIsThree flip oHigh true) tR) from rfl]
        ring

/-! ## 5. Slice Bounds & Master Assembly (`Theorem 1` & `Proposition 12`) -/

private lemma baseVec_bounds (ch : Fin 5) :
    (840367291052076529 : ℝ) ≤ baseVecR ch ∧ baseVecR ch ≤ (1000000000000000000 : ℝ) := by
  unfold baseVecR baseVec; fin_cases ch <;> constructor <;> norm_num

private lemma suffixVec_bounds (ch : Fin 5) :
    (82437269671469 : ℝ) ≤ suffixVecR ch ∧ suffixVecR ch ≤ (100000000000000 : ℝ) := by
  unfold suffixVecR suffixVec; fin_cases ch <;> constructor <;> norm_num

private lemma base_row_le_two_rpow_H (ch : Fin 5) :
    (2 : ℝ) ^ (-(122 / 1129 : ℝ)) * perronRowSum baseVecR (122 / 1129 : ℝ) ch / baseVecR ch ≤
      (2 : ℝ) ^ (1 - (517263295017 : ℝ) / 10 ^ 14) := by
  have h1 := one_window_pressure_00517263295017.1 ch
  have h2 := one_window_pressure_00517263295017.2.1
  have hR_pos : (0 : ℝ) < (refinedRowRatioNum : ℝ) / (refinedRowRatioDen : ℝ) := by
    unfold refinedRowRatioNum refinedRowRatioDen; norm_num
  have hR_le : (refinedRowRatioNum : ℝ) / (refinedRowRatioDen : ℝ) ≤
      (2 : ℝ) ^ (-(517263295017 : ℝ) / 10 ^ 14) := by
    have hlog : Real.logb 2 ((refinedRowRatioNum : ℝ) / (refinedRowRatioDen : ℝ)) <
        -(517263295017 : ℝ) / 10 ^ 14 := by
      rw [neg_div]; exact lt_neg.mp h2
    have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlog
    rw [Real.rpow_logb (by norm_num) (by norm_num) hR_pos] at hpow
    exact hpow.le
  have h2R : (2 : ℝ) * ((refinedRowRatioNum : ℝ) / (refinedRowRatioDen : ℝ)) ≤
      (2 : ℝ) ^ (1 - (517263295017 : ℝ) / 10 ^ 14) := by
    have hpow : (2 : ℝ) ^ (1 - (517263295017 : ℝ) / 10 ^ 14) =
        2 * (2 : ℝ) ^ (-(517263295017 : ℝ) / 10 ^ 14) := by
      rw [sub_eq_add_neg, ← neg_div, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [hpow]
    exact mul_le_mul_of_nonneg_left hR_le (by norm_num)
  have heq : (2 : ℝ) ^ (-(122 / 1129 : ℝ)) * perronRowSum baseVecR (122 / 1129 : ℝ) ch / baseVecR ch =
      2 * ((2 : ℝ) ^ (-(122 / 1129 : ℝ)) * perronRowSum baseVecR (122 / 1129 : ℝ) ch / (2 * baseVecR ch)) := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [heq]
  exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans h2R

/-- Counting words of length `j` from chart `ch` with `wordMult ≥ D_min` under `baseProb`. -/
private lemma card_base_words_ge_le {j : ℕ} {D_min : ℝ} (hD : 0 < D_min) (ch : Fin 5) :
    ((Finset.univ.filter (fun w : Fin j → Bool => D_min ≤ (wordMult ch (wordOfFn w) : ℝ))).card : ℝ) ≤
      2 * (2 : ℝ) ^ ((1 - (517263295017 : ℝ) / 10 ^ 14) * (j : ℝ)) *
        ((2 : ℝ) ^ j / D_min) ^ (122 / 1129 : ℝ) := by
  set θ : ℝ := 517263295017 / 10 ^ 14
  set H : ℝ := 1 - θ
  set t : ℝ := 122 / 1129
  set W := Finset.univ.filter (fun w : Fin j → Bool => D_min ≤ (wordMult ch (wordOfFn w) : ℝ))
  set M : ℝ := (1 / 2 : ℝ) * (2 : ℝ) ^ (-H * (j : ℝ)) * (D_min / (2 : ℝ) ^ j) ^ t
  have hM_pos : 0 < M := by positivity
  have hw_lb : ∀ w ∈ W, M ≤ lawWordProb baseProb ch (wordOfFn w) := by
    intro w hw
    have hDle : D_min ≤ (wordMult ch (wordOfFn w) : ℝ) := (Finset.mem_filter.mp hw).2
    have hpw := perron_word_weight_lower (v := baseVecR) (t := t) (H := H)
      (vmin := 840367291052076529) (vmax := 1000000000000000000)
      baseVec_pos (by norm_num) baseVec_bounds base_row_le_two_rpow_H ch (wordOfFn w)
    rw [wordOfFn_length] at hpw
    have hrat : (1 / 2 : ℝ) ≤ 840367291052076529 / 1000000000000000000 := by norm_num
    have hpow_mono : (D_min / (2 : ℝ) ^ j) ^ t ≤ ((wordMult ch (wordOfFn w) : ℝ) / (2 : ℝ) ^ j) ^ t :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hDle (by positivity))
        (by dsimp [t]; norm_num)
    have hstep1 : M ≤ (840367291052076529 / 1000000000000000000 : ℝ) *
        (2 : ℝ) ^ (-H * (j : ℝ)) * ((wordMult ch (wordOfFn w) : ℝ) / (2 : ℝ) ^ j) ^ t := by
      dsimp [M]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hrat (by positivity)) hpow_mono
        (by positivity) (by positivity)
    exact hstep1.trans hpw
  have hsum1 : (W.card : ℝ) * M ≤ 1 := by
    calc (W.card : ℝ) * M = ∑ _w ∈ W, M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ W, lawWordProb baseProb ch (wordOfFn w) := Finset.sum_le_sum hw_lb
      _ ≤ ∑ w : Fin j → Bool, lawWordProb baseProb ch (wordOfFn w) := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro w
          have hl : ∀ (ch' : Fin 5) (l : List Bool), 0 ≤ lawWordProb baseProb ch' l := by
            intro ch' l; induction l generalizing ch' with
            | nil => simp [lawWordProb]
            | cons b bs ihl =>
                dsimp only [lawWordProb]
                exact mul_nonneg (perron_prob_pos baseVec_pos _ _ _).le (ihl _)
          exact hl ch (wordOfFn w)
      _ = 1 := sum_lawWordProb_eq_one (fun ch' => perron_prob_sum_one baseVec_pos _ ch') j ch
  have hMinv : M⁻¹ = 2 * (2 : ℝ) ^ (H * (j : ℝ)) * ((2 : ℝ) ^ j / D_min) ^ t := by
    dsimp [M]
    rw [mul_inv, mul_inv, neg_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv,
      show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num,
      ← Real.inv_rpow (by positivity : (0 : ℝ) ≤ D_min / (2 : ℝ) ^ j), inv_div]
  have hle : (W.card : ℝ) ≤ M⁻¹ := by
    have := mul_le_mul_of_nonneg_right hsum1 (inv_nonneg.mpr hM_pos.le)
    rw [mul_assoc, mul_inv_cancel₀ hM_pos.ne', mul_one, one_mul] at this
    exact this
  rwa [hMinv] at hle

/-- Geometric series upper bound: `∑ k ∈ range (M + 1), 2^(c * k) ≤ 2^(c * M) / (1 - 2^(-c))`. -/
private lemma sum_two_rpow_le {c : ℝ} (hc : 0 < c) (M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), (2 : ℝ) ^ (c * (k : ℝ)) ≤
      (2 : ℝ) ^ (c * (M : ℝ)) / (1 - (2 : ℝ) ^ (-c)) := by
  have hr_lt : (2 : ℝ) ^ (-c) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hc)
  have hr_pos : 0 < (2 : ℝ) ^ (-c) := Real.rpow_pos_of_pos (by norm_num) (-c)
  have hden : 0 < 1 - (2 : ℝ) ^ (-c) := sub_pos.mpr hr_lt
  have hrew : ∑ k ∈ Finset.range (M + 1), (2 : ℝ) ^ (c * (k : ℝ)) =
      (2 : ℝ) ^ (c * (M : ℝ)) * ∑ j ∈ Finset.range (M + 1), ((2 : ℝ) ^ (-c)) ^ j := by
    rw [Finset.mul_sum,
      ← Finset.sum_range_reflect (fun j => (2 : ℝ) ^ (c * (M : ℝ)) * ((2 : ℝ) ^ (-c)) ^ j) (M + 1)]
    apply Finset.sum_congr rfl
    intro k hk
    have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show M + 1 - 1 - k = M - k by omega, ← Real.rpow_natCast ((2 : ℝ) ^ (-c)) (M - k),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; rw [Nat.cast_sub hkM]; ring
  rw [hrew, geom_sum_eq hr_lt.ne]
  have hneg : (((2 : ℝ) ^ (-c)) ^ (M + 1) - 1) / ((2 : ℝ) ^ (-c) - 1) =
      (1 - ((2 : ℝ) ^ (-c)) ^ (M + 1)) / (1 - (2 : ℝ) ^ (-c)) := by
    field_simp [hden.ne', sub_ne_zero.mpr hr_lt.ne]; all_goals ring
  rw [hneg]
  have hgeom : (1 - ((2 : ℝ) ^ (-c)) ^ (M + 1)) / (1 - (2 : ℝ) ^ (-c)) ≤ 1 / (1 - (2 : ℝ) ^ (-c)) :=
    div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le (M + 1)]) hden.le
  calc (2 : ℝ) ^ (c * (M : ℝ)) * ((1 - ((2 : ℝ) ^ (-c)) ^ (M + 1)) / (1 - (2 : ℝ) ^ (-c)))
      ≤ (2 : ℝ) ^ (c * (M : ℝ)) * (1 / (1 - (2 : ℝ) ^ (-c))) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (2 : ℝ) ^ (c * (M : ℝ)) / (1 - (2 : ℝ) ^ (-c)) := by ring

private lemma mem_shellSurvivorsC {c k n : ℕ} (hn : n ∈ shellSurvivorsC c k) :
    2 ^ k ≤ n ∧ n < 2 ^ (k + 1) ∧
    ∀ j ≤ k + k / 2, (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 9) * (j : ℝ)) ≤ (decMultC c j n : ℝ) := by
  dsimp only [shellSurvivorsC] at hn
  have hf := (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hn
  have hi := Finset.mem_Ico.mp hf.1
  exact ⟨hi.1, hi.2, hf.2⟩

private lemma decMultC_mod_five_mul_two_pow {c : ℕ} (hc : c % 10 = 1) (r x : ℕ) :
    decMultC c r (x % (5 * 2 ^ r)) = decMultC c r x := by
  have h := decMultC_add_five_mul_two_pow hc r (x % (5 * 2 ^ r)) (x / (5 * 2 ^ r))
  rw [Nat.mod_add_div] at h
  exact h.symm

private lemma mod_two_pow_eq_of_mod_five_mul {m a b : ℕ}
    (h : a % (5 * 2 ^ m) = b % (5 * 2 ^ m)) : a % 2 ^ m = b % 2 ^ m := by
  have hdvd : 2 ^ m ∣ 5 * 2 ^ m := ⟨5, by ring⟩
  rw [← Nat.mod_mod_of_dvd a hdvd, ← Nat.mod_mod_of_dvd b hdvd, h]

/-- Case 1 (high total product `δ ≥ η`) slice bound. -/
private lemma shell_slice_high_delta_bound {c k Dk : ℕ} {i₀ : Fin 5} {C_sl : ℝ} {Sl : Finset ℕ}
    (hc : c % 10 = 1) (hk_100 : 100 ≤ k) (hDk_pos : (0 : ℝ) < (Dk : ℝ))
    (hCsl_ge2 : (2 : ℝ) ≤ C_sl)
    (hhigh : (5627 / 10 ^ 7 : ℝ) ≤ Real.logb 2 (Dk : ℝ) / (k : ℝ) - 1)
    (hSl : ∀ n ∈ Sl, n < 2 ^ (k + 1) ∧ chartOf n = i₀ ∧ decMultC c k n = Dk) :
    (Sl.card : ℝ) ≤
      ((2 * k + 1) * (k + 1) * (k + 1) : ℕ) *
        (C_sl * (k : ℝ) * (2 : ℝ) ^ (((1 - (517263295017 : ℝ) / 10 ^ 14) - 608 / 10 ^ 7) * (k : ℝ))) := by
  set H : ℝ := 1 - (517263295017 : ℝ) / 10 ^ 14
  set t : ℝ := 122 / 1129
  set η : ℝ := 5627 / 10 ^ 7
  set g : ℝ := 608 / 10 ^ 7
  set δ : ℝ := Real.logb 2 (Dk : ℝ) / (k : ℝ) - 1
  change η ≤ δ at hhigh
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have ht_pos : 0 < t := by dsimp [t]; norm_num
  have hDk_rpow : (Dk : ℝ) = (2 : ℝ) ^ ((1 + δ) * (k : ℝ)) := by
    dsimp [δ]
    rw [show (1 + (Real.logb 2 (Dk : ℝ) / (k : ℝ) - 1)) * (k : ℝ) = Real.logb 2 (Dk : ℝ) by
      field_simp [hk_pos.ne']; all_goals ring, Real.rpow_logb (by norm_num) (by norm_num) hDk_pos]
  have hgt : g < t * δ := by
    have hmul := mul_le_mul_of_nonneg_left hhigh ht_pos.le
    have hnum : g < t * η := by dsimp [g, t, η]; norm_num
    linarith only [hmul, hnum]
  have hinj : Set.InjOn (decParityWordC c k) (Sl : Set ℕ) := by
    intro n₁ h1 n₂ h2 hw
    have h1s := hSl n₁ h1
    have h2s := hSl n₂ h2
    have hmod := Tc_mod_five_two_pow_eq hc (h1s.2.1.trans h2s.2.1.symm) hw
    have hlt1 : n₁ < 5 * 2 ^ k := by have := h1s.1; rw [pow_succ] at this; omega
    have hlt2 : n₂ < 5 * 2 ^ k := by have := h2s.1; rw [pow_succ] at this; omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    exact hmod
  have hsub : Sl.image (decParityWordC c k) ⊆
      Finset.univ.filter (fun w : Fin k → Bool => (Dk : ℝ) ≤ (wordMult i₀ (wordOfFn w) : ℝ)) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨n, hn, rfl⟩
    have hns := hSl n hn
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [wordOfFn_decParityWordC, ← hns.2.1, wordMult_orbitWordC hc, hns.2.2]
  have hcard1 : (Sl.card : ℝ) ≤ 2 * (2 : ℝ) ^ (H * (k : ℝ)) * ((2 : ℝ) ^ k / (Dk : ℝ)) ^ t := by
    calc (Sl.card : ℝ) = ((Sl.image (decParityWordC c k)).card : ℝ) := by
          rw [Finset.card_image_of_injOn hinj]
      _ ≤ ((Finset.univ.filter (fun w : Fin k → Bool =>
            (Dk : ℝ) ≤ (wordMult i₀ (wordOfFn w) : ℝ))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ 2 * (2 : ℝ) ^ (H * (k : ℝ)) * ((2 : ℝ) ^ k / (Dk : ℝ)) ^ t :=
          card_base_words_ge_le hDk_pos i₀
  have hpow_simp : (2 : ℝ) ^ (H * (k : ℝ)) * ((2 : ℝ) ^ k / (Dk : ℝ)) ^ t =
      (2 : ℝ) ^ ((H - t * δ) * (k : ℝ)) := by
    rw [hDk_rpow, ← Real.rpow_natCast (2 : ℝ) k,
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  rw [mul_assoc, hpow_simp] at hcard1
  have hle2 : (2 : ℝ) ^ ((H - t * δ) * (k : ℝ)) ≤ (2 : ℝ) ^ ((H - g) * (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hgt.le H) hk_pos.le)
  have h2le : (2 : ℝ) ≤ ((2 * k + 1) * (k + 1) * (k + 1) : ℕ) * (C_sl * (k : ℝ)) := by
    have h1 : (1 : ℝ) ≤ ((2 * k + 1) * (k + 1) * (k + 1) : ℕ) := by
      have : 0 < (2 * k + 1) * (k + 1) * (k + 1) := by positivity
      exact_mod_cast Nat.succ_le_of_lt this
    have h3 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have h23 : (2 : ℝ) ≤ C_sl * (k : ℝ) := by
      calc (2 : ℝ) = 2 * 1 := (mul_one _).symm
        _ ≤ C_sl * (k : ℝ) := mul_le_mul hCsl_ge2 h3 (by norm_num) (by linarith only [hCsl_ge2])
    calc (2 : ℝ) = 1 * 2 := (one_mul _).symm
      _ ≤ ((2 * k + 1) * (k + 1) * (k + 1) : ℕ) * (C_sl * (k : ℝ)) :=
          mul_le_mul h1 h23 (by norm_num) (by linarith only [h1])
  have hgoal := mul_le_mul h2le hle2 (by positivity) (by linarith only [h2le])
  exact hcard1.trans (hgoal.trans_eq (mul_assoc _ _ _))

/-- Second-window residue menu cardinality bound `|Menu| ≤ 10 · 2^((H β + t δ + qε) k)`. -/
private lemma shell_menu_card_bound {c k Dk : ℕ} {Menu : Finset ℕ}
    (hc : c % 10 = 1) (hk_pos_n : 0 < k) (hDk_pos : (0 : ℝ) < (Dk : ℝ))
    (hMenu : ∀ y ∈ Menu, y < 5 * 2 ^ (k / 2) ∧
      (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 9) * ((k + k / 2 : ℕ) : ℝ)) / (Dk : ℝ) ≤ (decMultC c (k / 2) y : ℝ)) :
    (Menu.card : ℝ) ≤
      10 * (2 : ℝ) ^ (((1 - (517263295017 : ℝ) / 10 ^ 14) * (1 / 2) +
        (122 / 1129) * (Real.logb 2 (Dk : ℝ) / (k : ℝ) - 1) +
        (122 / 1129) * (1 / 10 ^ 9) * (1 + 1 / 2)) * (k : ℝ)) := by
  set m : ℕ := k / 2
  set H : ℝ := 1 - (517263295017 : ℝ) / 10 ^ 14
  set t : ℝ := 122 / 1129
  set β : ℝ := 1 / 2
  set ε : ℝ := 1 / 10 ^ 9
  set δ : ℝ := Real.logb 2 (Dk : ℝ) / (k : ℝ) - 1
  set D_min : ℝ := (2 : ℝ) ^ ((1 - ε) * ((k + m : ℕ) : ℝ)) / (Dk : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos_n
  have hH_pos : 0 < H := by dsimp [H]; norm_num
  have ht_pos : 0 < t := by dsimp [t]; norm_num
  have hε_pos : 0 < ε := by dsimp [ε]; norm_num
  have hDmin_pos : 0 < D_min := by dsimp [D_min]; positivity
  have hm_le : (m : ℝ) ≤ β * (k : ℝ) := by
    have h1 : 2 * m ≤ k := Nat.mul_div_le k 2
    have h1r : 2 * (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
    dsimp [β]; linarith only [h1r]
  have hDk_rpow : (Dk : ℝ) = (2 : ℝ) ^ ((1 + δ) * (k : ℝ)) := by
    dsimp [δ]
    rw [show (1 + (Real.logb 2 (Dk : ℝ) / (k : ℝ) - 1)) * (k : ℝ) = Real.logb 2 (Dk : ℝ) by
      field_simp [hk_pos.ne']; all_goals ring, Real.rpow_logb (by norm_num) (by norm_num) hDk_pos]
  have hpart : Menu ⊆ (Finset.univ : Finset (Fin 5)).biUnion
      (fun ch => Menu.filter (fun y => chartOf y = ch)) := by
    intro y hy; exact Finset.mem_biUnion.mpr ⟨chartOf y, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
  have hch_le : ∀ ch : Fin 5, ((Menu.filter (fun y => chartOf y = ch)).card : ℝ) ≤
      2 * (2 : ℝ) ^ (H * (m : ℝ)) * ((2 : ℝ) ^ m / D_min) ^ t := by
    intro ch
    set Mch := Menu.filter (fun y => chartOf y = ch)
    have hinj : Set.InjOn (decParityWordC c m) (Mch : Set ℕ) := by
      intro y₁ h1 y₂ h2 hw
      have h1f := Finset.mem_filter.mp h1
      have h2f := Finset.mem_filter.mp h2
      have hmod := Tc_mod_five_two_pow_eq hc (h1f.2.trans h2f.2.symm) hw
      rw [Nat.mod_eq_of_lt (hMenu y₁ h1f.1).1, Nat.mod_eq_of_lt (hMenu y₂ h2f.1).1] at hmod
      exact hmod
    have hsub : Mch.image (decParityWordC c m) ⊆
        Finset.univ.filter (fun w : Fin m → Bool => D_min ≤ (wordMult ch (wordOfFn w) : ℝ)) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
      have hyf := Finset.mem_filter.mp hy
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [wordOfFn_decParityWordC, ← hyf.2, wordMult_orbitWordC hc]
      exact (hMenu y hyf.1).2
    calc (Mch.card : ℝ) = ((Mch.image (decParityWordC c m)).card : ℝ) := by
          rw [Finset.card_image_of_injOn hinj]
      _ ≤ ((Finset.univ.filter (fun w : Fin m → Bool =>
            D_min ≤ (wordMult ch (wordOfFn w) : ℝ))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ 2 * (2 : ℝ) ^ (H * (m : ℝ)) * ((2 : ℝ) ^ m / D_min) ^ t :=
          card_base_words_ge_le hDmin_pos ch
  have hnat : Menu.card ≤ ∑ ch : Fin 5, (Menu.filter (fun y => chartOf y = ch)).card :=
    (Finset.card_le_card hpart).trans Finset.card_biUnion_le
  have h5 : (Menu.card : ℝ) ≤ 10 * (2 : ℝ) ^ (H * (m : ℝ)) * ((2 : ℝ) ^ m / D_min) ^ t := by
    calc (Menu.card : ℝ)
        ≤ ∑ ch : Fin 5, ((Menu.filter (fun y => chartOf y = ch)).card : ℝ) := by exact_mod_cast hnat
      _ ≤ ∑ _ch : Fin 5, (2 * (2 : ℝ) ^ (H * (m : ℝ)) * ((2 : ℝ) ^ m / D_min) ^ t) :=
          Finset.sum_le_sum fun ch _ => hch_le ch
      _ = 10 * (2 : ℝ) ^ (H * (m : ℝ)) * ((2 : ℝ) ^ m / D_min) ^ t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hexp_le : (2 : ℝ) ^ (H * (m : ℝ)) * ((2 : ℝ) ^ m / D_min) ^ t ≤
      (2 : ℝ) ^ ((H * β + t * δ + t * ε * (1 + β)) * (k : ℝ)) := by
    have hdiv_eq : (2 : ℝ) ^ m / D_min = (2 : ℝ) ^ (δ * (k : ℝ) + ε * ((k : ℝ) + (m : ℝ))) := by
      dsimp [D_min]
      rw [hDk_rpow, div_div_eq_mul_div, ← Real.rpow_natCast (2 : ℝ) m,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    rw [hdiv_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hte : 0 ≤ t * ε := mul_nonneg ht_pos.le hε_pos.le
    have hHm : H * (m : ℝ) ≤ H * (β * (k : ℝ)) := mul_le_mul_of_nonneg_left hm_le hH_pos.le
    have htem : t * ε * (m : ℝ) ≤ t * ε * (β * (k : ℝ)) := mul_le_mul_of_nonneg_left hm_le hte
    have hid : H * (β * (k : ℝ)) + t * δ * (k : ℝ) + t * ε * (k : ℝ) + t * ε * (β * (k : ℝ)) =
        (H * β + t * δ + t * ε * (1 + β)) * (k : ℝ) := by ring
    have hlhs : H * (m : ℝ) + (δ * (k : ℝ) + ε * ((k : ℝ) + (m : ℝ))) * t =
        H * (m : ℝ) + t * δ * (k : ℝ) + t * ε * (k : ℝ) + t * ε * (m : ℝ) := by ring
    linarith only [hHm, htem, hid, hlhs]
  rw [mul_assoc] at h5
  exact h5.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))

/-- Wrap separation on colliding pairs `Col`: fixing both endpoints mod `5 · 2^r` uniquely determines `p.2 - p.1`. -/
private lemma shell_col_shift_unique {c k Dk r : ℕ} {Col : Finset (ℕ × ℕ)}
    (hc : c % 10 = 1) (hk_c : c + 10 ≤ k) (hDk_sm : IsSmooth357 Dk)
    (hδ_lt : Real.logb 2 (Dk : ℝ) / (k : ℝ) - 1 < 5627 / 10 ^ 7)
    (hr_eq : r = Nat.ceil ((1 - (1 / 2 : ℝ) + max 0 (Real.logb 2 (Dk : ℝ) / (k : ℝ) - 1) +
      2 * (1 / 10 ^ 9 : ℝ)) * (k : ℝ)))
    (hck_le_2k : (c : ℝ) * (k : ℝ) * (2 : ℝ) ^ ((1 / 10 ^ 9 : ℝ) * (k : ℝ)) ≤ (2 : ℝ) ^ k)
    (hsep_k : ∀ D : ℕ, IsSmooth357 D →
      Real.logb 2 (D : ℝ) / (k : ℝ) - 1 ≤ 5627 / 10 ^ 7 →
      let m : ℕ := Nat.floor ((1 - (1 / 2 : ℝ)) * (k : ℝ))
      let ω : ℝ := Real.logb 2 (D : ℝ) / (k : ℝ) - 1
      let r₀ : ℕ := Nat.ceil (((1 / 2 : ℝ) + max 0 ω + (1 / 10 ^ 9 : ℝ) + (1 / 10 ^ 9 : ℝ)) * (k : ℝ))
      ∀ r' : ℕ, r₀ ≤ r' →
        ∀ R : ℝ, 0 ≤ R → R ≤ (k : ℝ) ^ ((c : ℝ) + 4) * (2 : ℝ) ^ ((1 / 10 ^ 9 : ℝ) * (k : ℝ)) →
          ∀ d₁ d₂ t₁ t₂ : ℤ,
            |(d₁ : ℝ) - (t₁ : ℝ) * (2 : ℝ) ^ (k + m) / (D : ℝ)| ≤ R →
            |(d₂ : ℝ) - (t₂ : ℝ) * (2 : ℝ) ^ (k + m) / (D : ℝ)| ≤ R →
            |(t₁ : ℝ)| ≤ ((c : ℝ) + 4) * (D : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) →
            |(t₂ : ℝ)| ≤ ((c : ℝ) + 4) * (D : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) →
            (2 : ℤ) ^ r' ∣ (d₁ - d₂) → d₁ = d₂)
    (hCol : ∀ p ∈ Col, p.1 ∈ shellSurvivorsC c k ∧ p.2 ∈ shellSurvivorsC c k ∧
      decMultC c k p.1 = Dk ∧ decMultC c k p.2 = Dk ∧
      (Tc c)^[k] p.1 % (5 * 2 ^ (k / 2)) = (Tc c)^[k] p.2 % (5 * 2 ^ (k / 2))) :
    ∀ p₁ ∈ Col, ∀ p₂ ∈ Col,
      p₁.1 % (5 * 2 ^ r) = p₂.1 % (5 * 2 ^ r) →
      p₁.2 % (5 * 2 ^ r) = p₂.2 % (5 * 2 ^ r) →
      (p₁.2 : ℤ) - (p₁.1 : ℤ) = (p₂.2 : ℤ) - (p₂.1 : ℤ) := by
  set m : ℕ := k / 2
  set ε : ℝ := 1 / 10 ^ 9
  set C_sep : ℝ := (c : ℝ) + 4
  change (c : ℝ) * (k : ℝ) * (2 : ℝ) ^ (ε * (k : ℝ)) ≤ (2 : ℝ) ^ k at hck_le_2k
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hε_pos : 0 < ε := by dsimp [ε]; norm_num
  have hDk_pos : (0 : ℝ) < (Dk : ℝ) := Nat.cast_pos.mpr hDk_sm.1
  have hm_floor : Nat.floor ((1 - (1 / 2 : ℝ)) * (k : ℝ)) = m := by
    apply (Nat.floor_eq_iff (mul_nonneg (by norm_num) hk_pos.le)).mpr
    have h1 : 2 * m ≤ k := Nat.mul_div_le k 2
    have h2 : k < 2 * (m + 1) := by dsimp [m]; omega
    have h1r : 2 * (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
    have h2r : (k : ℝ) < 2 * ((m : ℝ) + 1) := by exact_mod_cast h2
    constructor <;> linarith only [h1r, h2r]
  intro ⟨n₁, n₁'⟩ hp1 ⟨n₂, n₂'⟩ hp2 hmod1 hmod2
  have hloc_pair : ∀ p ∈ Col,
      ∃ t_p : ℤ,
        |((p.2 : ℤ) - (p.1 : ℤ) : ℝ) - (t_p : ℝ) * (2 : ℝ) ^ (k + m) / (Dk : ℝ)| ≤
          (c : ℝ) * (k : ℝ) * (2 : ℝ) ^ (ε * (k : ℝ)) ∧
        |(t_p : ℝ)| ≤ C_sep * (Dk : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := by
    intro ⟨x, y⟩ hxy
    have hxyc := hCol (x, y) hxy
    have h2m_mod : (Tc c)^[k] x % (2 ^ m) = (Tc c)^[k] y % (2 ^ m) :=
      mod_two_pow_eq_of_mod_five_mul hxyc.2.2.2.2
    have hdvd_diff : (2 : ℤ) ^ m ∣ ((Tc c)^[k] y : ℤ) - ((Tc c)^[k] x : ℤ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        int_dvd_sub_of_nat_mod_eq h2m_mod.symm
    rcases hdvd_diff with ⟨t_p, ht_p⟩
    have haff_x : (2 : ℝ) ^ k * ((Tc c)^[k] x : ℝ) =
        (Dk : ℝ) * (x : ℝ) + (c : ℝ) * (decOffsetC c k x : ℝ) := by
      have := two_pow_mul_iterate_Tc hc k x
      rw [hxyc.2.2.1] at this; exact_mod_cast this
    have haff_y : (2 : ℝ) ^ k * ((Tc c)^[k] y : ℝ) =
        (Dk : ℝ) * (y : ℝ) + (c : ℝ) * (decOffsetC c k y : ℝ) := by
      have := two_pow_mul_iterate_Tc hc k y
      rw [hxyc.2.2.2.1] at this; exact_mod_cast this
    have hdiff_id : ((y : ℝ) - (x : ℝ)) - (t_p : ℝ) * (2 : ℝ) ^ (k + m) / (Dk : ℝ) =
        (c : ℝ) * ((decOffsetC c k x : ℝ) / (Dk : ℝ) - (decOffsetC c k y : ℝ) / (Dk : ℝ)) := by
      have htpr : ((Tc c)^[k] y : ℝ) - ((Tc c)^[k] x : ℝ) = (2 : ℝ) ^ m * (t_p : ℝ) := by
        exact_mod_cast ht_p
      have hsub : (Dk : ℝ) * ((y : ℝ) - (x : ℝ)) =
          (2 : ℝ) ^ k * (((Tc c)^[k] y : ℝ) - ((Tc c)^[k] x : ℝ)) -
            (c : ℝ) * ((decOffsetC c k y : ℝ) - (decOffsetC c k x : ℝ)) := by
        rw [mul_sub, mul_sub, mul_sub]; linarith only [haff_x, haff_y]
      have hpow : (2 : ℝ) ^ k * ((2 : ℝ) ^ m * (t_p : ℝ)) = (t_p : ℝ) * (2 : ℝ) ^ (k + m) := by
        rw [pow_add]; ring
      rw [htpr, hpow] at hsub
      apply mul_left_cancel₀ hDk_pos.ne'
      calc (Dk : ℝ) * (((y : ℝ) - (x : ℝ)) - (t_p : ℝ) * (2 : ℝ) ^ (k + m) / (Dk : ℝ))
          = (Dk : ℝ) * ((y : ℝ) - (x : ℝ)) - (t_p : ℝ) * (2 : ℝ) ^ (k + m) := by
              rw [mul_sub, mul_div_cancel₀ _ hDk_pos.ne']
        _ = -((c : ℝ) * ((decOffsetC c k y : ℝ) - (decOffsetC c k x : ℝ))) := by linarith only [hsub]
        _ = (c : ℝ) * ((decOffsetC c k x : ℝ) - (decOffsetC c k y : ℝ)) := by ring
        _ = (Dk : ℝ) * ((c : ℝ) * ((decOffsetC c k x : ℝ) / (Dk : ℝ) - (decOffsetC c k y : ℝ) / (Dk : ℝ))) := by
              rw [← mul_assoc, mul_comm (Dk : ℝ) (c : ℝ), mul_assoc, mul_sub (Dk : ℝ),
                mul_div_cancel₀ _ hDk_pos.ne', mul_div_cancel₀ _ hDk_pos.ne']
    have hBx : (decOffsetC c k x : ℝ) / (Dk : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ (ε * (k : ℝ)) := by
      rw [← hxyc.2.2.1]
      exact Tc_intercept_bound_of_mult_floor hε_pos
        (fun j hj => (mem_shellSurvivorsC hxyc.1).2.2 j (by omega))
    have hBy : (decOffsetC c k y : ℝ) / (Dk : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ (ε * (k : ℝ)) := by
      rw [← hxyc.2.2.2.1]
      exact Tc_intercept_bound_of_mult_floor hε_pos
        (fun j hj => (mem_shellSurvivorsC hxyc.2.1).2.2 j (by omega))
    have hloc : |((y : ℤ) - (x : ℤ) : ℝ) - (t_p : ℝ) * (2 : ℝ) ^ (k + m) / (Dk : ℝ)| ≤
        (c : ℝ) * (k : ℝ) * (2 : ℝ) ^ (ε * (k : ℝ)) := by
      push_cast; rw [hdiff_id, abs_mul, abs_of_pos hc_pos]
      have h0x : 0 ≤ (decOffsetC c k x : ℝ) / (Dk : ℝ) := by positivity
      have h0y : 0 ≤ (decOffsetC c k y : ℝ) / (Dk : ℝ) := by positivity
      have habs : |(decOffsetC c k x : ℝ) / (Dk : ℝ) - (decOffsetC c k y : ℝ) / (Dk : ℝ)| ≤
          (k : ℝ) * (2 : ℝ) ^ (ε * (k : ℝ)) := by rw [abs_le]; constructor <;> linarith only [hBx, hBy, h0x, h0y]
      have := mul_le_mul_of_nonneg_left habs hc_pos.le
      rwa [← mul_assoc] at this
    have hxy_abs : |(y : ℝ) - (x : ℝ)| ≤ (2 : ℝ) ^ k := by
      have hx1 : (2 : ℝ) ^ k ≤ (x : ℝ) := by exact_mod_cast (mem_shellSurvivorsC hxyc.1).1
      have hx2 : (x : ℝ) < 2 * (2 : ℝ) ^ k := by
        have := (mem_shellSurvivorsC hxyc.1).2.1; rw [pow_succ'] at this; exact_mod_cast this
      have hy1 : (2 : ℝ) ^ k ≤ (y : ℝ) := by exact_mod_cast (mem_shellSurvivorsC hxyc.2.1).1
      have hy2 : (y : ℝ) < 2 * (2 : ℝ) ^ k := by
        have := (mem_shellSurvivorsC hxyc.2.1).2.1; rw [pow_succ'] at this; exact_mod_cast this
      rw [abs_le]; constructor <;> linarith only [hx1, hx2, hy1, hy2]
    have htp_le : |(t_p : ℝ)| ≤ C_sep * (Dk : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := by
      have htri : |(t_p : ℝ) * (2 : ℝ) ^ (k + m) / (Dk : ℝ)| ≤ 2 * (2 : ℝ) ^ k := by
        have h1 : |(t_p : ℝ) * (2 : ℝ) ^ (k + m) / (Dk : ℝ)| - |(y : ℝ) - (x : ℝ)| ≤
            |(y : ℝ) - (x : ℝ) - (t_p : ℝ) * (2 : ℝ) ^ (k + m) / (Dk : ℝ)| := by
          have h := abs_sub_abs_le_abs_sub ((t_p : ℝ) * (2 : ℝ) ^ (k + m) / (Dk : ℝ)) ((y : ℝ) - (x : ℝ))
          rwa [abs_sub_comm ((t_p : ℝ) * (2 : ℝ) ^ (k + m) / (Dk : ℝ))] at h
        have hloc' : |(y : ℝ) - (x : ℝ) - (t_p : ℝ) * (2 : ℝ) ^ (k + m) / (Dk : ℝ)| ≤
            (c : ℝ) * (k : ℝ) * (2 : ℝ) ^ (ε * (k : ℝ)) := by
          push_cast at hloc; exact hloc
        calc |(t_p : ℝ) * (2 : ℝ) ^ (k + m) / (Dk : ℝ)|
            ≤ |(y : ℝ) - (x : ℝ) - (t_p : ℝ) * (2 : ℝ) ^ (k + m) / (Dk : ℝ)| + |(y : ℝ) - (x : ℝ)| :=
              sub_le_iff_le_add.mp h1
          _ ≤ (c : ℝ) * (k : ℝ) * (2 : ℝ) ^ (ε * (k : ℝ)) + (2 : ℝ) ^ k :=
              add_le_add hloc' hxy_abs
          _ ≤ (2 : ℝ) ^ k + (2 : ℝ) ^ k := add_le_add hck_le_2k le_rfl
          _ = 2 * (2 : ℝ) ^ k := (two_mul _).symm
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + m)),
        abs_of_pos hDk_pos, div_le_iff₀ hDk_pos] at htri
      have hneg : (2 : ℝ) ^ (-(m : ℝ)) = ((2 : ℝ) ^ m)⁻¹ := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      rw [hneg]
      have hpow : (2 : ℝ) ^ (k + m) = (2 : ℝ) ^ k * (2 : ℝ) ^ m := pow_add 2 k m
      rw [hpow] at htri
      have hle2 : |(t_p : ℝ)| ≤ 2 * (Dk : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
        have hm_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hk_2p : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hmul : |(t_p : ℝ)| * (2 : ℝ) ^ m ≤ 2 * (Dk : ℝ) := by
          have hl : |(t_p : ℝ)| * ((2 : ℝ) ^ k * (2 : ℝ) ^ m) =
              (|(t_p : ℝ)| * (2 : ℝ) ^ m) * (2 : ℝ) ^ k := by ring
          have hr : 2 * (2 : ℝ) ^ k * (Dk : ℝ) = (2 * (Dk : ℝ)) * (2 : ℝ) ^ k := by ring
          rw [hl, hr] at htri
          exact le_of_mul_le_mul_right htri hk_2p
        rw [← div_eq_mul_inv, le_div_iff₀ hm_pos]; exact hmul
      have h2C : (2 : ℝ) ≤ C_sep := by dsimp [C_sep]; linarith only [hc_pos]
      have := mul_le_mul_of_nonneg_right h2C (by positivity : 0 ≤ (Dk : ℝ) * ((2 : ℝ) ^ m)⁻¹)
      rw [← mul_assoc, ← mul_assoc] at this
      exact hle2.trans this
    exact ⟨t_p, hloc, htp_le⟩
  obtain ⟨t₁, hloc1, ht1⟩ := hloc_pair (n₁, n₁') hp1
  obtain ⟨t₂, hloc2, ht2⟩ := hloc_pair (n₂, n₂') hp2
  have hR_le : (c : ℝ) * (k : ℝ) * (2 : ℝ) ^ (ε * (k : ℝ)) ≤
      (k : ℝ) ^ C_sep * (2 : ℝ) ^ (ε * (k : ℝ)) := by
    have hck : (c : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ C_sep := by
      have hc_le_k : (c : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : c ≤ k)
      have hk2 : (k : ℝ) ^ (2 : ℕ) ≤ (k : ℝ) ^ C_sep := by
        rw [← Real.rpow_natCast (k : ℝ) 2]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ k))
          (by dsimp [C_sep]; push_cast; linarith only [hc_pos])
      have hck2 : (c : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ (2 : ℕ) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hc_le_k hk_pos.le
      exact hck2.trans hk2
    exact mul_le_mul_of_nonneg_right hck (by positivity)
  have hdiv_r : (2 : ℤ) ^ r ∣ (((n₁' : ℤ) - (n₁ : ℤ)) - ((n₂' : ℤ) - (n₂ : ℤ))) := by
    have hm1 : n₁ % 2 ^ r = n₂ % 2 ^ r := mod_two_pow_eq_of_mod_five_mul hmod1
    have hm2 : n₁' % 2 ^ r = n₂' % 2 ^ r := mod_two_pow_eq_of_mod_five_mul hmod2
    have hd1 : (2 : ℤ) ^ r ∣ (n₁ : ℤ) - (n₂ : ℤ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using int_dvd_sub_of_nat_mod_eq hm1
    have hd2 : (2 : ℤ) ^ r ∣ (n₁' : ℤ) - (n₂' : ℤ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using int_dvd_sub_of_nat_mod_eq hm2
    have hsub := dvd_sub hd2 hd1
    have hrew : ((n₁' : ℤ) - (n₂' : ℤ)) - ((n₁ : ℤ) - (n₂ : ℤ)) =
        ((n₁' : ℤ) - (n₁ : ℤ)) - ((n₂' : ℤ) - (n₂ : ℤ)) := by ring
    rwa [hrew] at hsub
  have hr_eq_r0 : Nat.ceil (((1 / 2 : ℝ) + max 0 (Real.logb 2 (Dk : ℝ) / (k : ℝ) - 1) +
      (1 / 10 ^ 9 : ℝ) + (1 / 10 ^ 9 : ℝ)) * (k : ℝ)) = r := by
    rw [hr_eq]; congr 1; ring
  exact hsep_k Dk hDk_sm hδ_lt.le r hr_eq_r0.le
    ((c : ℝ) * (k : ℝ) * (2 : ℝ) ^ (ε * (k : ℝ))) (by positivity) hR_le
    ((n₁' : ℤ) - (n₁ : ℤ)) ((n₂' : ℤ) - (n₂ : ℤ)) t₁ t₂
    (by rw [hm_floor, Int.cast_sub]; exact hloc1) (by rw [hm_floor, Int.cast_sub]; exact hloc2)
    (by rw [hm_floor]; exact ht1) (by rw [hm_floor]; exact ht2) hdiv_r

/-- Far-pair bound via `Tc_carry_tree_pairing` and `carry_paired_tree_uniform_const`. -/
private lemma shell_far_col_bound {c k r L Dr Dsuf H_cut : ℕ} {ρ δ d_r b : ℝ}
    {P : Finset ℕ} {FarCol : Finset (ℕ × ℕ)}
    (hc : c % 10 = 1) (hk_pos : (0 : ℝ) < (k : ℝ)) (hrL : r + L = k)
    (hL_le : (L : ℝ) ≤ (1 - ρ) * (k : ℝ))
    (hDsuf_rpow : (Dsuf : ℝ) / (2 : ℝ) ^ L = (2 : ℝ) ^ ((δ - d_r) * (k : ℝ)))
    (hb0 : 0 ≤ b) (hH_cut : H_cut = Nat.ceil (b * (k : ℝ)))
    (hP_card : (P.card : ℝ) ≤
      4 * (2 : ℝ) ^ (((1 - (517263295017 : ℝ) / 10 ^ 14) * ρ - (122 / 1129) * d_r) * (k : ℝ)))
    (hFar_mem : ∀ p ∈ FarCol, p.1 ∈ shellSurvivorsC c k ∧ p.2 ∈ shellSurvivorsC c k ∧
      p.1 % (5 * 2 ^ r) ∈ P ∧ p.2 % (5 * 2 ^ r) ∈ P ∧
      decMultC c r p.1 = Dr ∧ decMultC c r p.2 = Dr ∧
      decMultC c L ((Tc c)^[r] p.1) = Dsuf ∧ decMultC c L ((Tc c)^[r] p.2) = Dsuf ∧
      H_cut ≤ listHamming (orbitWordC c L ((Tc c)^[r] p.1)) (orbitWordC c L ((Tc c)^[r] p.2)))
    (hFar_sep : ∀ p₁ ∈ FarCol, ∀ p₂ ∈ FarCol,
      p₁.1 % (5 * 2 ^ r) = p₂.1 % (5 * 2 ^ r) →
      p₁.2 % (5 * 2 ^ r) = p₂.2 % (5 * 2 ^ r) →
      (p₁.2 : ℤ) - (p₁.1 : ℤ) = (p₂.2 : ℤ) - (p₂.1 : ℤ)) :
    (FarCol.card : ℝ) ≤
      64 * (2 : ℝ) ^ ((2 * (1 - (517263295017 : ℝ) / 10 ^ 14) * ρ - 2 * (122 / 1129) * d_r +
        (994888886 / 10 ^ 9) * (1 - ρ) - (3 / 25) * (δ - d_r) -
        b * Real.logb 2 (1002064 / 10 ^ 6 : ℝ)) * (k : ℝ)) := by
  set H : ℝ := 1 - (517263295017 : ℝ) / 10 ^ 14
  set t : ℝ := 122 / 1129
  set u : ℝ := 3 / 25
  set Hu : ℝ := 994888886 / 10 ^ 9
  set len : ℝ := 1 - ρ
  change (L : ℝ) ≤ len * (k : ℝ) at hL_le
  set z : ℝ := 1002064 / 10 ^ 6
  set logZ : ℝ := Real.logb 2 z
  have hHu_pos : 0 < Hu := by dsimp [Hu]; norm_num
  have hz_gt1 : 1 < z := by dsimp [z]; norm_num
  have hz_pos : 0 < z := by linarith only [hz_gt1]
  have hpart : FarCol ⊆ (P ×ˢ P).biUnion (fun ab =>
      FarCol.filter (fun p => p.1 % (5 * 2 ^ r) = ab.1 ∧ p.2 % (5 * 2 ^ r) = ab.2)) := by
    intro ⟨n, n'⟩ hnn'
    have hm := hFar_mem (n, n') hnn'
    exact Finset.mem_biUnion.mpr ⟨(n % (5 * 2 ^ r), n' % (5 * 2 ^ r)),
      Finset.mem_product.mpr ⟨hm.2.2.1, hm.2.2.2.1⟩,
      Finset.mem_filter.mpr ⟨hnn', rfl, rfl⟩⟩
  have hfib_le : ∀ ab ∈ P ×ˢ P,
      ((FarCol.filter (fun p => p.1 % (5 * 2 ^ r) = ab.1 ∧ p.2 % (5 * 2 ^ r) = ab.2)).card : ℝ) ≤
        4 * (2 : ℝ) ^ ((Hu * len - u * (δ - d_r) - b * logZ) * (k : ℝ)) := by
    intro ⟨a₁, a₂⟩ _
    set F := FarCol.filter (fun p => p.1 % (5 * 2 ^ r) = a₁ ∧ p.2 % (5 * 2 ^ r) = a₂)
    by_cases hFne : F.Nonempty
    · obtain ⟨⟨n₀, n₀'⟩, h0F, h0min⟩ := Finset.exists_min_image F Prod.fst hFne
      have h0_far := (Finset.mem_filter.mp h0F).1
      have h0_m1 := (Finset.mem_filter.mp h0F).2.1
      have h0_m2 := (Finset.mem_filter.mp h0F).2.2
      have h0m := hFar_mem (n₀, n₀') h0_far
      set x₀ := (Tc c)^[r] n₀
      set y₀ := (Tc c)^[r] n₀'
      have hDr_odd : Dr % 2 = 1 := by rw [← h0m.2.2.2.2.1]; exact decMultC_odd c r n₀
      have hDsuf_pos : (0 : ℝ) < (Dsuf : ℝ) := by
        rw [← h0m.2.2.2.2.2.2.1]; exact Nat.cast_pos.mpr (decMultC_pos c L _)
      set E₀ : ℤ := (Dr : ℤ) * (y₀ : ℤ) - (Dr : ℤ) * (x₀ : ℤ)
      have hrel0 : (Dr : ℤ) * (y₀ : ℤ) = (Dr : ℤ) * (x₀ : ℤ) + E₀ := by dsimp [E₀]; ring
      let toU : ℕ × ℕ → ℕ := fun p => (p.1 - n₀) / (5 * 2 ^ r)
      set U := F.image toU
      have hU_sub : U ⊆ Finset.range (2 ^ L) := by
        intro uIdx hu
        rcases Finset.mem_image.mp hu with ⟨⟨n, n'⟩, hp, rfl⟩
        rw [Finset.mem_range]
        have hlt : n < 2 ^ (k + 1) := (mem_shellSurvivorsC (hFar_mem _ (Finset.mem_filter.mp hp).1).1).2.1
        have hge : 2 ^ k ≤ n₀ := (mem_shellSurvivorsC h0m.1).1
        apply Nat.div_lt_of_lt_mul
        rw [show 5 * 2 ^ r * 2 ^ L = 5 * 2 ^ k by rw [mul_assoc, ← pow_add, hrL]]
        rw [pow_succ] at hlt; omega
      have hU_inj : Set.InjOn toU (F : Set (ℕ × ℕ)) := by
        intro ⟨n₁, n₁'⟩ h1 ⟨n₂, n₂'⟩ h2 hdiv
        have h1m1 := (Finset.mem_filter.mp h1).2.1
        have h1m2 := (Finset.mem_filter.mp h1).2.2
        have h2m1 := (Finset.mem_filter.mp h2).2.1
        have h2m2 := (Finset.mem_filter.mp h2).2.2
        have hle1 : n₀ ≤ n₁ := h0min (n₁, n₁') h1
        have hle2 : n₀ ≤ n₂ := h0min (n₂, n₂') h2
        have hdvd1 : 5 * 2 ^ r ∣ n₁ - n₀ := nat_dvd_sub_of_mod_eq hle1 (h1m1.trans h0_m1.symm)
        have hdvd2 : 5 * 2 ^ r ∣ n₂ - n₀ := nat_dvd_sub_of_mod_eq hle2 (h2m1.trans h0_m1.symm)
        have heq1 : n₁ - n₀ = 5 * 2 ^ r * toU (n₁, n₁') := (Nat.mul_div_cancel' hdvd1).symm
        have heq2 : n₂ - n₀ = 5 * 2 ^ r * toU (n₂, n₂') := (Nat.mul_div_cancel' hdvd2).symm
        have hn_eq : n₁ = n₂ := by rw [hdiv] at heq1; omega
        have hsh := hFar_sep (n₁, n₁') (Finset.mem_filter.mp h1).1
          (n₂, n₂') (Finset.mem_filter.mp h2).1
          (h1m1.trans h2m1.symm) (h1m2.trans h2m2.symm)
        have hn'_eq : n₁' = n₂' := by omega
        exact Prod.ext hn_eq hn'_eq
      set M_suf : ℝ := (1 / 2 : ℝ) * (2 : ℝ) ^ (-Hu * (L : ℝ)) *
        ((Dsuf : ℝ) / (2 : ℝ) ^ L) ^ u * z ^ (b * (k : ℝ))
      have hMsuf_pos : 0 < M_suf := by dsimp [M_suf]; positivity
      have hU_term : ∀ uIdx ∈ U, M_suf ≤
          z ^ listHamming (orbitWordC c L (x₀ + 5 * Dr * uIdx))
            (orbitWordC c L (y₀ + 5 * Dr * uIdx)) *
          Real.sqrt (lawWordProb suffixProb (chartOf x₀) (orbitWordC c L (x₀ + 5 * Dr * uIdx)) *
            lawWordProb suffixProb (chartOf y₀) (orbitWordC c L (y₀ + 5 * Dr * uIdx))) := by
        intro uIdx hu
        rcases Finset.mem_image.mp hu with ⟨⟨n, n'⟩, hp, rfl⟩
        have hp_far := (Finset.mem_filter.mp hp).1
        have hpm := hFar_mem (n, n') hp_far
        have hle : n₀ ≤ n := h0min (n, n') hp
        have hpm1 := (Finset.mem_filter.mp hp).2.1
        have hpm2 := (Finset.mem_filter.mp hp).2.2
        have hdvd : 5 * 2 ^ r ∣ n - n₀ := nat_dvd_sub_of_mod_eq hle (hpm1.trans h0_m1.symm)
        have hn_eq : n = n₀ + 5 * 2 ^ r * toU (n, n') := by
          have := Nat.mul_div_cancel' hdvd; dsimp [toU]; omega
        have hsh : (n' : ℤ) - (n : ℤ) = (n₀' : ℤ) - (n₀ : ℤ) :=
          hFar_sep (n, n') hp_far (n₀, n₀') h0_far (hpm1.trans h0_m1.symm) (hpm2.trans h0_m2.symm)
        have hn'_eq : n' = n₀' + 5 * 2 ^ r * toU (n, n') := by omega
        have hTx : (Tc c)^[r] n = x₀ + 5 * Dr * toU (n, n') :=
          (congrArg ((Tc c)^[r]) hn_eq).trans (by
            rw [(iterate_Tc_add_five_mul_two_pow hc r n₀ _).1, h0m.2.2.2.2.1])
        have hTy : (Tc c)^[r] n' = y₀ + 5 * Dr * toU (n, n') :=
          (congrArg ((Tc c)^[r]) hn'_eq).trans (by
            rw [(iterate_Tc_add_five_mul_two_pow hc r n₀' _).1, h0m.2.2.2.2.2.1])
        rw [← hTx, ← hTy]
        have hchx : chartOf ((Tc c)^[r] n) = chartOf x₀ := by
          rw [hTx, show x₀ + 5 * Dr * toU (n, n') = x₀ + 5 * (Dr * toU (n, n')) by ring]
          exact chartOf_add_five_mul _ _
        have hchy : chartOf ((Tc c)^[r] n') = chartOf y₀ := by
          rw [hTy, show y₀ + 5 * Dr * toU (n, n') = y₀ + 5 * (Dr * toU (n, n')) by ring]
          exact chartOf_add_five_mul _ _
        have hpw_suf : ∀ x : ℕ, decMultC c L ((Tc c)^[r] x) = Dsuf →
            (1 / 2 : ℝ) * (2 : ℝ) ^ (-Hu * (L : ℝ)) * ((Dsuf : ℝ) / (2 : ℝ) ^ L) ^ u ≤
              lawWordProb suffixProb (chartOf ((Tc c)^[r] x)) (orbitWordC c L ((Tc c)^[r] x)) := by
          intro x hxD
          have hpw := perron_word_weight_lower (v := suffixVecR) (t := u) (H := Hu)
            (vmin := 82437269671469) (vmax := 100000000000000)
            suffixVec_pos (by norm_num) suffixVec_bounds
            (fun ch => by
              have := (suffix_tilt_pressure_cert ch).le
              have heq : (2 : ℝ) ^ (-u) * perronRowSum suffixVecR u ch / suffixVecR ch =
                  (2 : ℝ) ^ (-u) * (perronRowSum suffixVecR u ch / suffixVecR ch) :=
                mul_div_assoc _ _ _
              rw [heq]; exact this)
            (chartOf ((Tc c)^[r] x)) (orbitWordC c L ((Tc c)^[r] x))
          rw [orbitWordC_length, wordMult_orbitWordC hc, hxD] at hpw
          have hrat : (1 / 2 : ℝ) ≤ 82437269671469 / 100000000000000 := by norm_num
          exact (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hrat (by positivity)) (by positivity)).trans hpw
        have hw1 := hpw_suf n hpm.2.2.2.2.2.2.1
        have hw2 := hpw_suf n' hpm.2.2.2.2.2.2.2.1
        rw [hchx] at hw1; rw [hchy] at hw2
        have hbase_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-Hu * (L : ℝ)) *
            ((Dsuf : ℝ) / (2 : ℝ) ^ L) ^ u := by positivity
        have hsqrt_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ (-Hu * (L : ℝ)) * ((Dsuf : ℝ) / (2 : ℝ) ^ L) ^ u ≤
            Real.sqrt (lawWordProb suffixProb (chartOf x₀) (orbitWordC c L ((Tc c)^[r] n)) *
              lawWordProb suffixProb (chartOf y₀) (orbitWordC c L ((Tc c)^[r] n'))) := by
          rw [← Real.sqrt_mul_self hbase_nn]
          exact Real.sqrt_le_sqrt (mul_le_mul hw1 hw2 hbase_nn (hbase_nn.trans hw1))
        have hz_ge : z ^ (b * (k : ℝ)) ≤
            z ^ listHamming (orbitWordC c L ((Tc c)^[r] n)) (orbitWordC c L ((Tc c)^[r] n')) := by
          rw [← Real.rpow_natCast z]
          apply Real.rpow_le_rpow_of_exponent_le hz_gt1.le
          have hp_H := hpm.2.2.2.2.2.2.2.2
          rw [hH_cut] at hp_H
          exact (Nat.le_ceil (b * (k : ℝ))).trans (by exact_mod_cast hp_H)
        have hmul := mul_le_mul hz_ge hsqrt_ge hbase_nn (pow_nonneg hz_pos.le _)
        dsimp [M_suf]
        rwa [mul_comm (z ^ (b * (k : ℝ)))] at hmul
      obtain ⟨tree, htree_eq⟩ := Tc_carry_tree_pairing hc L Dr Dr x₀ y₀ E₀ hDr_odd hDr_odd hrel0
      have htree_ub := carry_paired_tree_uniform_const (chartOf x₀) (chartOf y₀)
        (((Dr : ℤ) * (Dr : ℤ)) % 4 == 3) (E₀ % 2 == 1) tree
      have hU_sum : (U.card : ℝ) * M_suf ≤ 103 / 100 := by
        calc (U.card : ℝ) * M_suf = ∑ _u ∈ U, M_suf := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ uIdx ∈ U, z ^ listHamming (orbitWordC c L (x₀ + 5 * Dr * uIdx))
                (orbitWordC c L (y₀ + 5 * Dr * uIdx)) *
              Real.sqrt (lawWordProb suffixProb (chartOf x₀) (orbitWordC c L (x₀ + 5 * Dr * uIdx)) *
                lawWordProb suffixProb (chartOf y₀) (orbitWordC c L (y₀ + 5 * Dr * uIdx))) :=
              Finset.sum_le_sum hU_term
          _ ≤ ∑ uIdx ∈ Finset.range (2 ^ L),
              z ^ listHamming (orbitWordC c L (x₀ + 5 * Dr * uIdx))
                (orbitWordC c L (y₀ + 5 * Dr * uIdx)) *
              Real.sqrt (lawWordProb suffixProb (chartOf x₀) (orbitWordC c L (x₀ + 5 * Dr * uIdx)) *
                lawWordProb suffixProb (chartOf y₀) (orbitWordC c L (y₀ + 5 * Dr * uIdx))) :=
              Finset.sum_le_sum_of_subset_of_nonneg hU_sub (fun _ _ _ => by positivity)
          _ = carryTreeSum (chartOf x₀) (chartOf y₀) (((Dr : ℤ) * (Dr : ℤ)) % 4 == 3)
                (E₀ % 2 == 1) tree := htree_eq
          _ ≤ 103 / 100 := (htree_ub.1.trans htree_ub.2.le)
      have hF_card_eq : (F.card : ℝ) = (U.card : ℝ) := by
        exact_mod_cast (Finset.card_image_of_injOn hU_inj).symm
      have hMinv : M_suf⁻¹ ≤ 2 * (2 : ℝ) ^ ((Hu * len - u * (δ - d_r) - b * logZ) * (k : ℝ)) := by
        dsimp [M_suf]
        rw [mul_inv, mul_inv, mul_inv,
          neg_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv,
          hDsuf_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        have hz_rpow : (z ^ (b * (k : ℝ)))⁻¹ = (2 : ℝ) ^ (-b * logZ * (k : ℝ)) := by
          have hz2 : z = (2 : ℝ) ^ logZ :=
            (Real.rpow_logb (by norm_num) (by norm_num) hz_pos).symm
          conv_lhs => rw [hz2]
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
        rw [hz_rpow]
        have h2L : (2 : ℝ) ^ (Hu * (L : ℝ)) ≤ (2 : ℝ) ^ (Hu * len * (k : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            ((mul_le_mul_of_nonneg_left hL_le hHu_pos.le).trans_eq (by ring))
        have hcomb : (2 : ℝ) ^ (Hu * len * (k : ℝ)) *
            (2 : ℝ) ^ (-((δ - d_r) * (k : ℝ) * u)) * (2 : ℝ) ^ (-b * logZ * (k : ℝ)) =
            (2 : ℝ) ^ ((Hu * len - u * (δ - d_r) - b * logZ) * (k : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
        have h12 : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
        rw [h12, ← hcomb]
        have hmul : 2 * (2 : ℝ) ^ (Hu * (L : ℝ)) *
            (2 : ℝ) ^ (-((δ - d_r) * (k : ℝ) * u)) * (2 : ℝ) ^ (-b * logZ * (k : ℝ)) ≤
            2 * (2 : ℝ) ^ (Hu * len * (k : ℝ)) *
            (2 : ℝ) ^ (-((δ - d_r) * (k : ℝ) * u)) * (2 : ℝ) ^ (-b * logZ * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2L (by norm_num : (0 : ℝ) ≤ 2)) (by positivity))
            (by positivity)
        exact hmul.trans_eq (by ring)
      have hU_le : (U.card : ℝ) ≤ (103 / 100 : ℝ) * M_suf⁻¹ := by
        have := mul_le_mul_of_nonneg_right hU_sum (inv_nonneg.mpr hMsuf_pos.le)
        rw [mul_assoc, mul_inv_cancel₀ hMsuf_pos.ne', mul_one] at this
        exact this
      rw [hF_card_eq]
      calc (U.card : ℝ) ≤ (103 / 100 : ℝ) * (2 * (2 : ℝ) ^ ((Hu * len - u * (δ - d_r) - b * logZ) * (k : ℝ))) :=
            hU_le.trans (mul_le_mul_of_nonneg_left hMinv (by norm_num))
        _ ≤ 4 * (2 : ℝ) ^ ((Hu * len - u * (δ - d_r) - b * logZ) * (k : ℝ)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (by norm_num : (103 / 100 : ℝ) * 2 ≤ 4) (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFne, Finset.card_empty, Nat.cast_zero]
      positivity
  have hFar_nat : FarCol.card ≤ ∑ ab ∈ P ×ˢ P,
      (FarCol.filter (fun p => p.1 % (5 * 2 ^ r) = ab.1 ∧ p.2 % (5 * 2 ^ r) = ab.2)).card :=
    (Finset.card_le_card hpart).trans Finset.card_biUnion_le
  calc (FarCol.card : ℝ)
      ≤ ∑ ab ∈ P ×ˢ P, ((FarCol.filter (fun p =>
          p.1 % (5 * 2 ^ r) = ab.1 ∧ p.2 % (5 * 2 ^ r) = ab.2)).card : ℝ) := by exact_mod_cast hFar_nat
    _ ≤ ∑ _ab ∈ P ×ˢ P, (4 * (2 : ℝ) ^ ((Hu * len - u * (δ - d_r) - b * logZ) * (k : ℝ))) :=
        Finset.sum_le_sum hfib_le
    _ = ((P.card : ℝ) ^ 2) * (4 * (2 : ℝ) ^ ((Hu * len - u * (δ - d_r) - b * logZ) * (k : ℝ))) := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul, sq]
    _ ≤ (4 * (2 : ℝ) ^ ((H * ρ - t * d_r) * (k : ℝ))) ^ 2 *
          (4 * (2 : ℝ) ^ ((Hu * len - u * (δ - d_r) - b * logZ) * (k : ℝ))) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hP_card 2) (by positivity)
    _ = 64 * (2 : ℝ) ^ ((2 * H * ρ - 2 * t * d_r + Hu * len - u * (δ - d_r) -
          b * logZ) * (k : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hcomb : (2 : ℝ) ^ ((H * ρ - t * d_r) * (k : ℝ) * (2 : ℕ)) *
            (2 : ℝ) ^ ((Hu * len - u * (δ - d_r) - b * logZ) * (k : ℝ)) =
            (2 : ℝ) ^ ((2 * H * ρ - 2 * t * d_r + Hu * len - u * (δ - d_r) -
              b * logZ) * (k : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; push_cast; ring
        calc (4 : ℝ) ^ 2 * (2 : ℝ) ^ ((H * ρ - t * d_r) * (k : ℝ) * (2 : ℕ)) *
              (4 * (2 : ℝ) ^ ((Hu * len - u * (δ - d_r) - b * logZ) * (k : ℝ)))
            = 64 * ((2 : ℝ) ^ ((H * ρ - t * d_r) * (k : ℝ) * (2 : ℕ)) *
              (2 : ℝ) ^ ((Hu * len - u * (δ - d_r) - b * logZ) * (k : ℝ))) := by ring
          _ = _ := by rw [hcomb]

/-- Close-word count bound via `independent_mismatch_mgf_bound` and `bellman_base_odds_bounds`. -/
private lemma shell_close_words_bound {k L Dsuf H_cut : ℕ} {i₁ j₁ : Fin 5} {ρ δ d_r b : ℝ}
    {CloseWords : Finset ((Fin L → Bool) × (Fin L → Bool))}
    (hk_pos : (0 : ℝ) < (k : ℝ)) (hb0 : 0 ≤ b) (hH_cut : H_cut = Nat.ceil (b * (k : ℝ)))
    (hL_le : (L : ℝ) ≤ (1 - ρ) * (k : ℝ)) (hL_ge : (1 - ρ) * (k : ℝ) - 1 < (L : ℝ))
    (hDsuf_pos : (0 : ℝ) < (Dsuf : ℝ))
    (hDsuf_rpow : (Dsuf : ℝ) / (2 : ℝ) ^ L = (2 : ℝ) ^ ((δ - d_r) * (k : ℝ)))
    (hCW : ∀ uv ∈ CloseWords, wordMult i₁ (wordOfFn uv.1) = Dsuf ∧
      wordMult j₁ (wordOfFn uv.2) = Dsuf ∧
      listHamming (wordOfFn uv.1) (wordOfFn uv.2) < H_cut) :
    (CloseWords.card : ℝ) ≤
      4 * (2 : ℝ) ^ (-Real.logb 2 (1 - ((1 - (19 / 100 : ℝ) ^ 2) / 2) * (1 - 973 / 1000))) *
        (973 / 1000 : ℝ)⁻¹ *
        (2 : ℝ) ^ ((2 * (1 - (517263295017 : ℝ) / 10 ^ 14) * (1 - ρ) - 2 * (122 / 1129) * (δ - d_r) -
          (-Real.logb 2 (1 - ((1 - (19 / 100 : ℝ) ^ 2) / 2) * (1 - 973 / 1000))) * (1 - ρ) +
          (-Real.logb 2 (973 / 1000 : ℝ)) * b) * (k : ℝ)) := by
  set H : ℝ := 1 - (517263295017 : ℝ) / 10 ^ 14
  set t : ℝ := 122 / 1129
  set len : ℝ := 1 - ρ
  change (L : ℝ) ≤ len * (k : ℝ) at hL_le
  change len * (k : ℝ) - 1 < (L : ℝ) at hL_ge
  set w : ℝ := 973 / 1000
  set μ : ℝ := (1 - (19 / 100 : ℝ) ^ 2) / 2
  set a_w : ℝ := -Real.logb 2 w
  set A_w : ℝ := -Real.logb 2 (1 - μ * (1 - w))
  have hH_pos : 0 < H := by dsimp [H]; norm_num
  have hw0 : 0 < w := by dsimp [w]; norm_num
  have hw1 : w < 1 := by dsimp [w]; norm_num
  have hAw_pos : 0 < A_w :=
    (by norm_num : (0 : ℝ) < (1889650 : ℝ) / 10 ^ 8).trans paired_product_log_bounds.2.2.2
  have haw_pos : 0 < a_w :=
    (by norm_num : (0 : ℝ) < (3948828 : ℝ) / 10 ^ 8).trans paired_product_log_bounds.2.1
  set M_cw : ℝ :=
    ((1 / 2 : ℝ) * (2 : ℝ) ^ (-H * (L : ℝ)) * ((Dsuf : ℝ) / (2 : ℝ) ^ L) ^ t) ^ 2 * w ^ H_cut
  have hMcw_pos : 0 < M_cw := by dsimp [M_cw]; positivity
  have hcw_term : ∀ uv ∈ CloseWords, M_cw ≤
      lawWordProb baseProb i₁ (wordOfFn uv.1) * lawWordProb baseProb j₁ (wordOfFn uv.2) *
        w ^ listHamming (wordOfFn uv.1) (wordOfFn uv.2) := by
    intro ⟨v₁, v₂⟩ huv
    have huvf := hCW (v₁, v₂) huv
    have hpw1 := perron_word_weight_lower (v := baseVecR) (t := t) (H := H)
      (vmin := 840367291052076529) (vmax := 1000000000000000000)
      baseVec_pos (by norm_num) baseVec_bounds base_row_le_two_rpow_H i₁ (wordOfFn v₁)
    have hpw2 := perron_word_weight_lower (v := baseVecR) (t := t) (H := H)
      (vmin := 840367291052076529) (vmax := 1000000000000000000)
      baseVec_pos (by norm_num) baseVec_bounds base_row_le_two_rpow_H j₁ (wordOfFn v₂)
    rw [wordOfFn_length, huvf.1] at hpw1
    rw [wordOfFn_length, huvf.2.1] at hpw2
    have hrat : (1 / 2 : ℝ) ≤ 840367291052076529 / 1000000000000000000 := by norm_num
    have hpw1_lo : (1 / 2 : ℝ) * (2 : ℝ) ^ (-H * (L : ℝ)) * ((Dsuf : ℝ) / (2 : ℝ) ^ L) ^ t ≤
        lawWordProb baseProb i₁ (wordOfFn v₁) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrat (by positivity))
        (by positivity)).trans hpw1
    have hpw2_lo : (1 / 2 : ℝ) * (2 : ℝ) ^ (-H * (L : ℝ)) * ((Dsuf : ℝ) / (2 : ℝ) ^ L) ^ t ≤
        lawWordProb baseProb j₁ (wordOfFn v₂) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrat (by positivity))
        (by positivity)).trans hpw2
    have hwpow : w ^ H_cut ≤ w ^ listHamming (wordOfFn v₁) (wordOfFn v₂) :=
      pow_le_pow_of_le_one hw0.le hw1.le huvf.2.2.le
    have hbase_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-H * (L : ℝ)) *
        ((Dsuf : ℝ) / (2 : ℝ) ^ L) ^ t := by positivity
    have hprod12 : ((1 / 2 : ℝ) * (2 : ℝ) ^ (-H * (L : ℝ)) * ((Dsuf : ℝ) / (2 : ℝ) ^ L) ^ t) ^ 2 ≤
        lawWordProb baseProb i₁ (wordOfFn v₁) * lawWordProb baseProb j₁ (wordOfFn v₂) := by
      rw [sq]; exact mul_le_mul hpw1_lo hpw2_lo hbase_nn (hbase_nn.trans hpw1_lo)
    exact mul_le_mul hprod12 hwpow (pow_nonneg hw0.le _) (le_trans (sq_nonneg _) hprod12)
  have hmgf_le : pairedMismatchMGF baseProb w L i₁ j₁ ≤ (1 - μ * (1 - w)) ^ L := by
    have h := independent_mismatch_mgf_bound (P := baseProb) (b := 19 / 100) (w := w)
      (fun ch a => (perron_prob_pos baseVec_pos _ ch a).le)
      (fun ch => perron_prob_sum_one baseVec_pos _ ch)
      (by norm_num)
      (fun ch => (bellman_base_odds_bounds ch).2.2.2.le)
      hw0.le hw1.le L i₁ j₁
    have heq : 1 - (1 - (19 / 100 : ℝ) ^ 2) / 2 + (1 - (19 / 100 : ℝ) ^ 2) / 2 * w =
        1 - μ * (1 - w) := by dsimp [μ]; ring
    rwa [heq] at h
  have hsum_le : (CloseWords.card : ℝ) * M_cw ≤ (1 - μ * (1 - w)) ^ L := by
    calc (CloseWords.card : ℝ) * M_cw = ∑ _uv ∈ CloseWords, M_cw := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ uv ∈ CloseWords, lawWordProb baseProb i₁ (wordOfFn uv.1) *
            lawWordProb baseProb j₁ (wordOfFn uv.2) *
            w ^ listHamming (wordOfFn uv.1) (wordOfFn uv.2) := Finset.sum_le_sum hcw_term
      _ ≤ ∑ uv ∈ (Finset.univ ×ˢ Finset.univ : Finset ((Fin L → Bool) × (Fin L → Bool))),
            lawWordProb baseProb i₁ (wordOfFn uv.1) *
            lawWordProb baseProb j₁ (wordOfFn uv.2) *
            w ^ listHamming (wordOfFn uv.1) (wordOfFn uv.2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
            (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
          intro uv _ _
          have hl : ∀ (ch' : Fin 5) (l : List Bool), 0 ≤ lawWordProb baseProb ch' l := by
            intro ch' l; induction l generalizing ch' with
            | nil => simp [lawWordProb]
            | cons b' bs ihl =>
                dsimp only [lawWordProb]
                exact mul_nonneg (perron_prob_pos baseVec_pos _ _ _).le (ihl _)
          exact mul_nonneg (mul_nonneg (hl _ _) (hl _ _)) (pow_nonneg hw0.le _)
      _ = pairedMismatchMGF baseProb w L i₁ j₁ := by
          rw [Finset.sum_product]; exact sum_pairedMismatchMGF_eq baseProb w L i₁ j₁
      _ ≤ (1 - μ * (1 - w)) ^ L := hmgf_le
  have hle_inv : (CloseWords.card : ℝ) ≤ (1 - μ * (1 - w)) ^ L * M_cw⁻¹ := by
    have := mul_le_mul_of_nonneg_right hsum_le (inv_nonneg.mpr hMcw_pos.le)
    rw [mul_assoc, mul_inv_cancel₀ hMcw_pos.ne', mul_one] at this
    exact this
  have h1mu_pos : 0 < 1 - μ * (1 - w) := by dsimp [μ, w]; norm_num
  have h1mu_pow : (1 - μ * (1 - w)) ^ L ≤ (2 : ℝ) ^ A_w * (2 : ℝ) ^ (-A_w * len * (k : ℝ)) := by
    have hbase : 1 - μ * (1 - w) = (2 : ℝ) ^ (-A_w) := by
      dsimp [A_w]; rw [neg_neg, Real.rpow_logb (by norm_num) (by norm_num) h1mu_pos]
    rw [hbase, ← Real.rpow_natCast _ L, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h1 := mul_le_mul_of_nonneg_left hL_ge.le hAw_pos.le
    have hl : -A_w * (L : ℝ) = -(A_w * (L : ℝ)) := by ring
    have hr : A_w + -A_w * len * (k : ℝ) = -(A_w * (len * (k : ℝ) - 1)) := by ring
    linarith only [h1, hl, hr]
  have hw_inv : (w ^ H_cut)⁻¹ ≤ w⁻¹ * (2 : ℝ) ^ (a_w * b * (k : ℝ)) := by
    have hHlt : (H_cut : ℝ) ≤ b * (k : ℝ) + 1 := by
      rw [hH_cut]; exact (Nat.ceil_lt_add_one (mul_nonneg hb0 hk_pos.le)).le
    have hw2 : w = (2 : ℝ) ^ (-a_w) := by
      dsimp [a_w]; rw [neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hw0]
    have hlb : w * (2 : ℝ) ^ (-a_w * b * (k : ℝ)) ≤ w ^ H_cut := by
      rw [← Real.rpow_natCast w H_cut]
      conv_lhs => rw [hw2]
      conv_rhs => rw [hw2]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h1 := mul_le_mul_of_nonneg_left hHlt haw_pos.le
      have hl : -a_w + -a_w * b * (k : ℝ) = -(a_w * (b * (k : ℝ) + 1)) := by ring
      have hr : -a_w * (H_cut : ℝ) = -(a_w * (H_cut : ℝ)) := by ring
      linarith only [h1, hl, hr]
    have heq : (2 : ℝ) ^ (-a_w * b * (k : ℝ)) = ((2 : ℝ) ^ (a_w * b * (k : ℝ)))⁻¹ := by
      rw [show -a_w * b * (k : ℝ) = -(a_w * b * (k : ℝ)) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have hinv' : (w ^ H_cut)⁻¹ ≤ w⁻¹ * ((2 : ℝ) ^ (-a_w * b * (k : ℝ)))⁻¹ := by
      have := inv_anti₀ (by positivity) hlb
      rwa [mul_inv] at this
    rwa [heq, inv_inv] at hinv'
  have hbase_inv :
      (((1 / 2 : ℝ) * (2 : ℝ) ^ (-H * (L : ℝ)) * ((Dsuf : ℝ) / (2 : ℝ) ^ L) ^ t) ^ 2)⁻¹ ≤
        4 * (2 : ℝ) ^ ((2 * H * len - 2 * t * (δ - d_r)) * (k : ℝ)) := by
    rw [← inv_pow, mul_inv, mul_inv, neg_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv,
      hDsuf_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have h2L : (2 : ℝ) ^ (H * (L : ℝ)) ≤ (2 : ℝ) ^ (H * len * (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((mul_le_mul_of_nonneg_left hL_le hH_pos.le).trans_eq (by ring))
    have h12 : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rw [h12]
    have h1 : 2 * (2 : ℝ) ^ (H * (L : ℝ)) * (2 : ℝ) ^ (-((δ - d_r) * (k : ℝ) * t)) ≤
        2 * (2 : ℝ) ^ ((H * len - t * (δ - d_r)) * (k : ℝ)) := by
      have hcomb : (2 : ℝ) ^ (H * len * (k : ℝ)) * (2 : ℝ) ^ (-((δ - d_r) * (k : ℝ) * t)) =
          (2 : ℝ) ^ ((H * len - t * (δ - d_r)) * (k : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      rw [← hcomb]
      have hmul : 2 * (2 : ℝ) ^ (H * (L : ℝ)) * (2 : ℝ) ^ (-((δ - d_r) * (k : ℝ) * t)) ≤
          2 * (2 : ℝ) ^ (H * len * (k : ℝ)) * (2 : ℝ) ^ (-((δ - d_r) * (k : ℝ) * t)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2L (by norm_num : (0 : ℝ) ≤ 2)) (by positivity)
      exact hmul.trans_eq (mul_assoc _ _ _)
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    have hrhs : (2 * (2 : ℝ) ^ ((H * len - t * (δ - d_r)) * (k : ℝ))) ^ 2 =
        4 * (2 : ℝ) ^ ((2 * H * len - 2 * t * (δ - d_r)) * (k : ℝ)) := by
      rw [mul_pow, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num,
        ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2; push_cast; ring
    rwa [hrhs] at hsq
  have hMcw_inv : M_cw⁻¹ ≤ 4 * w⁻¹ *
      (2 : ℝ) ^ ((2 * H * len - 2 * t * (δ - d_r) + a_w * b) * (k : ℝ)) := by
    dsimp [M_cw]; rw [mul_inv]
    have hm := mul_le_mul hbase_inv hw_inv (by positivity) (by positivity)
    have hcomb : (2 : ℝ) ^ ((2 * H * len - 2 * t * (δ - d_r)) * (k : ℝ)) *
        (2 : ℝ) ^ (a_w * b * (k : ℝ)) =
        (2 : ℝ) ^ ((2 * H * len - 2 * t * (δ - d_r) + a_w * b) * (k : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    calc _ ≤ (4 * (2 : ℝ) ^ ((2 * H * len - 2 * t * (δ - d_r)) * (k : ℝ))) *
          (w⁻¹ * (2 : ℝ) ^ (a_w * b * (k : ℝ))) := hm
      _ = 4 * w⁻¹ * ((2 : ℝ) ^ ((2 * H * len - 2 * t * (δ - d_r)) * (k : ℝ)) *
          (2 : ℝ) ^ (a_w * b * (k : ℝ))) := by ring
      _ = _ := by rw [hcomb]
  have hfin := hle_inv.trans (mul_le_mul h1mu_pow hMcw_inv (by positivity) (by positivity))
  have hcomb2 : (2 : ℝ) ^ (-A_w * len * (k : ℝ)) *
      (2 : ℝ) ^ ((2 * H * len - 2 * t * (δ - d_r) + a_w * b) * (k : ℝ)) =
      (2 : ℝ) ^ ((2 * H * len - 2 * t * (δ - d_r) - A_w * len + a_w * b) * (k : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  calc (CloseWords.card : ℝ)
      ≤ ((2 : ℝ) ^ A_w * (2 : ℝ) ^ (-A_w * len * (k : ℝ))) *
        (4 * w⁻¹ * (2 : ℝ) ^ ((2 * H * len - 2 * t * (δ - d_r) + a_w * b) * (k : ℝ))) := hfin
    _ = 4 * (2 : ℝ) ^ A_w * w⁻¹ * ((2 : ℝ) ^ (-A_w * len * (k : ℝ)) *
        (2 : ℝ) ^ ((2 * H * len - 2 * t * (δ - d_r) + a_w * b) * (k : ℝ))) := by ring
    _ = _ := by rw [hcomb2]

/-- Close-pair per-word-pair fiber bound via soft intermediate lifts and source-interval recovery. -/
private lemma shell_close_word_fiber_bound {c k r L Dr Dsuf a₁ : ℕ} {j₁ : Fin 5}
    {v₁ v₂ : Fin L → Bool} {ρ d_r : ℝ} {Guv : Finset (ℕ × ℕ)}
    (hc : c % 10 = 1) (hk1 : 1 ≤ k) (hrL : r + L = k)
    (hDr_pos : (0 : ℝ) < (Dr : ℝ)) (hDsuf_odd : Dsuf % 2 = 1)
    (hDr_rpow : (Dr : ℝ) / (2 : ℝ) ^ r = (2 : ℝ) ^ (d_r * (k : ℝ)))
    (hρ_pos : 0 < ρ) (hr_lt : (r : ℝ) < ρ * (k : ℝ) + 1) (hL_ge : (1 - ρ) * (k : ℝ) - 1 < (L : ℝ))
    (hck_le_2k : (c : ℝ) * (k : ℝ) * (2 : ℝ) ^ ((1 / 10 ^ 9 : ℝ) * (k : ℝ)) ≤ (2 : ℝ) ^ k)
    (hGuv : ∀ p ∈ Guv, p.1 ∈ shellSurvivorsC c k ∧ p.2 ∈ shellSurvivorsC c k ∧
      p.1 % (5 * 2 ^ r) = a₁ ∧ chartOf ((Tc c)^[r] p.2) = j₁ ∧
      decMultC c r p.2 = Dr ∧ decMultC c L ((Tc c)^[r] p.2) = Dsuf ∧
      decParityWordC c L ((Tc c)^[r] p.1) = v₁ ∧ decParityWordC c L ((Tc c)^[r] p.2) = v₂ ∧
      (Tc c)^[k] p.1 % (5 * 2 ^ (k / 2)) = (Tc c)^[k] p.2 % (5 * 2 ^ (k / 2))) :
    (Guv.card : ℝ) ≤
      ((4 * (2 + (c : ℝ)) + 1) * ((c : ℝ) * 2 + 1)) * (k : ℝ) *
        (2 : ℝ) ^ ((max 0 (ρ + d_r - 1 / 2) + (1 / 10 ^ 9) * ρ) * (k : ℝ)) := by
  set m : ℕ := k / 2
  set β : ℝ := 1 / 2
  set ε : ℝ := 1 / 10 ^ 9
  change (c : ℝ) * (k : ℝ) * (2 : ℝ) ^ (ε * (k : ℝ)) ≤ (2 : ℝ) ^ k at hck_le_2k
  have hc_ge1 : 1 ≤ c := by omega
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hε_pos : 0 < ε := by dsimp [ε]; norm_num
  have hr_le_k : r ≤ k := by omega
  have hm_ge : β * (k : ℝ) - 1 ≤ (m : ℝ) := by
    have h2 : k < 2 * (m + 1) := by dsimp [m]; omega
    have h2r : (k : ℝ) < 2 * ((m : ℝ) + 1) := by exact_mod_cast h2
    dsimp [β]; linarith only [h2r]
  by_cases hGne : Guv.Nonempty
  · obtain ⟨⟨n₀, n₀'⟩, h0⟩ := hGne
    have h0m := hGuv (n₀, n₀') h0
    have hn_uniq : ∀ p ∈ Guv, p.1 = n₀ := by
      intro ⟨n, n'⟩ hp
      have hpm := hGuv (n, n') hp
      have hm_eq : n % (5 * 2 ^ r) = n₀ % (5 * 2 ^ r) := hpm.2.2.1.trans h0m.2.2.1.symm
      have hv1_eq : decParityWordC c L ((Tc c)^[r] n) = decParityWordC c L ((Tc c)^[r] n₀) :=
        hpm.2.2.2.2.2.2.1.trans h0m.2.2.2.2.2.2.1.symm
      have hch_eq : chartOf n = chartOf n₀ := by
        have h5a : n % (5 * 2 ^ r) % 5 = n % 5 := Nat.mod_mod_of_dvd n ⟨2 ^ r, by ring⟩
        have h5b : n₀ % (5 * 2 ^ r) % 5 = n₀ % 5 := Nat.mod_mod_of_dvd n₀ ⟨2 ^ r, by ring⟩
        ext; unfold chartOf; dsimp only; rw [← h5a, ← h5b, hm_eq]
      have hpref_w : decParityWordC c r n = decParityWordC c r n₀ := by
        have h1 := (iterate_Tc_add_five_mul_two_pow hc r (n % (5 * 2 ^ r)) (n / (5 * 2 ^ r))).2
        have h2 := (iterate_Tc_add_five_mul_two_pow hc r (n₀ % (5 * 2 ^ r)) (n₀ / (5 * 2 ^ r))).2
        funext j
        have hj1 := h1 j; rw [Nat.mod_add_div] at hj1
        have hj2 := h2 j; rw [Nat.mod_add_div] at hj2
        change decStepParity ((Tc c)^[j.val] n) = decStepParity ((Tc c)^[j.val] n₀)
        rw [hj1, hj2, hm_eq]
      have hk_w : decParityWordC c k n = decParityWordC c k n₀ := by
        funext j
        by_cases hjr : j.val < r
        · exact congrFun hpref_w ⟨j.val, hjr⟩
        · have hjL : j.val - r < L := by omega
          have h := congrFun hv1_eq ⟨j.val - r, hjL⟩
          simp only [decParityWordC, ← Function.iterate_add_apply] at h ⊢
          have : j.val - r + r = j.val := by omega
          rwa [this] at h
      have hmodk := Tc_mod_five_two_pow_eq hc hch_eq hk_w
      have hlt1 : n < 5 * 2 ^ k := by have := (mem_shellSurvivorsC hpm.1).2.1; rw [pow_succ] at this; omega
      have hlt2 : n₀ < 5 * 2 ^ k := by have := (mem_shellSurvivorsC h0m.1).2.1; rw [pow_succ] at this; omega
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmodk
      exact hmodk
    set U_y : ℕ := Nat.floor ((2 + (c : ℝ)) * (2 : ℝ) ^ ((1 + d_r) * (k : ℝ)))
    set B_suf : ℕ := decOffsetC c L ((Tc c)^[r] n₀')
    set Yset : Finset ℕ := (Finset.range (U_y + 1)).filter
      (fun y => (Dsuf * y + c * B_suf) % 2 ^ (L + m) = (2 ^ L * (Tc c)^[k] n₀) % 2 ^ (L + m))
    have hY_card : (Yset.card : ℝ) ≤
        (4 * (2 + (c : ℝ)) + 1) * (2 : ℝ) ^ (max 0 (ρ + d_r - β) * (k : ℝ)) := by
      have hnat := Tc_close_pair_intermediate_card_le hDsuf_odd (c * B_suf) L m U_y
        (2 ^ L * (Tc c)^[k] n₀)
      have hdiv_r : ((U_y / 2 ^ (L + m) : ℕ) : ℝ) ≤ (U_y : ℝ) / (2 : ℝ) ^ (L + m) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self U_y (2 ^ (L + m))
      have hUy_le : (U_y : ℝ) ≤ (2 + (c : ℝ)) * (2 : ℝ) ^ ((1 + d_r) * (k : ℝ)) :=
        Nat.floor_le (by positivity)
      have h2Lm_ge : (2 : ℝ) ^ ((1 - ρ + β) * (k : ℝ)) / 4 ≤ (2 : ℝ) ^ (L + m) := by
        have hexp : (1 - ρ + β) * (k : ℝ) - 2 ≤ ((L + m : ℕ) : ℝ) := by
          push_cast
          have hadd : (1 - ρ + β) * (k : ℝ) = (1 - ρ) * (k : ℝ) + β * (k : ℝ) := by ring
          linarith only [hL_ge, hm_ge, hadd]
        have h1 : (2 : ℝ) ^ ((1 - ρ + β) * (k : ℝ) - 2) ≤ (2 : ℝ) ^ (L + m) := by
          rw [← Real.rpow_natCast (2 : ℝ) (L + m)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        have h2 : (2 : ℝ) ^ ((1 - ρ + β) * (k : ℝ) - 2) = (2 : ℝ) ^ ((1 - ρ + β) * (k : ℝ)) / 4 := by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
        rwa [h2] at h1
      have hquot : (U_y : ℝ) / (2 : ℝ) ^ (L + m) ≤
          4 * (2 + (c : ℝ)) * (2 : ℝ) ^ ((ρ + d_r - β) * (k : ℝ)) := by
        have h1 := div_le_div₀ (by positivity) hUy_le (by positivity) h2Lm_ge
        have h2 : (2 + (c : ℝ)) * (2 : ℝ) ^ ((1 + d_r) * (k : ℝ)) /
            ((2 : ℝ) ^ ((1 - ρ + β) * (k : ℝ)) / 4) =
            4 * (2 + (c : ℝ)) * (2 : ℝ) ^ ((ρ + d_r - β) * (k : ℝ)) := by
          rw [div_div_eq_mul_div]
          have hc2 : (2 : ℝ) ^ ((1 + d_r) * (k : ℝ)) / (2 : ℝ) ^ ((1 - ρ + β) * (k : ℝ)) =
              (2 : ℝ) ^ ((ρ + d_r - β) * (k : ℝ)) := by
            rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
          calc (2 + (c : ℝ)) * (2 : ℝ) ^ ((1 + d_r) * (k : ℝ)) * 4 /
                (2 : ℝ) ^ ((1 - ρ + β) * (k : ℝ))
              = 4 * (2 + (c : ℝ)) * ((2 : ℝ) ^ ((1 + d_r) * (k : ℝ)) /
                  (2 : ℝ) ^ ((1 - ρ + β) * (k : ℝ))) := by ring
            _ = _ := by rw [hc2]
        exact h1.trans_eq h2
      have hmax1 : (2 : ℝ) ^ ((ρ + d_r - β) * (k : ℝ)) ≤
          (2 : ℝ) ^ (max 0 (ρ + d_r - β) * (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hk_pos.le)
      have hmax0 : (1 : ℝ) ≤ (2 : ℝ) ^ (max 0 (ρ + d_r - β) * (k : ℝ)) := by
        rw [← Real.rpow_zero (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_nonneg (le_max_left _ _) hk_pos.le)
      have hcast : (Yset.card : ℝ) ≤ ((U_y / 2 ^ (L + m) : ℕ) : ℝ) + 1 := by
        have : (Yset.card : ℝ) ≤ ((U_y / 2 ^ (L + m) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at this; exact this
      have h4 : 4 * (2 + (c : ℝ)) * (2 : ℝ) ^ ((ρ + d_r - β) * (k : ℝ)) ≤
          4 * (2 + (c : ℝ)) * (2 : ℝ) ^ (max 0 (ρ + d_r - β) * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hmax1 (by positivity)
      calc (Yset.card : ℝ)
          ≤ ((U_y / 2 ^ (L + m) : ℕ) : ℝ) + 1 := hcast
        _ ≤ (U_y : ℝ) / (2 : ℝ) ^ (L + m) + 1 := add_le_add hdiv_r le_rfl
        _ ≤ 4 * (2 + (c : ℝ)) * (2 : ℝ) ^ ((ρ + d_r - β) * (k : ℝ)) + 1 :=
            add_le_add hquot le_rfl
        _ ≤ 4 * (2 + (c : ℝ)) * (2 : ℝ) ^ (max 0 (ρ + d_r - β) * (k : ℝ)) +
              (2 : ℝ) ^ (max 0 (ρ + d_r - β) * (k : ℝ)) := add_le_add h4 hmax0
        _ = (4 * (2 + (c : ℝ)) + 1) * (2 : ℝ) ^ (max 0 (ρ + d_r - β) * (k : ℝ)) := by ring
    have hGuv_cov : Guv ⊆ Yset.biUnion (fun y => Guv.filter (fun p => (Tc c)^[r] p.2 = y)) := by
      intro ⟨n, n'⟩ hp
      have hpm := hGuv (n, n') hp
      have hn_eq0 : n = n₀ := hn_uniq (n, n') hp
      have hy_le_Uy : (Tc c)^[r] n' ≤ U_y := by
        apply Nat.le_floor
        have haff := two_pow_mul_iterate_Tc hc r n'
        rw [hpm.2.2.2.2.1] at haff
        have haff_r : (2 : ℝ) ^ r * ((Tc c)^[r] n' : ℝ) =
            (Dr : ℝ) * (n' : ℝ) + (c : ℝ) * (decOffsetC c r n' : ℝ) := by exact_mod_cast haff
        have hBr : (decOffsetC c r n' : ℝ) / (Dr : ℝ) ≤ (r : ℝ) * (2 : ℝ) ^ (ε * (r : ℝ)) := by
          rw [← hpm.2.2.2.2.1]
          exact Tc_intercept_bound_of_mult_floor hε_pos
            (fun j hj => (mem_shellSurvivorsC hpm.2.1).2.2 j (by omega))
        have hBr_k : (c : ℝ) * ((decOffsetC c r n' : ℝ) / (Dr : ℝ)) ≤ (c : ℝ) * (2 : ℝ) ^ k := by
          have h1 : (r : ℝ) * (2 : ℝ) ^ (ε * (r : ℝ)) ≤ (k : ℝ) * (2 : ℝ) ^ (ε * (k : ℝ)) :=
            mul_le_mul (by exact_mod_cast hr_le_k)
              (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (mul_le_mul_of_nonneg_left (by exact_mod_cast hr_le_k) hε_pos.le))
              (by positivity) hk_pos.le
          have h2 : (c : ℝ) * ((r : ℝ) * (2 : ℝ) ^ (ε * (r : ℝ))) ≤ (2 : ℝ) ^ k := by
            have := mul_le_mul_of_nonneg_left h1 hc_pos.le
            rw [← mul_assoc (c : ℝ) (k : ℝ)] at this
            exact this.trans hck_le_2k
          have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_ge1
          have h3 : (c : ℝ) * ((decOffsetC c r n' : ℝ) / (Dr : ℝ)) ≤ (2 : ℝ) ^ k :=
            (mul_le_mul_of_nonneg_left hBr hc_pos.le).trans h2
          exact h3.trans (le_mul_of_one_le_left (by positivity) hc1)
        have hn'_lt : (n' : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
          have := (mem_shellSurvivorsC hpm.2.1).2.1; rw [pow_succ'] at this
          exact (by exact_mod_cast this : (n' : ℝ) < 2 * (2 : ℝ) ^ k).le
        have hy_eq : ((Tc c)^[r] n' : ℝ) =
            ((Dr : ℝ) / (2 : ℝ) ^ r) * ((n' : ℝ) + (c : ℝ) * ((decOffsetC c r n' : ℝ) / (Dr : ℝ))) := by
          have h2r_ne : (2 : ℝ) ^ r ≠ 0 := by positivity
          apply mul_left_cancel₀ h2r_ne
          calc (2 : ℝ) ^ r * ((Tc c)^[r] n' : ℝ)
              = (Dr : ℝ) * (n' : ℝ) + (c : ℝ) * (decOffsetC c r n' : ℝ) := haff_r
            _ = (Dr : ℝ) * ((n' : ℝ) + (c : ℝ) * ((decOffsetC c r n' : ℝ) / (Dr : ℝ))) := by
                  rw [mul_add (Dr : ℝ), mul_left_comm (Dr : ℝ), mul_div_cancel₀ _ hDr_pos.ne']
            _ = (2 : ℝ) ^ r * (((Dr : ℝ) / (2 : ℝ) ^ r) *
                  ((n' : ℝ) + (c : ℝ) * ((decOffsetC c r n' : ℝ) / (Dr : ℝ)))) := by
                  rw [← mul_assoc, mul_div_cancel₀ _ h2r_ne]
        rw [hy_eq, hDr_rpow]
        have hsum_le : (n' : ℝ) + (c : ℝ) * ((decOffsetC c r n' : ℝ) / (Dr : ℝ)) ≤
            (2 + (c : ℝ)) * (2 : ℝ) ^ k := by
          rw [add_mul]; exact add_le_add hn'_lt hBr_k
        have hcomb : (2 : ℝ) ^ (d_r * (k : ℝ)) * (2 : ℝ) ^ k = (2 : ℝ) ^ ((1 + d_r) * (k : ℝ)) := by
          rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
        calc (2 : ℝ) ^ (d_r * (k : ℝ)) * ((n' : ℝ) + (c : ℝ) * ((decOffsetC c r n' : ℝ) / (Dr : ℝ)))
            ≤ (2 : ℝ) ^ (d_r * (k : ℝ)) * ((2 + (c : ℝ)) * (2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = (2 + (c : ℝ)) * ((2 : ℝ) ^ (d_r * (k : ℝ)) * (2 : ℝ) ^ k) := by ring
          _ = (2 + (c : ℝ)) * (2 : ℝ) ^ ((1 + d_r) * (k : ℝ)) := by rw [hcomb]
      have hBsuf_eq : decOffsetC c L ((Tc c)^[r] n') = B_suf :=
        decOffsetC_eq_of_chart_word hc (hpm.2.2.2.1.trans h0m.2.2.2.1.symm)
          (hpm.2.2.2.2.2.2.2.1.trans h0m.2.2.2.2.2.2.2.1.symm)
      have hmod_y : (Dsuf * (Tc c)^[r] n' + c * B_suf) % 2 ^ (L + m) =
          (2 ^ L * (Tc c)^[k] n₀) % 2 ^ (L + m) := by
        have haff := two_pow_mul_iterate_Tc hc L ((Tc c)^[r] n')
        rw [← Function.iterate_add_apply, Nat.add_comm L r, hrL, hpm.2.2.2.2.2.1, hBsuf_eq] at haff
        have hfm : (Tc c)^[k] n' % (2 ^ m) = (Tc c)^[k] n₀ % (2 ^ m) := by
          have h1 := hpm.2.2.2.2.2.2.2.2
          rw [hn_eq0] at h1
          exact (mod_two_pow_eq_of_mod_five_mul h1).symm
        rw [← haff, pow_add, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hfm]
      refine Finset.mem_biUnion.mpr ⟨(Tc c)^[r] n', ?_, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hy_le_Uy), hmod_y⟩
    have hy_fib : ∀ y ∈ Yset,
        ((Guv.filter (fun p => (Tc c)^[r] p.2 = y)).card : ℝ) ≤
          ((c : ℝ) * 2 + 1) * (k : ℝ) * (2 : ℝ) ^ (ε * ρ * (k : ℝ)) := by
      intro y _
      set Fy := Guv.filter (fun p => (Tc c)^[r] p.2 = y)
      by_cases hFyne : Fy.Nonempty
      · set S2 := Fy.image Prod.snd
        have hFy_eq_S2 : Fy.card = S2.card := by
          symm; apply Finset.card_image_of_injOn
          intro p₁ h1 p₂ h2 h2eq
          exact Prod.ext ((hn_uniq p₁ (Finset.mem_filter.mp h1).1).trans
            (hn_uniq p₂ (Finset.mem_filter.mp h2).1).symm) h2eq
        have hS2ne : S2.Nonempty := hFyne.image Prod.snd
        set lo := S2.min' hS2ne
        set hi := S2.max' hS2ne
        have hlo_mem : lo ∈ S2 := Finset.min'_mem S2 hS2ne
        have hhi_mem : hi ∈ S2 := Finset.max'_mem S2 hS2ne
        rcases Finset.mem_image.mp hlo_mem with ⟨p_lo, hp_lo, hlo_eq⟩
        rcases Finset.mem_image.mp hhi_mem with ⟨p_hi, hp_hi, hhi_eq⟩
        have hlo_y : (Tc c)^[r] lo = y := by rw [← hlo_eq]; exact (Finset.mem_filter.mp hp_lo).2
        have hhi_y : (Tc c)^[r] hi = y := by rw [← hhi_eq]; exact (Finset.mem_filter.mp hp_hi).2
        have hlo_m := hGuv p_lo (Finset.mem_filter.mp hp_lo).1
        have hhi_m := hGuv p_hi (Finset.mem_filter.mp hp_hi).1
        have hloSk : lo ∈ shellSurvivorsC c k := hlo_eq ▸ hlo_m.2.1
        have hloDr : decMultC c r lo = Dr := hlo_eq ▸ hlo_m.2.2.2.2.1
        have hhiDr : decMultC c r hi = Dr := hhi_eq ▸ hhi_m.2.2.2.2.1
        have haff_lo : (2 : ℝ) ^ r * (y : ℝ) =
            (Dr : ℝ) * (lo : ℝ) + (c : ℝ) * (decOffsetC c r lo : ℝ) := by
          have := two_pow_mul_iterate_Tc hc r lo
          rw [hlo_y, hloDr] at this; exact_mod_cast this
        have haff_hi : (2 : ℝ) ^ r * (y : ℝ) =
            (Dr : ℝ) * (hi : ℝ) + (c : ℝ) * (decOffsetC c r hi : ℝ) := by
          have := two_pow_mul_iterate_Tc hc r hi
          rw [hhi_y, hhiDr] at this; exact_mod_cast this
        have hdiff : (hi : ℝ) - (lo : ℝ) ≤ (c : ℝ) * (r : ℝ) * (2 : ℝ) ^ (ε * (r : ℝ)) := by
          have heq : (hi : ℝ) - (lo : ℝ) =
              (c : ℝ) * ((decOffsetC c r lo : ℝ) / (Dr : ℝ)) -
              (c : ℝ) * ((decOffsetC c r hi : ℝ) / (Dr : ℝ)) := by
            apply mul_left_cancel₀ hDr_pos.ne'
            calc (Dr : ℝ) * ((hi : ℝ) - (lo : ℝ))
                = (Dr : ℝ) * (hi : ℝ) - (Dr : ℝ) * (lo : ℝ) := mul_sub _ _ _
              _ = (c : ℝ) * (decOffsetC c r lo : ℝ) - (c : ℝ) * (decOffsetC c r hi : ℝ) := by
                    linarith only [haff_lo, haff_hi]
              _ = (Dr : ℝ) * ((c : ℝ) * ((decOffsetC c r lo : ℝ) / (Dr : ℝ)) -
                    (c : ℝ) * ((decOffsetC c r hi : ℝ) / (Dr : ℝ))) := by
                    rw [mul_sub (Dr : ℝ), mul_left_comm (Dr : ℝ), mul_div_cancel₀ _ hDr_pos.ne',
                      mul_left_comm (Dr : ℝ), mul_div_cancel₀ _ hDr_pos.ne']
          have hBlo : (decOffsetC c r lo : ℝ) / (Dr : ℝ) ≤ (r : ℝ) * (2 : ℝ) ^ (ε * (r : ℝ)) := by
            rw [← hloDr]
            exact Tc_intercept_bound_of_mult_floor hε_pos
              (fun j hj => (mem_shellSurvivorsC hloSk).2.2 j (by omega))
          have hBhi0 : 0 ≤ (c : ℝ) * ((decOffsetC c r hi : ℝ) / (Dr : ℝ)) := by positivity
          calc (hi : ℝ) - (lo : ℝ)
              = (c : ℝ) * ((decOffsetC c r lo : ℝ) / (Dr : ℝ)) -
                  (c : ℝ) * ((decOffsetC c r hi : ℝ) / (Dr : ℝ)) := heq
            _ ≤ (c : ℝ) * ((decOffsetC c r lo : ℝ) / (Dr : ℝ)) := sub_le_self _ hBhi0
            _ ≤ (c : ℝ) * ((r : ℝ) * (2 : ℝ) ^ (ε * (r : ℝ))) := mul_le_mul_of_nonneg_left hBlo hc_pos.le
            _ = (c : ℝ) * (r : ℝ) * (2 : ℝ) ^ (ε * (r : ℝ)) := (mul_assoc _ _ _).symm
        have hle_lh : lo ≤ hi := Finset.min'_le S2 hi hhi_mem
        have hcard_S2 : S2.card ≤ hi - lo + 1 := by
          calc S2.card ≤ (Finset.Icc lo hi).card :=
                Finset.card_le_card (fun z hz =>
                  Finset.mem_Icc.mpr ⟨Finset.min'_le S2 z hz, Finset.le_max' S2 z hz⟩)
            _ = hi + 1 - lo := Nat.card_Icc lo hi
            _ = hi - lo + 1 := by omega
        have hcast : (Fy.card : ℝ) ≤ (hi : ℝ) - (lo : ℝ) + 1 := by
          rw [hFy_eq_S2]
          have : ((hi - lo + 1 : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
            rw [Nat.cast_add, Nat.cast_sub hle_lh, Nat.cast_one]
          rw [← this]; exact_mod_cast hcard_S2
        have h2er : (2 : ℝ) ^ (ε * (r : ℝ)) ≤ 2 * (2 : ℝ) ^ (ε * ρ * (k : ℝ)) := by
          have h2e_le : (2 : ℝ) ^ ε ≤ 2 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by dsimp [ε]; norm_num : ε ≤ (1 : ℝ))).trans_eq (Real.rpow_one 2)
          calc (2 : ℝ) ^ (ε * (r : ℝ)) ≤ (2 : ℝ) ^ (ε * (ρ * (k : ℝ) + 1)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  (mul_le_mul_of_nonneg_left hr_lt.le hε_pos.le)
            _ = (2 : ℝ) ^ ε * (2 : ℝ) ^ (ε * ρ * (k : ℝ)) := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
            _ ≤ 2 * (2 : ℝ) ^ (ε * ρ * (k : ℝ)) :=
                mul_le_mul_of_nonneg_right h2e_le (Real.rpow_nonneg (by norm_num) _)
        have hr_le_kr : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr_le_k
        have h1_le : (1 : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ (ε * ρ * (k : ℝ)) := by
          have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ε * ρ * (k : ℝ)) := by
            rw [← Real.rpow_zero (2 : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity)
          calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
            _ ≤ (k : ℝ) * (2 : ℝ) ^ (ε * ρ * (k : ℝ)) :=
                mul_le_mul hk1r h2ge1 zero_le_one hk_pos.le
        have hcr : (c : ℝ) * (r : ℝ) * (2 : ℝ) ^ (ε * (r : ℝ)) ≤
            (c : ℝ) * 2 * (k : ℝ) * (2 : ℝ) ^ (ε * ρ * (k : ℝ)) := by
          have h1 := mul_le_mul hr_le_kr h2er (by positivity) hk_pos.le
          have h2 := mul_le_mul_of_nonneg_left h1 hc_pos.le
          have hl : (c : ℝ) * ((r : ℝ) * (2 : ℝ) ^ (ε * (r : ℝ))) =
              (c : ℝ) * (r : ℝ) * (2 : ℝ) ^ (ε * (r : ℝ)) := by ring
          have hr : (c : ℝ) * ((k : ℝ) * (2 * (2 : ℝ) ^ (ε * ρ * (k : ℝ)))) =
              (c : ℝ) * 2 * (k : ℝ) * (2 : ℝ) ^ (ε * ρ * (k : ℝ)) := by ring
          rwa [hl, hr] at h2
        have hdist : ((c : ℝ) * 2 + 1) * (k : ℝ) * (2 : ℝ) ^ (ε * ρ * (k : ℝ)) =
            (c : ℝ) * 2 * (k : ℝ) * (2 : ℝ) ^ (ε * ρ * (k : ℝ)) +
              (k : ℝ) * (2 : ℝ) ^ (ε * ρ * (k : ℝ)) := by ring
        linarith only [hcast, hdiff, hcr, h1_le, hdist]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hFyne, Finset.card_empty, Nat.cast_zero]
        positivity
    have hGuv_nat : Guv.card ≤ ∑ y ∈ Yset, (Guv.filter (fun p => (Tc c)^[r] p.2 = y)).card :=
      (Finset.card_le_card hGuv_cov).trans Finset.card_biUnion_le
    calc (Guv.card : ℝ)
        ≤ ∑ y ∈ Yset, ((Guv.filter (fun p => (Tc c)^[r] p.2 = y)).card : ℝ) := by exact_mod_cast hGuv_nat
      _ ≤ ∑ _y ∈ Yset, (((c : ℝ) * 2 + 1) * (k : ℝ) * (2 : ℝ) ^ (ε * ρ * (k : ℝ))) := Finset.sum_le_sum hy_fib
      _ = (Yset.card : ℝ) * (((c : ℝ) * 2 + 1) * (k : ℝ) * (2 : ℝ) ^ (ε * ρ * (k : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((4 * (2 + (c : ℝ)) + 1) * (2 : ℝ) ^ (max 0 (ρ + d_r - β) * (k : ℝ))) *
            (((c : ℝ) * 2 + 1) * (k : ℝ) * (2 : ℝ) ^ (ε * ρ * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hY_card (by positivity)
      _ = ((4 * (2 + (c : ℝ)) + 1) * ((c : ℝ) * 2 + 1)) * (k : ℝ) *
            (2 : ℝ) ^ ((max 0 (ρ + d_r - β) + ε * ρ) * (k : ℝ)) := by
          have hcomb : (2 : ℝ) ^ (max 0 (ρ + d_r - β) * (k : ℝ)) * (2 : ℝ) ^ (ε * ρ * (k : ℝ)) =
              (2 : ℝ) ^ ((max 0 (ρ + d_r - β) + ε * ρ) * (k : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
          rw [← hcomb]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hGne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Close-pair bound combining `shell_close_words_bound`, `shell_close_word_fiber_bound`, and `|P|`. -/
private lemma shell_close_col_bound {c k r L Dr Dsuf H_cut : ℕ} {ρ δ d_r b : ℝ}
    {P : Finset ℕ} {ClsCol : Finset (ℕ × ℕ)}
    (hc : c % 10 = 1) (hk1 : 1 ≤ k) (hrL : r + L = k)
    (hDr_pos : (0 : ℝ) < (Dr : ℝ)) (hDsuf_pos : (0 : ℝ) < (Dsuf : ℝ)) (hDsuf_odd : Dsuf % 2 = 1)
    (hDr_rpow : (Dr : ℝ) / (2 : ℝ) ^ r = (2 : ℝ) ^ (d_r * (k : ℝ)))
    (hDsuf_rpow : (Dsuf : ℝ) / (2 : ℝ) ^ L = (2 : ℝ) ^ ((δ - d_r) * (k : ℝ)))
    (hρ_pos : 0 < ρ) (hr_lt : (r : ℝ) < ρ * (k : ℝ) + 1)
    (hL_le : (L : ℝ) ≤ (1 - ρ) * (k : ℝ)) (hL_ge : (1 - ρ) * (k : ℝ) - 1 < (L : ℝ))
    (hb0 : 0 ≤ b) (hH_cut : H_cut = Nat.ceil (b * (k : ℝ)))
    (hck_le_2k : (c : ℝ) * (k : ℝ) * (2 : ℝ) ^ ((1 / 10 ^ 9 : ℝ) * (k : ℝ)) ≤ (2 : ℝ) ^ k)
    (hP_card : (P.card : ℝ) ≤
      4 * (2 : ℝ) ^ (((1 - (517263295017 : ℝ) / 10 ^ 14) * ρ - (122 / 1129) * d_r) * (k : ℝ)))
    (hCls : ∀ p ∈ ClsCol, p.1 ∈ shellSurvivorsC c k ∧ p.2 ∈ shellSurvivorsC c k ∧
      p.1 % (5 * 2 ^ r) ∈ P ∧
      decMultC c r p.1 = Dr ∧ decMultC c r p.2 = Dr ∧
      decMultC c L ((Tc c)^[r] p.1) = Dsuf ∧ decMultC c L ((Tc c)^[r] p.2) = Dsuf ∧
      listHamming (orbitWordC c L ((Tc c)^[r] p.1)) (orbitWordC c L ((Tc c)^[r] p.2)) < H_cut ∧
      (Tc c)^[k] p.1 % (5 * 2 ^ (k / 2)) = (Tc c)^[k] p.2 % (5 * 2 ^ (k / 2))) :
    (ClsCol.card : ℝ) ≤
      (4 * 5 * 4 * (2 : ℝ) ^ (-Real.logb 2 (1 - ((1 - (19 / 100 : ℝ) ^ 2) / 2) * (1 - 973 / 1000))) *
        (973 / 1000 : ℝ)⁻¹ * (4 * (2 + (c : ℝ)) + 1) * ((c : ℝ) * 2 + 1)) * (k : ℝ) *
        (2 : ℝ) ^ (((1 - (517263295017 : ℝ) / 10 ^ 14) * ρ - (122 / 1129) * d_r +
          2 * (1 - (517263295017 : ℝ) / 10 ^ 14) * (1 - ρ) - 2 * (122 / 1129) * (δ - d_r) -
          (-Real.logb 2 (1 - ((1 - (19 / 100 : ℝ) ^ 2) / 2) * (1 - 973 / 1000))) * (1 - ρ) +
          (-Real.logb 2 (973 / 1000 : ℝ)) * b + max 0 (ρ + d_r - 1 / 2) + (1 / 10 ^ 9) * ρ) * (k : ℝ)) := by
  set H : ℝ := 1 - (517263295017 : ℝ) / 10 ^ 14
  set t : ℝ := 122 / 1129
  set β : ℝ := 1 / 2
  set ε : ℝ := 1 / 10 ^ 9
  set len : ℝ := 1 - ρ
  set w : ℝ := 973 / 1000
  set μ : ℝ := (1 - (19 / 100 : ℝ) ^ 2) / 2
  set a_w : ℝ := -Real.logb 2 w
  set A_w : ℝ := -Real.logb 2 (1 - μ * (1 - w))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hw0 : 0 < w := by dsimp [w]; norm_num
  have hpart_cls : ClsCol ⊆ (P ×ˢ (Finset.univ : Finset (Fin 5))).biUnion (fun aj =>
      ClsCol.filter (fun p => p.1 % (5 * 2 ^ r) = aj.1 ∧ chartOf ((Tc c)^[r] p.2) = aj.2)) := by
    intro ⟨n, n'⟩ hnn'
    exact Finset.mem_biUnion.mpr ⟨(n % (5 * 2 ^ r), chartOf ((Tc c)^[r] n')),
      Finset.mem_product.mpr ⟨(hCls (n, n') hnn').2.2.1, Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨hnn', rfl, rfl⟩⟩
  have hfib_cls : ∀ aj ∈ P ×ˢ (Finset.univ : Finset (Fin 5)),
      ((ClsCol.filter (fun p => p.1 % (5 * 2 ^ r) = aj.1 ∧
        chartOf ((Tc c)^[r] p.2) = aj.2)).card : ℝ) ≤
      (4 * (2 : ℝ) ^ A_w * w⁻¹ * (4 * (2 + (c : ℝ)) + 1) * ((c : ℝ) * 2 + 1)) *
        (k : ℝ) * (2 : ℝ) ^ ((2 * H * len - 2 * t * (δ - d_r) -
          A_w * len + a_w * b + max 0 (ρ + d_r - β) + ε * ρ) * (k : ℝ)) := by
    intro ⟨a₁, j₁⟩ _
    set G := ClsCol.filter (fun p => p.1 % (5 * 2 ^ r) = a₁ ∧ chartOf ((Tc c)^[r] p.2) = j₁)
    set i₁ : Fin 5 := chartOf ((Tc c)^[r] a₁)
    set CloseWords : Finset ((Fin L → Bool) × (Fin L → Bool)) :=
      (Finset.univ ×ˢ Finset.univ).filter (fun uv =>
        wordMult i₁ (wordOfFn uv.1) = Dsuf ∧
        wordMult j₁ (wordOfFn uv.2) = Dsuf ∧
        listHamming (wordOfFn uv.1) (wordOfFn uv.2) < H_cut)
    have hCW_card : (CloseWords.card : ℝ) ≤
        4 * (2 : ℝ) ^ A_w * w⁻¹ *
          (2 : ℝ) ^ ((2 * H * len - 2 * t * (δ - d_r) - A_w * len + a_w * b) * (k : ℝ)) :=
      shell_close_words_bound hk_pos hb0 hH_cut hL_le hL_ge hDsuf_pos hDsuf_rpow
        (fun uv huv => (Finset.mem_filter.mp huv).2)
    have hG_part : G ⊆ CloseWords.biUnion (fun uv =>
        G.filter (fun p => decParityWordC c L ((Tc c)^[r] p.1) = uv.1 ∧
          decParityWordC c L ((Tc c)^[r] p.2) = uv.2)) := by
      intro ⟨n, n'⟩ hp
      have hpf := Finset.mem_filter.mp hp
      have hcm := hCls (n, n') hpf.1
      have hch1 : chartOf ((Tc c)^[r] n) = i₁ := by
        have h1 := (iterate_Tc_add_five_mul_two_pow hc r (n % (5 * 2 ^ r)) (n / (5 * 2 ^ r))).1
        rw [Nat.mod_add_div, hpf.2.1] at h1
        rw [h1, show (Tc c)^[r] a₁ + 5 * decMultC c r a₁ * (n / (5 * 2 ^ r)) =
          (Tc c)^[r] a₁ + 5 * (decMultC c r a₁ * (n / (5 * 2 ^ r))) by ring]
        exact chartOf_add_five_mul _ _
      refine Finset.mem_biUnion.mpr ⟨(decParityWordC c L ((Tc c)^[r] n),
        decParityWordC c L ((Tc c)^[r] n')), ?_, Finset.mem_filter.mpr ⟨hp, rfl, rfl⟩⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_, ?_, ?_⟩
      · rw [wordOfFn_decParityWordC, ← hch1, wordMult_orbitWordC hc]; exact hcm.2.2.2.2.2.1
      · rw [wordOfFn_decParityWordC, ← hpf.2.2, wordMult_orbitWordC hc]; exact hcm.2.2.2.2.2.2.1
      · rw [wordOfFn_decParityWordC, wordOfFn_decParityWordC]; exact hcm.2.2.2.2.2.2.2.1
    have hG_uv : ∀ uv ∈ CloseWords,
        ((G.filter (fun p => decParityWordC c L ((Tc c)^[r] p.1) = uv.1 ∧
          decParityWordC c L ((Tc c)^[r] p.2) = uv.2)).card : ℝ) ≤
        ((4 * (2 + (c : ℝ)) + 1) * ((c : ℝ) * 2 + 1)) * (k : ℝ) *
          (2 : ℝ) ^ ((max 0 (ρ + d_r - β) + ε * ρ) * (k : ℝ)) := by
      intro ⟨v₁, v₂⟩ _
      refine shell_close_word_fiber_bound (a₁ := a₁) (j₁ := j₁) (v₁ := v₁) (v₂ := v₂)
        hc hk1 hrL hDr_pos hDsuf_odd hDr_rpow hρ_pos hr_lt hL_ge hck_le_2k ?_
      intro p hp
      have hpf := Finset.mem_filter.mp hp
      have hpG := Finset.mem_filter.mp hpf.1
      have hcm := hCls p hpG.1
      exact ⟨hcm.1, hcm.2.1, hpG.2.1, hpG.2.2, hcm.2.2.2.2.1, hcm.2.2.2.2.2.2.1,
        hpf.2.1, hpf.2.2, hcm.2.2.2.2.2.2.2.2⟩
    have hG_nat : G.card ≤ ∑ uv ∈ CloseWords,
        (G.filter (fun p => decParityWordC c L ((Tc c)^[r] p.1) = uv.1 ∧
          decParityWordC c L ((Tc c)^[r] p.2) = uv.2)).card :=
      (Finset.card_le_card hG_part).trans Finset.card_biUnion_le
    calc (G.card : ℝ)
        ≤ ∑ uv ∈ CloseWords, ((G.filter (fun p => decParityWordC c L ((Tc c)^[r] p.1) = uv.1 ∧
            decParityWordC c L ((Tc c)^[r] p.2) = uv.2)).card : ℝ) := by exact_mod_cast hG_nat
      _ ≤ ∑ _uv ∈ CloseWords, (((4 * (2 + (c : ℝ)) + 1) * ((c : ℝ) * 2 + 1)) * (k : ℝ) *
            (2 : ℝ) ^ ((max 0 (ρ + d_r - β) + ε * ρ) * (k : ℝ))) := Finset.sum_le_sum hG_uv
      _ = (CloseWords.card : ℝ) * (((4 * (2 + (c : ℝ)) + 1) * ((c : ℝ) * 2 + 1)) * (k : ℝ) *
            (2 : ℝ) ^ ((max 0 (ρ + d_r - β) + ε * ρ) * (k : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (2 : ℝ) ^ A_w * w⁻¹ *
            (2 : ℝ) ^ ((2 * H * len - 2 * t * (δ - d_r) - A_w * len + a_w * b) * (k : ℝ))) *
          (((4 * (2 + (c : ℝ)) + 1) * ((c : ℝ) * 2 + 1)) * (k : ℝ) *
            (2 : ℝ) ^ ((max 0 (ρ + d_r - β) + ε * ρ) * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hCW_card (by positivity)
      _ = (4 * (2 : ℝ) ^ A_w * w⁻¹ * (4 * (2 + (c : ℝ)) + 1) * ((c : ℝ) * 2 + 1)) *
            (k : ℝ) * (2 : ℝ) ^ ((2 * H * len - 2 * t * (δ - d_r) - A_w * len + a_w * b +
              max 0 (ρ + d_r - β) + ε * ρ) * (k : ℝ)) := by
          have hcomb : (2 : ℝ) ^ ((2 * H * len - 2 * t * (δ - d_r) - A_w * len + a_w * b) * (k : ℝ)) *
              (2 : ℝ) ^ ((max 0 (ρ + d_r - β) + ε * ρ) * (k : ℝ)) =
              (2 : ℝ) ^ ((2 * H * len - 2 * t * (δ - d_r) - A_w * len + a_w * b +
                max 0 (ρ + d_r - β) + ε * ρ) * (k : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
          rw [← hcomb]; ring
  have hCls_nat : ClsCol.card ≤ ∑ aj ∈ P ×ˢ (Finset.univ : Finset (Fin 5)),
      (ClsCol.filter (fun p => p.1 % (5 * 2 ^ r) = aj.1 ∧
        chartOf ((Tc c)^[r] p.2) = aj.2)).card :=
    (Finset.card_le_card hpart_cls).trans Finset.card_biUnion_le
  calc (ClsCol.card : ℝ)
      ≤ ∑ aj ∈ P ×ˢ (Finset.univ : Finset (Fin 5)),
          ((ClsCol.filter (fun p => p.1 % (5 * 2 ^ r) = aj.1 ∧
            chartOf ((Tc c)^[r] p.2) = aj.2)).card : ℝ) := by exact_mod_cast hCls_nat
    _ ≤ ∑ _aj ∈ P ×ˢ (Finset.univ : Finset (Fin 5)),
          ((4 * (2 : ℝ) ^ A_w * w⁻¹ * (4 * (2 + (c : ℝ)) + 1) * ((c : ℝ) * 2 + 1)) *
            (k : ℝ) * (2 : ℝ) ^ ((2 * H * len - 2 * t * (δ - d_r) - A_w * len + a_w * b +
              max 0 (ρ + d_r - β) + ε * ρ) * (k : ℝ))) := Finset.sum_le_sum hfib_cls
    _ = ((P.card : ℝ) * 5) *
          ((4 * (2 : ℝ) ^ A_w * w⁻¹ * (4 * (2 + (c : ℝ)) + 1) * ((c : ℝ) * 2 + 1)) *
            (k : ℝ) * (2 : ℝ) ^ ((2 * H * len - 2 * t * (δ - d_r) - A_w * len + a_w * b +
              max 0 (ρ + d_r - β) + ε * ρ) * (k : ℝ))) := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    _ ≤ (4 * (2 : ℝ) ^ ((H * ρ - t * d_r) * (k : ℝ)) * 5) *
          ((4 * (2 : ℝ) ^ A_w * w⁻¹ * (4 * (2 + (c : ℝ)) + 1) * ((c : ℝ) * 2 + 1)) *
            (k : ℝ) * (2 : ℝ) ^ ((2 * H * len - 2 * t * (δ - d_r) - A_w * len + a_w * b +
              max 0 (ρ + d_r - β) + ε * ρ) * (k : ℝ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP_card (by norm_num)) (by positivity)
    _ = (4 * 5 * 4 * (2 : ℝ) ^ A_w * w⁻¹ * (4 * (2 + (c : ℝ)) + 1) * ((c : ℝ) * 2 + 1)) * (k : ℝ) *
          (2 : ℝ) ^ ((H * ρ - t * d_r + 2 * H * len - 2 * t * (δ - d_r) -
            A_w * len + a_w * b + max 0 (ρ + d_r - β) + ε * ρ) * (k : ℝ)) := by
        have hcomb : (2 : ℝ) ^ ((H * ρ - t * d_r) * (k : ℝ)) *
            (2 : ℝ) ^ ((2 * H * len - 2 * t * (δ - d_r) - A_w * len + a_w * b +
              max 0 (ρ + d_r - β) + ε * ρ) * (k : ℝ)) =
            (2 : ℝ) ^ ((H * ρ - t * d_r + 2 * H * len - 2 * t * (δ - d_r) -
              A_w * len + a_w * b + max 0 (ρ + d_r - β) + ε * ρ) * (k : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        rw [← hcomb]; ring

/-- Part 2: Dyadic shell summation converting the asymptotic `shellSurvivorsC` bound to `N_Tc c X ≤ C · X^0.9947666`. -/
private lemma shell_dyadic_sum_bound {c k₀ : ℕ} (hc : c % 10 = 1)
    (hshell_bound : ∀ k : ℕ, k₀ ≤ k →
      ((shellSurvivorsC c k).card : ℝ) ≤
        (2 : ℝ) ^ ((1 - 52334 / 10 ^ 7 - 1 / 10 ^ 8 : ℝ) * (k : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (N_Tc c X : ℝ) ≤ C * (X : ℝ) ^ (9947666 / 10 ^ 7 : ℝ) := by
  set ε : ℝ := 1 / 10 ^ 9
  set a_exp : ℝ := 9947666 / 10 ^ 7
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hε_pos : 0 < ε := by dsimp [ε]; norm_num
  have ha_pos : 0 < a_exp := by dsimp [a_exp]; norm_num
  have ha_ge : 1 - 52334 / 10 ^ 7 - 1 / 10 ^ 8 ≤ a_exp := by dsimp [a_exp]; norm_num
  obtain ⟨d_eps, hd_eps⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ ε - 1 := ⟨_, rfl⟩
  have h2eps_sub : 0 < d_eps := by
    rw [hd_eps]; exact sub_pos.mpr (Real.one_lt_rpow (by norm_num) hε_pos)
  set K_eff : ℕ := max k₀ (Nat.ceil (Real.logb 2 ((c : ℝ) / d_eps)) + 1)
  obtain ⟨den, hden_eq⟩ : ∃ x : ℝ, x = 1 - (2 : ℝ) ^ (-a_exp) := ⟨_, rfl⟩
  have hden_pos : 0 < den := by
    rw [hden_eq]; exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr ha_pos))
  set C_X : ℝ := (2 : ℝ) ^ K_eff + den⁻¹
  refine ⟨C_X, add_pos (pow_pos (by norm_num) K_eff) (inv_pos.mpr hden_pos), ?_⟩
  intro X hX
  have hXr_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXa_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ a_exp := Real.one_le_rpow hXr_ge1 ha_pos.le
  have hnd_in_Sk : ∀ n : ℕ, 2 ^ K_eff ≤ n → NeverDropsC c n → n ∈ shellSurvivorsC c (Nat.log 2 n) := by
    intro n hnK hnd
    have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by decide)) hnK
    have hbig : (c : ℝ) / ((2 : ℝ) ^ ε - 1) ≤ (n : ℝ) := by
      rw [← hd_eps]
      have h1 : Real.logb 2 ((c : ℝ) / d_eps) ≤ (K_eff : ℝ) := by
        have hle1 : Real.logb 2 ((c : ℝ) / d_eps) ≤
            (Nat.ceil (Real.logb 2 ((c : ℝ) / d_eps)) : ℝ) := Nat.le_ceil _
        have hle2 : Nat.ceil (Real.logb 2 ((c : ℝ) / d_eps)) ≤ K_eff :=
          le_trans (Nat.le_succ _) (le_max_right _ _)
        exact hle1.trans (by exact_mod_cast hle2)
      have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
      rw [Real.rpow_logb (by norm_num) (by norm_num) (div_pos hc_pos h2eps_sub), Real.rpow_natCast] at h2
      exact h2.trans (by exact_mod_cast hnK)
    dsimp only [shellSurvivorsC]
    exact (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) n⟩,
        Tc_mult_floor_of_never_drops hc hn1 hε_pos hbig (fun j _ => hnd j)⟩
  have hN_split : N_Tc c X ≤ 2 ^ K_eff + ∑ k ∈ Finset.Icc K_eff (Nat.log 2 X), (shellSurvivorsC c k).card := by
    dsimp only [N_Tc]
    letI : DecidablePred (NeverDropsC c) := Classical.decPred (NeverDropsC c)
    set All := (Finset.Icc 1 X).filter (NeverDropsC c)
    set Small := All.filter (fun n => n < 2 ^ K_eff)
    set Large := All.filter (fun n => ¬ (n < 2 ^ K_eff))
    have hcard_eq : All.card = Small.card + Large.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext n; simp only [Small, Large, Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro n h1 h2; simp [Small, Large] at h1 h2; omega
    have hsmall : Small.card ≤ 2 ^ K_eff :=
      (Finset.card_le_card (fun n hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2)).trans
        (by rw [Finset.card_range])
    have hlarge : Large.card ≤ ∑ k ∈ Finset.Icc K_eff (Nat.log 2 X), (shellSurvivorsC c k).card := by
      calc Large.card ≤ ((Finset.Icc K_eff (Nat.log 2 X)).biUnion (fun k => shellSurvivorsC c k)).card := by
            apply Finset.card_le_card
            intro n hn
            have h1 := Finset.mem_filter.mp hn
            have h2 := Finset.mem_filter.mp h1.1
            have h3 := Finset.mem_Icc.mp h2.1
            have hnK : 2 ^ K_eff ≤ n := not_lt.mp h1.2
            refine Finset.mem_biUnion.mpr ⟨Nat.log 2 n, ?_, hnd_in_Sk n hnK h2.2⟩
            exact Finset.mem_Icc.mpr ⟨Nat.le_log_of_pow_le (by decide) hnK, Nat.log_mono_right h3.2⟩
        _ ≤ _ := Finset.card_biUnion_le
    change All.card ≤ _
    omega
  have hN_r : (N_Tc c X : ℝ) ≤ (2 : ℝ) ^ K_eff +
      ∑ k ∈ Finset.Icc K_eff (Nat.log 2 X), ((shellSurvivorsC c k).card : ℝ) := by exact_mod_cast hN_split
  have hsum_le : ∑ k ∈ Finset.Icc K_eff (Nat.log 2 X), ((shellSurvivorsC c k).card : ℝ) ≤
      (X : ℝ) ^ a_exp * den⁻¹ := by
    calc ∑ k ∈ Finset.Icc K_eff (Nat.log 2 X), ((shellSurvivorsC c k).card : ℝ)
        ≤ ∑ k ∈ Finset.Icc K_eff (Nat.log 2 X), (2 : ℝ) ^ (a_exp * (k : ℝ)) := by
          apply Finset.sum_le_sum
          intro k hk
          have hkK : k₀ ≤ k := le_trans (le_max_left _ _) (Finset.mem_Icc.mp hk).1
          exact (hshell_bound k hkK).trans
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right ha_ge (Nat.cast_nonneg k)))
      _ ≤ ∑ k ∈ Finset.range (Nat.log 2 X + 1), (2 : ℝ) ^ (a_exp * (k : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
            (fun _ _ _ => Real.rpow_nonneg (by norm_num) _)
      _ ≤ (2 : ℝ) ^ (a_exp * (Nat.log 2 X : ℝ)) / den := by
          rw [hden_eq]; exact sum_two_rpow_le ha_pos (Nat.log 2 X)
      _ ≤ (X : ℝ) ^ a_exp / den := by
          apply div_le_div_of_nonneg_right _ hden_pos.le
          have hpow : (2 : ℝ) ^ (Nat.log 2 X : ℕ) ≤ (X : ℝ) := by
            exact_mod_cast Nat.pow_log_le_self 2 (by omega)
          rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
          exact Real.rpow_le_rpow (pow_nonneg (by norm_num) _) hpow ha_pos.le
      _ = (X : ℝ) ^ a_exp * den⁻¹ := div_eq_mul_inv _ _
  calc (N_Tc c X : ℝ) ≤ (2 : ℝ) ^ K_eff + (X : ℝ) ^ a_exp * den⁻¹ :=
        hN_r.trans (add_le_add le_rfl hsum_le)
    _ ≤ (2 : ℝ) ^ K_eff * (X : ℝ) ^ a_exp + (X : ℝ) ^ a_exp * den⁻¹ := by
        have h1 : (2 : ℝ) ^ K_eff ≤ (2 : ℝ) ^ K_eff * (X : ℝ) ^ a_exp := by
          calc (2 : ℝ) ^ K_eff = (2 : ℝ) ^ K_eff * 1 := (mul_one _).symm
            _ ≤ (2 : ℝ) ^ K_eff * (X : ℝ) ^ a_exp := mul_le_mul_of_nonneg_left hXa_ge1 (pow_nonneg (by norm_num) _)
        exact add_le_add h1 le_rfl
    _ = C_X * (X : ℝ) ^ a_exp := by
        dsimp [C_X]; rw [add_mul, mul_comm den⁻¹]

/-- **Proposition 12 Asymptotic & Unified Master Theorem (`prop:tc-transfer`):**
Conditional solely on `SchlickeweiFivePlaceSubspace`, for each fixed positive integer
`c ≡ 1 (mod 10)`:
1. There exists `k₀(c)` such that `|S_{c,k}| ≤ 2^((1 - 0.0052334 - 10⁻⁸) k)` for all `k ≥ k₀(c)`.
2. There exists `C_c > 0` such that `N_{T_c}(X) ≤ C_c · X^0.9947666` for all natural numbers `X ≥ 1`. -/
theorem ouroboros_Tc_two_window_bound
    (hsub : SchlickeweiFivePlaceSubspace) (c : ℕ) (hc : c % 10 = 1) :
    (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ((shellSurvivorsC c k).card : ℝ) ≤
        (2 : ℝ) ^ ((1 - 52334 / 10 ^ 7 - 1 / 10 ^ 8 : ℝ) * (k : ℝ))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (N_Tc c X : ℝ) ≤ C * (X : ℝ) ^ (9947666 / 10 ^ 7 : ℝ)) := by
  set θ : ℝ := 517263295017 / 10 ^ 14
  set H : ℝ := 1 - θ
  set t : ℝ := 122 / 1129
  set u : ℝ := 3 / 25
  set Hu : ℝ := 994888886 / 10 ^ 9
  set β : ℝ := 1 / 2
  set ε : ℝ := 1 / 10 ^ 9
  set η : ℝ := 5627 / 10 ^ 7
  set g : ℝ := 608 / 10 ^ 7
  set qε : ℝ := t * ε * (1 + β)
  set z : ℝ := 1002064 / 10 ^ 6
  set w : ℝ := 973 / 1000
  set μ : ℝ := (1 - (19 / 100 : ℝ) ^ 2) / 2
  set logZ : ℝ := Real.logb 2 z
  set a_w : ℝ := -Real.logb 2 w
  set A_w : ℝ := -Real.logb 2 (1 - μ * (1 - w))
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hH_pos : 0 < H := by dsimp [H, θ]; norm_num
  have hε_pos : 0 < ε := by dsimp [ε]; norm_num
  have hw_pos : 0 < w := by dsimp [w]; norm_num
  set C_sep : ℝ := (c : ℝ) + 4
  have hCsep_ge1 : 1 ≤ C_sep := by dsimp [C_sep]; linarith only [hc_pos]
  obtain ⟨k_sep, hk_sep⟩ := five_place_wrap_separation hsub (τ := 1 / 2) (ε := ε) (η := η)
    (σ := ε) (C := C_sep) (by norm_num) (by norm_num) hε_pos (by dsimp [η]; norm_num) hε_pos
    (by dsimp [η, ε]; norm_num) hCsep_ge1
  obtain ⟨k_R, hk_R⟩ := poly_rpow_lt_const (A := (c : ℝ)) (B := 1) (α := 1 - ε) (C := 1)
    hc_pos (by norm_num) (by dsimp [ε]; norm_num) (by norm_num)
  set C_cls_base : ℝ :=
    4 * 5 * 4 * (2 : ℝ) ^ A_w * w⁻¹ * (4 * (2 + (c : ℝ)) + 1) * ((c : ℝ) * 2 + 1)
  have hCcls_pos : 0 < C_cls_base := by dsimp [C_cls_base]; positivity
  set C_sl : ℝ := max 2 (Real.sqrt (10 * (max 64 C_cls_base))) + 1
  have hCsl_ge2 : (2 : ℝ) ≤ C_sl := by
    dsimp [C_sl]; linarith only [le_max_left (2 : ℝ) (Real.sqrt (10 * max 64 C_cls_base))]
  have hCsl_pos : 0 < C_sl := by linarith only [hCsl_ge2]
  set gap : ℝ := (θ + g) - (52334 / 10 ^ 7 + 1 / 10 ^ 8)
  have hgap_pos : 0 < gap := by dsimp [gap, θ, g]; norm_num
  obtain ⟨k_abs, hk_abs⟩ := poly_rpow_lt_const (A := 5 * 3 * 3 * 2 ^ 4 * C_sl) (B := 1)
    (α := gap) (C := 7) (by positivity) (by norm_num) hgap_pos (by norm_num)
  set k₀ : ℕ := max (max k_sep k_R) (max k_abs (max (c + 10) 100))
  have hshell_bound : ∀ k : ℕ, k₀ ≤ k →
      ((shellSurvivorsC c k).card : ℝ) ≤
        (2 : ℝ) ^ ((1 - 52334 / 10 ^ 7 - 1 / 10 ^ 8 : ℝ) * (k : ℝ)) := by
    intro k hk
    dsimp only [k₀] at hk
    have hk_s : k_sep ≤ k := by omega
    have hk_r : k_R ≤ k := by omega
    have hk_a : k_abs ≤ k := by omega
    have hk_c : c + 10 ≤ k := by omega
    have hk_100 : 100 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hck_le_2k : (c : ℝ) * (k : ℝ) * (2 : ℝ) ^ (ε * (k : ℝ)) ≤ (2 : ℝ) ^ k := by
      have h1 := hk_R k hk_r
      rw [Real.rpow_one] at h1
      have hmul := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
      have hcomb : (2 : ℝ) ^ (-(1 - ε) * (k : ℝ)) * (2 : ℝ) ^ k = (2 : ℝ) ^ (ε * (k : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rw [mul_assoc, hcomb, one_mul] at hmul
      exact hmul.le
    set Sk : Finset ℕ := shellSurvivorsC c k
    set m : ℕ := k / 2
    set DkSet : Finset ℕ := Sk.image (decMultC c k)
    have hDk_card : DkSet.card ≤ (2 * k + 1) * (k + 1) * (k + 1) := card_image_decMultC_le c k Sk
    have hslice_Dk : ∀ i₀ : Fin 5, ∀ Dk ∈ DkSet,
        ((Sk.filter (fun n => chartOf n = i₀ ∧ decMultC c k n = Dk)).card : ℝ) ≤
          ((2 * k + 1) * (k + 1) * (k + 1) : ℕ) * (C_sl * (k : ℝ) * (2 : ℝ) ^ ((H - g) * (k : ℝ))) := by
      intro i₀ Dk _
      set Sl := Sk.filter (fun n => chartOf n = i₀ ∧ decMultC c k n = Dk)
      by_cases hSl_ne : Sl.Nonempty
      · obtain ⟨n_wit, hn_wit⟩ := hSl_ne
        have hn_wit_Sk : n_wit ∈ Sk := (Finset.mem_filter.mp hn_wit).1
        have hDk_eq_wit : decMultC c k n_wit = Dk := (Finset.mem_filter.mp hn_wit).2.2
        have hDk_sm : IsSmooth357 Dk := hDk_eq_wit ▸ decMultC_isSmooth357 c k n_wit
        have hDk_pos : (0 : ℝ) < (Dk : ℝ) := Nat.cast_pos.mpr hDk_sm.1
        set δ : ℝ := Real.logb 2 (Dk : ℝ) / (k : ℝ) - 1
        have hDk_rpow : (Dk : ℝ) = (2 : ℝ) ^ ((1 + δ) * (k : ℝ)) := by
          dsimp [δ]
          rw [show (1 + (Real.logb 2 (Dk : ℝ) / (k : ℝ) - 1)) * (k : ℝ) = Real.logb 2 (Dk : ℝ) by
            field_simp [hk_pos.ne']; all_goals ring, Real.rpow_logb (by norm_num) (by norm_num) hDk_pos]
        have hDk_fl : (2 : ℝ) ^ ((1 - ε) * (k : ℝ)) ≤ (Dk : ℝ) := by
          rw [← hDk_eq_wit]; exact (mem_shellSurvivorsC hn_wit_Sk).2.2 k (by omega)
        have hδ_ge : -ε ≤ δ := by
          rw [hDk_rpow] at hDk_fl
          have h1 := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hDk_fl
          have h2 := le_of_mul_le_mul_right h1 hk_pos
          linarith only [h2]
        by_cases hhigh : η ≤ δ
        · exact shell_slice_high_delta_bound hc hk_100 hDk_pos hCsl_ge2 hhigh (fun n hn =>
            ⟨(mem_shellSurvivorsC (Finset.mem_filter.mp hn).1).2.1,
              (Finset.mem_filter.mp hn).2.1, (Finset.mem_filter.mp hn).2.2⟩)
        · have hδ_lt : δ < η := lt_of_not_ge hhigh
          set ρ : ℝ := 1 - β + max 0 δ + 2 * ε
          set len : ℝ := 1 - ρ
          set r : ℕ := Nat.ceil (ρ * (k : ℝ))
          have hρ_pos : 0 < ρ := by dsimp [ρ, β, ε]; linarith only [le_max_left (0 : ℝ) δ]
          have hρ_lt1 : ρ < 51 / 100 := by
            have : max 0 δ ≤ η := max_le (by dsimp [η]; norm_num) hδ_lt.le
            dsimp [ρ, β, ε, η] at this ⊢; linarith only [this]
          have hr_ge : ρ * (k : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
          have hr_lt : (r : ℝ) < ρ * (k : ℝ) + 1 := Nat.ceil_lt_add_one (mul_nonneg hρ_pos.le hk_pos.le)
          have hr_le_k : r ≤ k := by
            have h1 := mul_lt_mul_of_pos_right hρ_lt1 hk_pos
            have hk100' : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_100
            have : (r : ℝ) < (k : ℝ) := by linarith only [hr_lt, h1, hk100']
            exact_mod_cast this.le
          set L : ℕ := k - r
          have hrL : r + L = k := Nat.add_sub_of_le hr_le_k
          have hL_le : (L : ℝ) ≤ len * (k : ℝ) := by
            have : (L : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hr_le_k
            dsimp [len]; rw [sub_mul, one_mul]; linarith only [this, hr_ge]
          have hL_ge : len * (k : ℝ) - 1 < (L : ℝ) := by
            have : (L : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hr_le_k
            dsimp [len]; rw [sub_mul, one_mul]; linarith only [this, hr_lt]
          set Menu : Finset ℕ := (Finset.range (5 * 2 ^ m)).filter (fun y =>
            (2 : ℝ) ^ ((1 - ε) * ((k + m : ℕ) : ℝ)) / (Dk : ℝ) ≤ (decMultC c m y : ℝ))
          have hmenu_mem : ∀ n ∈ Sl, (Tc c)^[k] n % (5 * 2 ^ m) ∈ Menu := by
            intro n hn
            have hnf := Finset.mem_filter.mp hn
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
            have hmult_km := (mem_shellSurvivorsC hnf.1).2.2 (k + m) le_rfl
            rw [decMultC_add, hnf.2.2, Nat.cast_mul] at hmult_km
            rw [decMultC_mod_five_mul_two_pow hc m ((Tc c)^[k] n), div_le_iff₀ hDk_pos, mul_comm _ (Dk : ℝ)]
            exact hmult_km
          have hmenu_card : (Menu.card : ℝ) ≤ 10 * (2 : ℝ) ^ ((H * β + t * δ + qε) * (k : ℝ)) :=
            shell_menu_card_bound hc (by omega) hDk_pos (fun y hy =>
              ⟨Finset.mem_range.mp (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩)
          set DrSet : Finset ℕ := Sl.image (decMultC c r)
          have hDr_card : DrSet.card ≤ (2 * k + 1) * (k + 1) * (k + 1) := by
            have h1 := card_image_decMultC_le c r Sl
            have h2 : (2 * r + 1) * (r + 1) * (r + 1) ≤ (2 * k + 1) * (k + 1) * (k + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
            exact h1.trans h2
          have hsub_Dr : ∀ Dr ∈ DrSet,
              ((Sl.filter (fun n => decMultC c r n = Dr)).card : ℝ) ≤
                C_sl * (k : ℝ) * (2 : ℝ) ^ ((H - g) * (k : ℝ)) := by
            intro Dr _
            set A := Sl.filter (fun n => decMultC c r n = Dr)
            by_cases hA_ne : A.Nonempty
            · obtain ⟨n_a, hn_a⟩ := hA_ne
              have hn_a_Sl := (Finset.mem_filter.mp hn_a).1
              have hn_a_Sk := (Finset.mem_filter.mp hn_a_Sl).1
              have hDr_eq_a : decMultC c r n_a = Dr := (Finset.mem_filter.mp hn_a).2
              have hDr_pos : (0 : ℝ) < (Dr : ℝ) := by
                rw [← hDr_eq_a]; exact Nat.cast_pos.mpr (decMultC_pos c r n_a)
              have hDr_fl : (2 : ℝ) ^ ((1 - ε) * (r : ℝ)) ≤ (Dr : ℝ) := by
                rw [← hDr_eq_a]; exact (mem_shellSurvivorsC hn_a_Sk).2.2 r (by omega)
              set d_r : ℝ := (Real.logb 2 (Dr : ℝ) - (r : ℝ)) / (k : ℝ)
              have hDr_rpow : (Dr : ℝ) / (2 : ℝ) ^ r = (2 : ℝ) ^ (d_r * (k : ℝ)) := by
                dsimp [d_r]
                rw [div_mul_cancel₀ _ hk_pos.ne', Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
                  Real.rpow_logb (by norm_num) (by norm_num) hDr_pos, Real.rpow_natCast]
              have hdr_ge : -ε ≤ d_r := by
                have h1 : (1 - ε) * (r : ℝ) ≤ Real.logb 2 (Dr : ℝ) := by
                  rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hDr_pos] at hDr_fl
                  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hDr_fl
                have h1' : (r : ℝ) - ε * (r : ℝ) ≤ Real.logb 2 (Dr : ℝ) := by rwa [sub_mul, one_mul] at h1
                dsimp [d_r]; rw [le_div_iff₀ hk_pos, neg_mul]
                have hr_le_kr : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr_le_k
                have h2 := mul_le_mul_of_nonneg_left hr_le_kr hε_pos.le
                linarith only [h1', h2]
              set Dsuf : ℕ := decMultC c L ((Tc c)^[r] n_a)
              have hDsuf_mul : Dr * Dsuf = Dk := by
                have h1 := decMultC_add c r L n_a
                rw [hrL, (Finset.mem_filter.mp hn_a_Sl).2.2, hDr_eq_a] at h1
                exact h1.symm
              have hDsuf_odd : Dsuf % 2 = 1 := decMultC_odd c L _
              have hDsuf_pos : (0 : ℝ) < (Dsuf : ℝ) := Nat.cast_pos.mpr (decMultC_pos c L _)
              have hDsuf_rpow : (Dsuf : ℝ) / (2 : ℝ) ^ L = (2 : ℝ) ^ ((δ - d_r) * (k : ℝ)) := by
                have hDk_eq : (Dk : ℝ) = (Dr : ℝ) * (Dsuf : ℝ) := by exact_mod_cast hDsuf_mul.symm
                have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ r * (2 : ℝ) ^ L := by rw [← pow_add, hrL]
                have h1 : ((Dr : ℝ) / (2 : ℝ) ^ r) * ((Dsuf : ℝ) / (2 : ℝ) ^ L) =
                    (Dk : ℝ) / (2 : ℝ) ^ k := by rw [hDk_eq, hpow]; ring
                have h2 : (Dk : ℝ) / (2 : ℝ) ^ k = (2 : ℝ) ^ (δ * (k : ℝ)) := by
                  rw [hDk_rpow, ← Real.rpow_natCast (2 : ℝ) k,
                    ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
                rw [hDr_rpow, h2] at h1
                have h3 : (2 : ℝ) ^ (d_r * (k : ℝ)) * (2 : ℝ) ^ ((δ - d_r) * (k : ℝ)) =
                    (2 : ℝ) ^ (δ * (k : ℝ)) := by
                  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
                exact mul_left_cancel₀ (by positivity : (2 : ℝ) ^ (d_r * (k : ℝ)) ≠ 0) (h1.trans h3.symm)
              have hA_Dsuf : ∀ n ∈ A, decMultC c L ((Tc c)^[r] n) = Dsuf := by
                intro n hn
                have hnSl := (Finset.mem_filter.mp hn).1
                have h1 := decMultC_add c r L n
                rw [hrL, (Finset.mem_filter.mp hnSl).2.2, (Finset.mem_filter.mp hn).2] at h1
                exact Nat.eq_of_mul_eq_mul_left (Nat.cast_pos.mp hDr_pos) (h1.symm.trans hDsuf_mul.symm)
              set P : Finset ℕ := (Finset.range (5 * 2 ^ r)).filter
                (fun a => chartOf a = i₀ ∧ decMultC c r a = Dr)
              have hmodP : ∀ x ∈ A, x % (5 * 2 ^ r) ∈ P := by
                intro x hx
                have hxSl := (Finset.mem_filter.mp hx).1
                refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_, ?_⟩
                · have h5 : x % (5 * 2 ^ r) % 5 = x % 5 := Nat.mod_mod_of_dvd x ⟨2 ^ r, by ring⟩
                  ext; unfold chartOf; dsimp only; rw [h5]; exact congrArg Fin.val (Finset.mem_filter.mp hxSl).2.1
                · rw [decMultC_mod_five_mul_two_pow hc r x]; exact (Finset.mem_filter.mp hx).2
              have hP_card : (P.card : ℝ) ≤ 4 * (2 : ℝ) ^ ((H * ρ - t * d_r) * (k : ℝ)) := by
                have hinj : Set.InjOn (decParityWordC c r) (P : Set ℕ) := by
                  intro a₁ h1 a₂ h2 hw
                  have h1f := Finset.mem_filter.mp h1
                  have h2f := Finset.mem_filter.mp h2
                  have hmod := Tc_mod_five_two_pow_eq hc (h1f.2.1.trans h2f.2.1.symm) hw
                  rw [Nat.mod_eq_of_lt (Finset.mem_range.mp h1f.1),
                    Nat.mod_eq_of_lt (Finset.mem_range.mp h2f.1)] at hmod
                  exact hmod
                have hsubP : P.image (decParityWordC c r) ⊆
                    Finset.univ.filter (fun w : Fin r → Bool => (Dr : ℝ) ≤ (wordMult i₀ (wordOfFn w) : ℝ)) := by
                  intro w hw
                  rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
                  have haf := Finset.mem_filter.mp ha
                  rw [Finset.mem_filter]
                  refine ⟨Finset.mem_univ _, ?_⟩
                  rw [wordOfFn_decParityWordC, ← haf.2.1, wordMult_orbitWordC hc, haf.2.2]
                have h1 : (P.card : ℝ) ≤ 2 * (2 : ℝ) ^ (H * (r : ℝ)) * ((2 : ℝ) ^ r / (Dr : ℝ)) ^ t := by
                  calc (P.card : ℝ) = ((P.image (decParityWordC c r)).card : ℝ) := by
                        rw [Finset.card_image_of_injOn hinj]
                    _ ≤ ((Finset.univ.filter (fun w : Fin r → Bool =>
                          (Dr : ℝ) ≤ (wordMult i₀ (wordOfFn w) : ℝ))).card : ℝ) := by
                        exact_mod_cast Finset.card_le_card hsubP
                    _ ≤ 2 * (2 : ℝ) ^ (H * (r : ℝ)) * ((2 : ℝ) ^ r / (Dr : ℝ)) ^ t :=
                        card_base_words_ge_le hDr_pos i₀
                have h2 : (2 : ℝ) ^ (H * (r : ℝ)) ≤ 2 * (2 : ℝ) ^ (H * ρ * (k : ℝ)) := by
                  calc (2 : ℝ) ^ (H * (r : ℝ)) ≤ (2 : ℝ) ^ (H * (ρ * (k : ℝ) + 1)) :=
                        Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hr_lt.le hH_pos.le)
                    _ = (2 : ℝ) ^ H * (2 : ℝ) ^ (H * ρ * (k : ℝ)) := by
                        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
                    _ ≤ 2 * (2 : ℝ) ^ (H * ρ * (k : ℝ)) := by
                        have hH1 : (2 : ℝ) ^ H ≤ 2 :=
                          (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                            (by dsimp [H, θ]; norm_num : H ≤ (1 : ℝ))).trans_eq (Real.rpow_one 2)
                        exact mul_le_mul_of_nonneg_right hH1 (Real.rpow_nonneg (by norm_num) _)
                have h3 : ((2 : ℝ) ^ r / (Dr : ℝ)) ^ t = (2 : ℝ) ^ (-t * d_r * (k : ℝ)) := by
                  rw [← inv_div (Dr : ℝ) ((2 : ℝ) ^ r), hDr_rpow,
                    Real.inv_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (d_r * (k : ℝ))),
                    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
                  congr 1; ring
                have hcomb : (2 : ℝ) ^ (H * ρ * (k : ℝ)) * (2 : ℝ) ^ (-t * d_r * (k : ℝ)) =
                    (2 : ℝ) ^ ((H * ρ - t * d_r) * (k : ℝ)) := by
                  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
                calc (P.card : ℝ) ≤ 2 * (2 * (2 : ℝ) ^ (H * ρ * (k : ℝ))) * (2 : ℝ) ^ (-t * d_r * (k : ℝ)) := by
                      rw [h3] at h1; exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by positivity))
                  _ = 4 * (2 : ℝ) ^ ((H * ρ - t * d_r) * (k : ℝ)) := by rw [← hcomb]; ring
              have hpair_thm := paired_product_0052334_uniform_saving δ d_r hδ_ge hdr_ge
              have hmain_case := hpair_thm.2.resolve_left (fun h => not_le_of_gt hδ_lt h.1)
              obtain ⟨b, hb0, hF_ge, hb_or_N⟩ := hmain_case.2
              set H_cut : ℕ := Nat.ceil (b * (k : ℝ))
              let fMenu : ℕ → ℕ := fun n => (Tc c)^[k] n % (5 * 2 ^ m)
              set Col : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => fMenu p.1 = fMenu p.2)
              set FarCol : Finset (ℕ × ℕ) := Col.filter (fun p =>
                H_cut ≤ listHamming (orbitWordC c L ((Tc c)^[r] p.1)) (orbitWordC c L ((Tc c)^[r] p.2)))
              set ClsCol : Finset (ℕ × ℕ) := Col.filter (fun p =>
                listHamming (orbitWordC c L ((Tc c)^[r] p.1)) (orbitWordC c L ((Tc c)^[r] p.2)) < H_cut)
              have hCol_split : Col.card = FarCol.card + ClsCol.card := by
                rw [← Finset.card_union_of_disjoint]
                · congr 1; ext p; simp only [FarCol, ClsCol, Finset.mem_union, Finset.mem_filter]
                  constructor
                  · intro hp; by_cases h : H_cut ≤ listHamming (orbitWordC c L ((Tc c)^[r] p.1))
                        (orbitWordC c L ((Tc c)^[r] p.2))
                    · exact Or.inl ⟨hp, h⟩
                    · exact Or.inr ⟨hp, not_le.mp h⟩
                  · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
                · rw [Finset.disjoint_left]; intro p h1 h2
                  simp only [FarCol, ClsCol, Finset.mem_filter] at h1 h2; omega
              have hsep_A : ∀ p₁ ∈ Col, ∀ p₂ ∈ Col,
                  p₁.1 % (5 * 2 ^ r) = p₂.1 % (5 * 2 ^ r) →
                  p₁.2 % (5 * 2 ^ r) = p₂.2 % (5 * 2 ^ r) →
                  (p₁.2 : ℤ) - (p₁.1 : ℤ) = (p₂.2 : ℤ) - (p₂.1 : ℤ) :=
                shell_col_shift_unique hc hk_c hDk_sm hδ_lt rfl hck_le_2k (hk_sep k hk_s) (fun p hp => by
                  have hpf := Finset.mem_filter.mp hp
                  have hp1Sl := (Finset.mem_filter.mp (Finset.mem_product.mp hpf.1).1).1
                  have hp2Sl := (Finset.mem_filter.mp (Finset.mem_product.mp hpf.1).2).1
                  exact ⟨(Finset.mem_filter.mp hp1Sl).1, (Finset.mem_filter.mp hp2Sl).1,
                    (Finset.mem_filter.mp hp1Sl).2.2, (Finset.mem_filter.mp hp2Sl).2.2, hpf.2⟩)
              have hFar_le : (FarCol.card : ℝ) ≤
                  64 * (2 : ℝ) ^ ((2 * H * ρ - 2 * t * d_r + Hu * len - u * (δ - d_r) - b * logZ) * (k : ℝ)) :=
                shell_far_col_bound hc hk_pos hrL hL_le hDsuf_rpow hb0 rfl hP_card
                  (fun p hp => by
                    have hpf := Finset.mem_filter.mp hp
                    have hpCol := Finset.mem_filter.mp hpf.1
                    have hp1A := (Finset.mem_product.mp hpCol.1).1
                    have hp2A := (Finset.mem_product.mp hpCol.1).2
                    exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp1A).1).1,
                      (Finset.mem_filter.mp (Finset.mem_filter.mp hp2A).1).1,
                      hmodP _ hp1A, hmodP _ hp2A,
                      (Finset.mem_filter.mp hp1A).2, (Finset.mem_filter.mp hp2A).2,
                      hA_Dsuf _ hp1A, hA_Dsuf _ hp2A, hpf.2⟩)
                  (fun p₁ h1 p₂ h2 => hsep_A p₁ (Finset.mem_filter.mp h1).1 p₂ (Finset.mem_filter.mp h2).1)
              have hMF_le : (Menu.card : ℝ) * (FarCol.card : ℝ) ≤
                  640 * (2 : ℝ) ^ ((2 * H - 2 * g) * (k : ℝ)) := by
                have hprod := mul_le_mul hmenu_card hFar_le (Nat.cast_nonneg _) (by positivity)
                have hexp : (H * β + t * δ + qε) * (k : ℝ) +
                    (2 * H * ρ - 2 * t * d_r + Hu * len - u * (δ - d_r) - b * logZ) * (k : ℝ) ≤
                    (2 * H - 2 * g) * (k : ℝ) := by
                  have hF2 : 2 * g ≤ len * (H - Hu) - H * (ρ - 1 + β) + (u - t) * δ +
                      (2 * t - u) * d_r + b * logZ - qε := by
                    change g ≤ (len * (H - Hu) - H * (ρ - 1 + β) + (u - t) * δ +
                      (2 * t - u) * d_r + b * logZ - qε) / 2 at hF_ge
                    have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hF_ge
                    linarith only [this]
                  have hid : (H * β + t * δ + qε) + (2 * H * ρ - 2 * t * d_r + Hu * len -
                      u * (δ - d_r) - b * logZ) =
                      2 * H - (len * (H - Hu) - H * (ρ - 1 + β) + (u - t) * δ +
                        (2 * t - u) * d_r + b * logZ - qε) := by dsimp [len]; ring
                  have hsum : (H * β + t * δ + qε) + (2 * H * ρ - 2 * t * d_r + Hu * len -
                      u * (δ - d_r) - b * logZ) ≤ 2 * H - 2 * g := by linarith only [hF2, hid]
                  have hm := mul_le_mul_of_nonneg_right hsum hk_pos.le
                  rwa [add_mul] at hm
                calc (Menu.card : ℝ) * (FarCol.card : ℝ)
                    ≤ 10 * (2 : ℝ) ^ ((H * β + t * δ + qε) * (k : ℝ)) *
                        (64 * (2 : ℝ) ^ ((2 * H * ρ - 2 * t * d_r + Hu * len - u * (δ - d_r) -
                          b * logZ) * (k : ℝ))) := hprod
                  _ = 640 * (2 : ℝ) ^ ((H * β + t * δ + qε) * (k : ℝ) +
                        (2 * H * ρ - 2 * t * d_r + Hu * len - u * (δ - d_r) - b * logZ) * (k : ℝ)) := by
                      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring
                  _ ≤ 640 * (2 : ℝ) ^ ((2 * H - 2 * g) * (k : ℝ)) :=
                      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by norm_num)
              have hCsl_sq : 10 * max 64 C_cls_base ≤ C_sl ^ 2 := by
                have h1 : Real.sqrt (10 * max 64 C_cls_base) ≤ C_sl := by
                  dsimp [C_sl]; linarith only [le_max_right (2 : ℝ) (Real.sqrt (10 * max 64 C_cls_base))]
                have hnn : 0 ≤ 10 * max 64 C_cls_base := by linarith only [le_max_left (64 : ℝ) C_cls_base]
                rw [← Real.sq_sqrt hnn]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
              have hpow2 : ((2 : ℝ) ^ ((H - g) * (k : ℝ))) ^ 2 = (2 : ℝ) ^ ((2 * H - 2 * g) * (k : ℝ)) := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                congr 1; push_cast; ring
              have hCol_le : (Menu.card : ℝ) * (Col.card : ℝ) ≤
                  (C_sl * (k : ℝ) * (2 : ℝ) ^ ((H - g) * (k : ℝ))) ^ 2 := by
                rcases hb_or_N with rfl | hN_gt
                · have hH0 : H_cut = 0 := by dsimp [H_cut]; simp
                  have hCls0 : ClsCol.card = 0 := by
                    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                    intro p _; rw [hH0]; omega
                  have hCol_eq : (Col.card : ℝ) = (FarCol.card : ℝ) := by rw [hCol_split, hCls0, add_zero]
                  rw [hCol_eq, mul_pow, hpow2]
                  have h640' : (640 : ℝ) ≤ C_sl ^ 2 := by linarith only [hCsl_sq, le_max_left (64 : ℝ) C_cls_base]
                  have hk1sq : (1 : ℝ) ≤ (k : ℝ) ^ 2 :=
                    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k) : (1 : ℝ) ≤ (k : ℝ))
                  have h640 : (640 : ℝ) ≤ (C_sl * (k : ℝ)) ^ 2 := by
                    calc (640 : ℝ) = 640 * 1 := (mul_one _).symm
                      _ ≤ C_sl ^ 2 * (k : ℝ) ^ 2 := mul_le_mul h640' hk1sq zero_le_one (sq_nonneg C_sl)
                      _ = (C_sl * (k : ℝ)) ^ 2 := (mul_pow C_sl (k : ℝ) 2).symm
                  exact hMF_le.trans (mul_le_mul_of_nonneg_right h640 (by positivity))
                · have hCls_le : (ClsCol.card : ℝ) ≤
                      C_cls_base * (k : ℝ) *
                        (2 : ℝ) ^ ((H * ρ - t * d_r + 2 * H * len - 2 * t * (δ - d_r) -
                          A_w * len + a_w * b + max 0 (ρ + d_r - β) + ε * ρ) * (k : ℝ)) :=
                    shell_close_col_bound hc (by omega) hrL hDr_pos hDsuf_pos hDsuf_odd
                      hDr_rpow hDsuf_rpow hρ_pos hr_lt hL_le hL_ge hb0 rfl hck_le_2k hP_card
                      (fun p hp => by
                        have hpf := Finset.mem_filter.mp hp
                        have hpCol := Finset.mem_filter.mp hpf.1
                        have hp1A := (Finset.mem_product.mp hpCol.1).1
                        have hp2A := (Finset.mem_product.mp hpCol.1).2
                        exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp1A).1).1,
                          (Finset.mem_filter.mp (Finset.mem_filter.mp hp2A).1).1,
                          hmodP _ hp1A, (Finset.mem_filter.mp hp1A).2, (Finset.mem_filter.mp hp2A).2,
                          hA_Dsuf _ hp1A, hA_Dsuf _ hp2A, hpf.2, hpCol.2⟩)
                  have hMC_le : (Menu.card : ℝ) * (ClsCol.card : ℝ) ≤
                      (10 * C_cls_base) * (k : ℝ) * (2 : ℝ) ^ ((2 * H - 2 * g) * (k : ℝ)) := by
                    have hprod := mul_le_mul hmenu_card hCls_le (Nat.cast_nonneg _) (by positivity)
                    have hexp : (H * β + t * δ + qε) * (k : ℝ) +
                        (H * ρ - t * d_r + 2 * H * len - 2 * t * (δ - d_r) -
                          A_w * len + a_w * b + max 0 (ρ + d_r - β) + ε * ρ) * (k : ℝ) ≤
                        (2 * H - 2 * g) * (k : ℝ) := by
                      have hN2 : 2 * g < H * (ρ - β) + t * (δ - d_r) - max 0 (ρ + d_r - β) +
                          len * A_w - a_w * b - ε * ρ - qε := by
                        change g < (H * (ρ - β) + t * (δ - d_r) - max 0 (ρ + d_r - β) +
                          len * A_w - a_w * b - ε * ρ - qε) / 2 at hN_gt
                        have := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hN_gt
                        linarith only [this]
                      have hid : (H * β + t * δ + qε) + (H * ρ - t * d_r + 2 * H * len - 2 * t * (δ - d_r) -
                          A_w * len + a_w * b + max 0 (ρ + d_r - β) + ε * ρ) =
                          2 * H - (H * (ρ - β) + t * (δ - d_r) - max 0 (ρ + d_r - β) +
                            len * A_w - a_w * b - ε * ρ - qε) := by dsimp [len]; ring
                      have hsum : (H * β + t * δ + qε) + (H * ρ - t * d_r + 2 * H * len - 2 * t * (δ - d_r) -
                          A_w * len + a_w * b + max 0 (ρ + d_r - β) + ε * ρ) ≤ 2 * H - 2 * g := by
                        linarith only [hN2, hid]
                      have hm := mul_le_mul_of_nonneg_right hsum hk_pos.le
                      rwa [add_mul] at hm
                    calc (Menu.card : ℝ) * (ClsCol.card : ℝ)
                        ≤ 10 * (2 : ℝ) ^ ((H * β + t * δ + qε) * (k : ℝ)) *
                            (C_cls_base * (k : ℝ) * (2 : ℝ) ^ ((H * ρ - t * d_r + 2 * H * len - 2 * t * (δ - d_r) -
                              A_w * len + a_w * b + max 0 (ρ + d_r - β) + ε * ρ) * (k : ℝ))) := hprod
                      _ = (10 * C_cls_base) * (k : ℝ) * (2 : ℝ) ^ ((H * β + t * δ + qε) * (k : ℝ) +
                            (H * ρ - t * d_r + 2 * H * len - 2 * t * (δ - d_r) -
                              A_w * len + a_w * b + max 0 (ρ + d_r - β) + ε * ρ) * (k : ℝ)) := by
                          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring
                      _ ≤ (10 * C_cls_base) * (k : ℝ) * (2 : ℝ) ^ ((2 * H - 2 * g) * (k : ℝ)) :=
                          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by positivity)
                  have hCol_cast : (Col.card : ℝ) = (FarCol.card : ℝ) + (ClsCol.card : ℝ) := by exact_mod_cast hCol_split
                  have htot_coeff : 640 + 10 * C_cls_base * (k : ℝ) ≤ (C_sl * (k : ℝ)) ^ 2 := by
                    have h64 : (640 : ℝ) ≤ C_sl ^ 2 := by linarith only [hCsl_sq, le_max_left (64 : ℝ) C_cls_base]
                    have hcls : 10 * C_cls_base ≤ C_sl ^ 2 := by linarith only [hCsl_sq, le_max_right (64 : ℝ) C_cls_base]
                    have hk100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_100
                    have h2k : (2 : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 2 := by
                      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hk100]) hk_pos.le
                    have hsum_k : (1 : ℝ) + (k : ℝ) ≤ (k : ℝ) ^ 2 := by linarith only [hk100, h2k]
                    have hprod_le : 640 + 10 * C_cls_base * (k : ℝ) ≤ C_sl ^ 2 * (1 + (k : ℝ)) := by
                      rw [mul_add, mul_one]
                      exact add_le_add h64 (mul_le_mul_of_nonneg_right hcls hk_pos.le)
                    have hprod2 : C_sl ^ 2 * (1 + (k : ℝ)) ≤ C_sl ^ 2 * (k : ℝ) ^ 2 :=
                      mul_le_mul_of_nonneg_left hsum_k (sq_nonneg C_sl)
                    exact (hprod_le.trans hprod2).trans_eq (mul_pow C_sl (k : ℝ) 2).symm
                  rw [hCol_cast, mul_add, mul_pow, hpow2]
                  calc (Menu.card : ℝ) * (FarCol.card : ℝ) + (Menu.card : ℝ) * (ClsCol.card : ℝ)
                      ≤ 640 * (2 : ℝ) ^ ((2 * H - 2 * g) * (k : ℝ)) +
                          (10 * C_cls_base) * (k : ℝ) * (2 : ℝ) ^ ((2 * H - 2 * g) * (k : ℝ)) := add_le_add hMF_le hMC_le
                    _ = (640 + 10 * C_cls_base * (k : ℝ)) * (2 : ℝ) ^ ((2 * H - 2 * g) * (k : ℝ)) := by ring
                    _ ≤ (C_sl * (k : ℝ)) ^ 2 * (2 : ℝ) ^ ((2 * H - 2 * g) * (k : ℝ)) :=
                        mul_le_mul_of_nonneg_right htot_coeff (by positivity)
              have hCS : (A.card : ℝ) ^ 2 ≤ (Menu.card : ℝ) * (Col.card : ℝ) := by
                have h := card_sq_le_card_mul_collisions A Menu fMenu
                  (fun n hn => hmenu_mem n (Finset.mem_filter.mp hn).1)
                exact_mod_cast h
              exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) (hCS.trans hCol_le)
            · rw [Finset.not_nonempty_iff_eq_empty.mp hA_ne, Finset.card_empty, Nat.cast_zero]
              positivity
          have hSl_part : Sl ⊆ DrSet.biUnion (fun Dr => Sl.filter (fun n => decMultC c r n = Dr)) := by
            intro n hn
            exact Finset.mem_biUnion.mpr ⟨decMultC c r n, Finset.mem_image_of_mem _ hn,
              Finset.mem_filter.mpr ⟨hn, rfl⟩⟩
          have hSl_nat : Sl.card ≤ ∑ Dr ∈ DrSet, (Sl.filter (fun n => decMultC c r n = Dr)).card :=
            (Finset.card_le_card hSl_part).trans Finset.card_biUnion_le
          calc (Sl.card : ℝ)
              ≤ ∑ Dr ∈ DrSet, ((Sl.filter (fun n => decMultC c r n = Dr)).card : ℝ) := by exact_mod_cast hSl_nat
            _ ≤ ∑ _Dr ∈ DrSet, (C_sl * (k : ℝ) * (2 : ℝ) ^ ((H - g) * (k : ℝ))) := Finset.sum_le_sum hsub_Dr
            _ = (DrSet.card : ℝ) * (C_sl * (k : ℝ) * (2 : ℝ) ^ ((H - g) * (k : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((2 * k + 1) * (k + 1) * (k + 1) : ℕ) * (C_sl * (k : ℝ) * (2 : ℝ) ^ ((H - g) * (k : ℝ))) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hDr_card) (by positivity)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSl_ne, Finset.card_empty, Nat.cast_zero]
        positivity
    have hSk_part : Sk ⊆ ((Finset.univ : Finset (Fin 5)) ×ˢ DkSet).biUnion
        (fun p => Sk.filter (fun n => chartOf n = p.1 ∧ decMultC c k n = p.2)) := by
      intro n hn
      exact Finset.mem_biUnion.mpr ⟨(chartOf n, decMultC c k n),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hn⟩,
        Finset.mem_filter.mpr ⟨hn, rfl, rfl⟩⟩
    have hSk_nat : Sk.card ≤ ∑ p ∈ (Finset.univ : Finset (Fin 5)) ×ˢ DkSet,
        (Sk.filter (fun n => chartOf n = p.1 ∧ decMultC c k n = p.2)).card :=
      (Finset.card_le_card hSk_part).trans Finset.card_biUnion_le
    have hSk_sum : (Sk.card : ℝ) ≤
        5 * (((2 * k + 1) * (k + 1) * (k + 1) : ℕ) : ℝ) ^ 2 *
          (C_sl * (k : ℝ)) * (2 : ℝ) ^ ((H - g) * (k : ℝ)) := by
      calc (Sk.card : ℝ)
          ≤ ∑ p ∈ (Finset.univ : Finset (Fin 5)) ×ˢ DkSet,
              ((Sk.filter (fun n => chartOf n = p.1 ∧ decMultC c k n = p.2)).card : ℝ) := by exact_mod_cast hSk_nat
        _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin 5)) ×ˢ DkSet,
              (((2 * k + 1) * (k + 1) * (k + 1) : ℕ) * (C_sl * (k : ℝ) * (2 : ℝ) ^ ((H - g) * (k : ℝ)))) :=
            Finset.sum_le_sum (fun p hp => hslice_Dk p.1 p.2 (Finset.mem_product.mp hp).2)
        _ = (5 * (DkSet.card : ℝ)) *
              (((2 * k + 1) * (k + 1) * (k + 1) : ℕ) * (C_sl * (k : ℝ) * (2 : ℝ) ^ ((H - g) * (k : ℝ)))) := by
            rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        _ ≤ (5 * (((2 * k + 1) * (k + 1) * (k + 1) : ℕ) : ℝ)) *
              (((2 * k + 1) * (k + 1) * (k + 1) : ℕ) * (C_sl * (k : ℝ) * (2 : ℝ) ^ ((H - g) * (k : ℝ)))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hDk_card) (by norm_num)) (by positivity)
        _ = _ := by ring
    have hpoly_le : 5 * (((2 * k + 1) * (k + 1) * (k + 1) : ℕ) : ℝ) ^ 2 * (C_sl * (k : ℝ)) ≤
        (5 * 3 * 3 * 2 ^ 4 * C_sl) * (k : ℝ) ^ (7 : ℝ) := by
      have h2k1 : ((2 * k + 1 : ℕ) : ℝ) ≤ 3 * (k : ℝ) := by
        have : 2 * k + 1 ≤ 3 * k := by omega
        exact_mod_cast this
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        have : k + 1 ≤ 2 * k := by omega
        exact_mod_cast this
      have hprod : (((2 * k + 1) * (k + 1) * (k + 1) : ℕ) : ℝ) ≤ 3 * 2 * 2 * (k : ℝ) ^ 3 := by
        push_cast
        have h1 := mul_le_mul (mul_le_mul h2k1 hk1 (by positivity) (by positivity)) hk1 (by positivity) (by positivity)
        push_cast at h1
        have hr : (3 * (k : ℝ)) * (2 * (k : ℝ)) * (2 * (k : ℝ)) = 3 * 2 * 2 * (k : ℝ) ^ 3 := by ring
        exact h1.trans_eq hr
      have hsq := pow_le_pow_left₀ (by positivity) hprod 2
      have hpow7 : (k : ℝ) ^ (7 : ℝ) = ((k : ℝ) ^ 3) ^ 2 * (k : ℝ) := by
        rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [hpow7]
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 5)) (by positivity : 0 ≤ C_sl * (k : ℝ))
      have hr : 5 * (3 * 2 * 2 * (k : ℝ) ^ 3) ^ 2 * (C_sl * (k : ℝ)) =
          (5 * 3 * 3 * 2 ^ 4 * C_sl) * (((k : ℝ) ^ 3) ^ 2 * (k : ℝ)) := by ring
      exact hmul.trans_eq hr
    have habs_lt := hk_abs k hk_a
    have hgap_eq : (H - g) * (k : ℝ) =
        -gap * (k : ℝ) + (1 - 52334 / 10 ^ 7 - 1 / 10 ^ 8 : ℝ) * (k : ℝ) := by
      dsimp [gap, H]; ring
    calc (Sk.card : ℝ)
        ≤ ((5 * 3 * 3 * 2 ^ 4 * C_sl) * (k : ℝ) ^ (7 : ℝ)) * (2 : ℝ) ^ ((H - g) * (k : ℝ)) :=
          hSk_sum.trans (mul_le_mul_of_nonneg_right hpoly_le (by positivity))
      _ = ((5 * 3 * 3 * 2 ^ 4 * C_sl) * (k : ℝ) ^ (7 : ℝ) * (2 : ℝ) ^ (-gap * (k : ℝ))) *
            (2 : ℝ) ^ ((1 - 52334 / 10 ^ 7 - 1 / 10 ^ 8 : ℝ) * (k : ℝ)) := by
          rw [hgap_eq, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring
      _ ≤ 1 * (2 : ℝ) ^ ((1 - 52334 / 10 ^ 7 - 1 / 10 ^ 8 : ℝ) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right habs_lt.le (by positivity)
      _ = _ := one_mul _
  exact ⟨⟨k₀, hshell_bound⟩, shell_dyadic_sum_bound hc hshell_bound⟩

/-- **Theorem 1 (`thm:main`, Ineffective Two-Window Stopping-Time Bound for Decimal Ouroboros):**
Conditional solely on `SchlickeweiFivePlaceSubspace`:
1. For all sufficiently large `k`, `|S_k| ≤ 2^((1 - 0.0052334 - 10⁻⁸) k)`.
2. There exists `C > 0` such that `N_T(X) ≤ C · X^0.9947666` for all natural numbers `X ≥ 1`. -/
theorem ouroboros_two_window_main
    (hsub : SchlickeweiFivePlaceSubspace) :
    (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ((shellSurvivors k).card : ℝ) ≤
        (2 : ℝ) ^ ((1 - 52334 / 10 ^ 7 - 1 / 10 ^ 8 : ℝ) * (k : ℝ))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (N_T X : ℝ) ≤ C * (X : ℝ) ^ (9947666 / 10 ^ 7 : ℝ)) :=
  ouroboros_Tc_two_window_bound hsub 1 (by decide)

end OuroborosTwoWindow
