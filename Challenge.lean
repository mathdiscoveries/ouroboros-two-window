/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Int.Interval

/-!
# Palomar Challenge Specification for `OuroborosTwoWindow`

Standalone Mathlib-only specification of all 36 main and supporting theorems formalizing Paper 2
(*Two-Window Passage and Correlated 2-Adic Carry Coupling for Decimal Ouroboros*). The 53 public
tactic-free pure term-mode definitions below match the corresponding declarations in
`OuroborosTwoWindow/Defs.lean`, and the 36 theorem statements match the proved declarations
re-exported by `Solution.lean` (`comparator.json` compares all 36 theorems and selects no
standalone definitions).

All 33 unconditional theorems require zero external hypotheses; the remaining 3 asymptotic
theorems (`five_place_wrap_separation`, `ouroboros_two_window_main`, and
`ouroboros_Tc_two_window_bound`) are parameterized explicitly by `SchlickeweiFivePlaceSubspace`
(Schlickewei 1992, Compositio Math. 82, eqs. (1.3)-(1.5) at `S = {∞, 2, 3, 5, 7}` — never
axiomatized).
-/

@[expose] public section

namespace OuroborosTwoWindow

/-! ## Public Definitions (Pure Term-Mode) -/

/-- Odd branch multiplier `a_c ∈ {5, 1, 7, 3, 9}` associated with chart `c ∈ Fin 5`. -/
def oddDigit (c : Fin 5) : ℕ :=
  if c.val % 2 = 1 then c.val else c.val + 5

/-- Even-branch child chart `3c mod 5` (since `2⁻¹ ≡ 3 (mod 5)`). -/
def evenChart (c : Fin 5) : Fin 5 :=
  ⟨(3 * c.val) % 5, Nat.mod_lt _ (Nat.zero_lt_succ 4)⟩

/-- Odd-branch child chart `3(a_c · c + 1) mod 5`. -/
def oddChart (c : Fin 5) : Fin 5 :=
  ⟨(3 * (oddDigit c * c.val + 1)) % 5, Nat.mod_lt _ (Nat.zero_lt_succ 4)⟩

/-- Transition chart for parity bit `b` (`false` = even, `true` = odd). -/
def stepChart (c : Fin 5) (b : Bool) : Fin 5 :=
  if b then oddChart c else evenChart c

/-- Branch multiplier: `1` on even steps, `oddDigit c` on odd steps. -/
def branchMult (c : Fin 5) (b : Bool) : ℕ :=
  if b then oddDigit c else 1

/-- Chart index `n mod 5` of a natural number. -/
def chartOf (n : ℕ) : Fin 5 :=
  ⟨n % 5, Nat.mod_lt n (Nat.zero_lt_succ 4)⟩

/-- Base-10 Ouroboros shortcut map: `n / 2` if `n` is even, `((n % 10) * n + 1) / 2` if `n` is odd. -/
def T10 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else ((n % 10) * n + 1) / 2

/-- Parity bit `n mod 2` (`false` = even, `true` = odd). -/
def decStepParity (n : ℕ) : Bool :=
  n % 2 == 1

/-- Length-`k` parity word along the `T10` orbit of `n`. -/
def decParityWord (k n : ℕ) : Fin k → Bool :=
  fun j => decStepParity (T10^[j.val] n)

/-- Product of odd branch multipliers over the first `k` shortcut steps of `n`. -/
def decMult : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n =>
      decMult k n * branchMult (chartOf (T10^[k] n)) (decStepParity (T10^[k] n))

/-- Additive affine offset `B_k(n)` in `2^k · T10^[k](n) = decMult k n · n + decOffset k n`. -/
def decOffset : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n =>
      decOffset k n * branchMult (chartOf (T10^[k] n)) (decStepParity (T10^[k] n)) +
        if decStepParity (T10^[k] n) then 2 ^ k else 0

/-- Terminal chart after following bit list `w` from initial chart `c`. -/
def wordChart : Fin 5 → List Bool → Fin 5
  | c, [] => c
  | c, b :: bs => wordChart (stepChart c b) bs

/-- Multiplier product along bit list `w` from initial chart `c`. -/
def wordMult : Fin 5 → List Bool → ℕ
  | _, [] => 1
  | c, b :: bs => branchMult c b * wordMult (stepChart c b) bs

/-- Unnormalized 5-chart transfer row sum `v(evenChart c) + a_c^t · v(oddChart c)` (before the `(1 / 2) · 2^(-t)` factor entering `perronRadius`). -/
noncomputable def perronRowSum (v : Fin 5 → ℝ) (t : ℝ) (c : Fin 5) : ℝ :=
  v (evenChart c) + (oddDigit c : ℝ) ^ t * v (oddChart c)

/-- Normalized Perron edge probability `P_{v,t}(c, b)`. -/
noncomputable def perronProb (v : Fin 5 → ℝ) (t : ℝ) (c : Fin 5) (b : Bool) : ℝ :=
  (if b then (oddDigit c : ℝ) ^ t * v (oddChart c) else v (evenChart c)) / perronRowSum v t c

/-- Word probability under any chart transition law `P : Fin 5 → Bool → ℝ`. -/
def lawWordProb (P : Fin 5 → Bool → ℝ) : Fin 5 → List Bool → ℝ
  | _, [] => 1
  | c, b :: bs => P c b * lawWordProb P (stepChart c b) bs

/-- Sum of `w^{d_H}` weighted by two independent Markov chart laws over all `L`-step pairs. -/
def pairedMismatchMGF (P : Fin 5 → Bool → ℝ) (w : ℝ) : ℕ → Fin 5 → Fin 5 → ℝ
  | 0, _, _ => 1
  | L + 1, c₁, c₂ =>
      P c₁ false * P c₂ false * pairedMismatchMGF P w L (evenChart c₁) (evenChart c₂) +
      P c₁ true * P c₂ true * pairedMismatchMGF P w L (oddChart c₁) (oddChart c₂) +
      w * (P c₁ false * P c₂ true * pairedMismatchMGF P w L (evenChart c₁) (oddChart c₂) +
           P c₁ true * P c₂ false * pairedMismatchMGF P w L (oddChart c₁) (evenChart c₂))

/-- Positive integer-valued test vector approximating the Perron eigenvector at suffix tilt `u = 3 / 25` (`check_decimal_suffix_tilt.py`); `suffixProb` is the exact row-normalized transition law generated by this test vector. -/
def suffixVec (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 100000000000000
  | 1 => 82437269671469
  | 2 => 96380703789991
  | 3 => 96103990558152
  | _ => 94048584644733

def suffixVecR (c : Fin 5) : ℝ := (suffixVec c : ℝ)

/-- Exact row-normalized edge probability `P_{v,u}(c, b)` generated by the test vector `suffixVecR` at `u = 3 / 25`. -/
noncomputable def suffixProb (c : Fin 5) (b : Bool) : ℝ :=
  perronProb suffixVecR (3 / 25 : ℝ) c b

/-- Canonical index in `Fin 15` for the unordered chart pair `{i, j}` (`0 ≤ i ≤ j < 5`). -/
def pairIdx (i j : Fin 5) : Fin 15 :=
  let lo := min i.val j.val
  let hi := max i.val j.val
  match lo, hi with
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 2
  | 0, 3 => 3
  | 0, 4 => 4
  | 1, 1 => 5
  | 1, 2 => 6
  | 1, 3 => 7
  | 1, 4 => 8
  | 2, 2 => 9
  | 2, 3 => 10
  | 2, 4 => 11
  | 3, 3 => 12
  | 3, 4 => 13
  | _, _ => 14

/-- Exact 60-state positive integer potential `V({i, j}, s, f)` from
`check_decimal_carry_coupling.py` (columns `(s, f) = (1, 0), (1, 1), (3, 0), (3, 1)`). -/
def carryPotential (p : Fin 15) (sIsThree flip : Bool) : ℕ :=
  let col : ℕ := (if sIsThree then 2 else 0) + (if flip then 1 else 0)
  match p.val, col with
  | 0, 0  => 1000000000000 | 0, 1  => 1000030915383 | 0, 2  => 1002194033518 | 0, _  => 1001411933237
  | 1, 0  => 998420767121  | 1, 1  => 1003841948762 | 1, 2  => 1001233912786 | 1, _  => 1004180194814
  | 2, 0  => 1000667020395 | 2, 1  => 993684235756  | 2, 2  => 999488762241  | 2, _  => 994472673301
  | 3, 0  => 1001842864825 | 3, 1  => 999971938877  | 3, 2  => 1002289630605 | 3, _  => 999719947341
  | 4, 0  => 999666639044  | 4, 1  => 1001418535839 | 4, 2  => 1002927950011 | 4, _  => 1001772256188
  | 5, 0  => 1000000000000 | 5, 1  => 999951730499  | 5, 2  => 1003937998970 | 5, _  => 1005188984454
  | 6, 0  => 991543401876  | 6, 1  => 1001088407850 | 6, 2  => 994455017926  | 6, _  => 1003053305853
  | 7, 0  => 998911457148  | 7, 1  => 1002744837926 | 7, 2  => 999593603917  | 7, _  => 1006069993603
  | 8, 0  => 997461007541  | 8, 1  => 1001927320177 | 8, 2  => 1001659508863 | 8, _  => 1006667557482
  | 9, 0  => 1000000000000 | 9, 1  => 982341012346  | 9, 2  => 1003377182078 | 9, _  => 983452855986
  | 10, 0 => 999171744211  | 10, 1 => 993675552855  | 10, 2 => 1002419928845 | 10, _ => 992726981027
  | 11, 0 => 998046760909  | 11, 1 => 992980717557  | 11, 2 => 1000368638613 | 11, _ => 995984230325
  | 12, 0 => 1000000000000 | 12, 1 => 999751443052  | 12, 2 => 1002864249962 | 12, _ => 998822291274
  | 13, 0 => 1001114872082 | 13, 1 => 997740643477  | 13, 2 => 999979409791  | 13, _ => 1002843095801
  | _, 0  => 1000000000000 | _, 1  => 996934925530  | _, 2  => 1004332039795 | _, _  => 1003676510119

def carryVMin : ℕ := 982341012346

def carryVMax : ℕ := 1006667557482

/-- Child tracked slope `s' = (s · B · A) mod 4` encoded as `Bool` (`false` = 1, `true` = 3). -/
def carryNextS (i j : Fin 5) (sIsThree flip a : Bool) : Bool :=
  let b := xor a flip
  let s : ℕ := if sIsThree then 3 else 1
  let A := branchMult i a
  let B := branchMult j b
  (s * B * A) % 4 == 3

/-- Child tracked offset parity `f' = ((B · o + b - s' · a) / 2) mod 2` for lift
`o = (if flip then 1 else 0) + (if oHigh then 2 else 0)`. -/
def carryNextF (i j : Fin 5) (sIsThree flip oHigh a : Bool) : Bool :=
  let b := xor a flip
  let s : ℤ := if sIsThree then 3 else 1
  let o : ℤ := (if flip then 1 else 0) + (if oHigh then 2 else 0)
  let A : ℤ := (branchMult i a : ℤ)
  let B : ℤ := (branchMult j b : ℤ)
  let s' : ℤ := (s * B * A) % 4
  let aZ : ℤ := if a then 1 else 0
  let bZ : ℤ := if b then 1 else 0
  ((B * o + bZ - s' * aZ) / 2) % 2 == 1

/-- A depth-`L` shared-carry lift tree: at each internal node, picks a single lift bit
`oHigh : Bool` shared by BOTH binary children (`a = false` and `a = true`), and continues
inductively in both subtrees. -/
inductive CarryTree : ℕ → Type
  | leaf : CarryTree 0
  | node {L : ℕ} (oHigh : Bool) (left right : CarryTree L) : CarryTree (L + 1)

/-- Mismatch-weighted geometric-mean path sum under the fixed suffix test-vector law
`suffixProb := perronProb suffixVecR (3 / 25)` over all `2^L` leaves of a shared-carry tree
(one shared high lift bit `oHigh` per parent node), weighting each mismatch by
`z = 1.002064` (`1002064 / 10^6`). -/
noncomputable def carryTreeSum :
    {L : ℕ} → Fin 5 → Fin 5 → Bool → Bool → CarryTree L → ℝ
  | 0, _, _, _, _, .leaf => 1
  | _ + 1, i, j, s, f, .node oH l r =>
      (if f then (1002064 / 10 ^ 6 : ℝ) else 1) *
        (Real.sqrt (suffixProb i false * suffixProb j (xor false f)) *
          carryTreeSum (stepChart i false) (stepChart j (xor false f))
            (carryNextS i j s f false) (carryNextF i j s f oH false) l +
         Real.sqrt (suffixProb i true * suffixProb j (xor true f)) *
          carryTreeSum (stepChart i true) (stepChart j (xor true f))
            (carryNextS i j s f true) (carryNextF i j s f oH true) r)

/-- Positive integer-valued test vector approximating the Perron eigenvector at base tilt `t = 122 / 1129` (`decimal-rate/check.py`, scale `10^{18}`); `baseProb` is the exact row-normalized transition law generated by this test vector. -/
def baseVec (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 1000000000000000000
  | 1 => 840367291052076529
  | 2 => 965799935875253463
  | 3 => 964608531727969389
  | _ => 945775918322128461

def baseVecR (c : Fin 5) : ℝ := (baseVec c : ℝ)

/-- Exact row-normalized edge probability `P_{v,t}(c, b)` generated by the test vector `baseVecR` at `t = 122 / 1129`. -/
noncomputable def baseProb (c : Fin 5) (b : Bool) : ℝ :=
  perronProb baseVecR (122 / 1129 : ℝ) c b

/-- Numerator of the refined one-window Perron row ratio upper bound `R_* = refinedRowRatioNum / refinedRowRatioDen`. -/
def refinedRowRatioNum : ℕ := 471195504462776601760919106403375529

def refinedRowRatioDen : ℕ := 472887959161064230500000000000000000

/-- Certified `10^{12}`-scaled odd probability lower bounds at `t = 122 / 1129`
(`check_decimal_bellman.py`). -/
def baseOddLower12 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 534416317135
  | 1 => 465583682864
  | 2 => 594883698172
  | 3 => 543506178170
  | _ => 524558954880

def baseBranchLo12 (c : Fin 5) (b : Bool) : ℕ :=
  if b then baseOddLower12 c else 10 ^ 12 - baseOddLower12 c - 1

def baseBranchHi12 (c : Fin 5) (b : Bool) : ℕ :=
  if b then baseOddLower12 c + 1 else 10 ^ 12 - baseOddLower12 c

/-- Primal 15-state positive symmetric chart-pair potential at `t = 122 / 1129`, `z = 1.00088819`
(`check_decimal_bellman.py`). -/
def bellmanPrimalPot (p : Fin 15) : ℕ :=
  match p.val with
  | 0  => 1000000000000
  | 1  => 1001663271580
  | 2  => 998948077656
  | 3  => 1000153952344
  | 4  => 1000244124387
  | 5  => 1000000000000
  | 6  => 999112334730
  | 7  => 1001487903933
  | 8  => 1001209880598
  | 9  => 1000000000000
  | 10 => 999173724040
  | 11 => 998027648275
  | 12 => 1000000000000
  | 13 => 999788890711
  | _  => 1000000000000

/-- Exact Collatz–Wielandt spectral radius of the normalized 5-chart transfer matrix
`M_t = (1 / 2) · 2^(-t) · M_t^{raw}` (where `perronRowSum v t` is the unnormalized action `M_t^{raw} v`):
`perronRadius t = inf_{v > 0} max_{c ∈ Fin 5} ((1 / 2) · 2^(-t) · perronRowSum v t c) / v c`
(note `perronRadius 0 = 1`, whereas the unnormalized `M_0^{raw}` has spectral radius `2`). -/
noncomputable def perronRadius (t : ℝ) : ℝ :=
  sInf { R : ℝ | ∃ v : Fin 5 → ℝ, (∀ c, 0 < v c) ∧
    ∀ c, (1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * perronRowSum v t c ≤ R * v c }

/-- Exact one-window Perron–Frobenius pressure ceiling `σ₁₀ = -log_2 (inf_{t > 0} ρ(M_t))`. -/
noncomputable def sigma10 : ℝ :=
  -Real.logb 2 (sInf { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = perronRadius t })

/-- Binary Shannon entropy `H_2(p) = -p log_2(p) - (1 - p) log_2(1 - p)`. -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  p * (-Real.logb 2 p) + (1 - p) * (-Real.logb 2 (1 - p))

/-- Odd-offset decimal Ouroboros shortcut map `T_c(n) = n / 2` (`n` even),
`((n % 10) * n + c) / 2` (`n` odd; for `c ≡ 1 (mod 10)`, multiplication by `c` preserves parity and
last digit and thus conjugates `T_1` onto the invariant subset `cℕ`, where `T_c(n) = c * T_1(n / c)`;
for `c > 1` this scaling map only covers `cℕ`, while at `c = 1`, `Tc 1 = T10`). -/
def Tc (c n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else ((n % 10) * n + c) / 2

/-- Length-`k` parity word along the `Tc c` orbit of `n`. -/
def decParityWordC (c k n : ℕ) : Fin k → Bool :=
  fun j => decStepParity ((Tc c)^[j.val] n)

/-- Product of odd branch multipliers along the first `k` steps of `Tc c`. -/
def decMultC (c : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n =>
      decMultC c k n * branchMult (chartOf ((Tc c)^[k] n)) (decStepParity ((Tc c)^[k] n))

/-- Unscaled affine offset `B_k(n)`; if `c ≡ 1 (mod 10)`, then `2^k · (Tc c)^[k] n = decMultC c k n · n + c · decOffsetC c k n`. -/
def decOffsetC (c : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n =>
      decOffsetC c k n * branchMult (chartOf ((Tc c)^[k] n)) (decStepParity ((Tc c)^[k] n)) +
        if decStepParity ((Tc c)^[k] n) then 2 ^ k else 0

/-- Normalized `p`-adic absolute value `|x|_p = p^{-v_p(x)}` for nonzero `x : ℤ`, and `0` at `0`. -/
noncomputable def padicAbs (p : ℕ) (x : ℤ) : ℝ :=
  if x = 0 then 0 else ((p : ℝ) ^ padicValNat p x.natAbs)⁻¹

/-- Five-place `{∞, 2, 3, 5, 7}` linear-form product of `(X, Z)`:
`|X - Z| · |Z| · ∏_{p ∈ {2, 3, 5, 7}} |X · Z|_p`. -/
noncomputable def fivePlaceProduct (X Z : ℤ) : ℝ :=
  |(X : ℝ) - (Z : ℝ)| * |(Z : ℝ)| *
    padicAbs 2 (X * Z) * padicAbs 3 (X * Z) * padicAbs 5 (X * Z) * padicAbs 7 (X * Z)

/-- Explicit external-literature hypothesis: Schlickewei's five-place Subspace Theorem at
`S = {∞, 2, 3, 5, 7}` (H. P. Schlickewei, *The quantitative Subspace Theorem for number fields*,
Compositio Math. 82 (1992), no. 3, 245–273, eqs. (1.3)–(1.5)), with linear forms `(X - Z, Z)` at
`∞` and `(X, Z)` at each finite place `p ∈ {2, 3, 5, 7}`.
Declared as a parameterless `def : Prop` (never an axiom). -/
def SchlickeweiFivePlaceSubspace : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ (H₀ : ℝ) (R : ℕ) (slopes : Fin R → ℚ),
      ∀ x z : ℤ, Int.gcd x z = 1 → x ≠ 0 → z ≠ 0 → x ≠ z →
        H₀ ≤ max |(x : ℝ)| |(z : ℝ)| →
        fivePlaceProduct x z < ((x : ℝ) ^ 2 + (z : ℝ) ^ 2) ^ (-δ / 2) →
        ∃ i : Fin R, (z : ℚ) / (x : ℚ) = slopes i

/-- Predicate that `D : ℕ` is a positive `{3, 5, 7}`-smooth odd integer. -/
def IsSmooth357 (D : ℕ) : Prop :=
  0 < D ∧ ∀ p : ℕ, p.Prime → p ∣ D → p = 3 ∨ p = 5 ∨ p = 7

/-- Dyadic-shell two-window survivor set `S_{c,k}` for `Tc c`:
`{n ∈ [2^k, 2^(k+1)) : ∀ j ≤ k + k / 2, 2^((1 - 10⁻⁹) j) ≤ decMultC c j n}`. -/
noncomputable def shellSurvivorsC (c k : ℕ) : Finset ℕ :=
  letI : DecidablePred (fun n => ∀ j : ℕ, j ≤ k + k / 2 →
      (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 9) * (j : ℝ)) ≤ (decMultC c j n : ℝ)) := Classical.decPred _
  (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
    (fun n => ∀ j : ℕ, j ≤ k + k / 2 →
      (2 : ℝ) ^ ((1 - (1 : ℝ) / 10 ^ 9) * (j : ℝ)) ≤ (decMultC c j n : ℝ))

/-- Base-10 dyadic-shell survivor set `S_k = S_{1,k}` (Theorem 1). -/
noncomputable def shellSurvivors (k : ℕ) : Finset ℕ :=
  shellSurvivorsC 1 k

/-- Never-dropping predicate for `Tc c`: `(Tc c)^[j] n ≥ n` for all `j ≥ 0`. -/
def NeverDropsC (c n : ℕ) : Prop :=
  ∀ j : ℕ, n ≤ (Tc c)^[j] n

/-- Cumulative never-dropping count `N_{T_c}(X) = #{1 ≤ n ≤ X : ∀ j, n ≤ (Tc c)^[j] n}`. -/
noncomputable def N_Tc (c X : ℕ) : ℕ :=
  letI : DecidablePred (NeverDropsC c) := Classical.decPred (NeverDropsC c)
  ((Finset.Icc 1 X).filter (NeverDropsC c)).card

/-- Base-10 cumulative infinite stopping-time count `N_T(X) = N_{T_1}(X)`. -/
noncomputable def N_T (X : ℕ) : ℕ :=
  N_Tc 1 X

/-! ## Compared Theorems (36) -/

/-- **Exact `k`-step decimal affine formula:**
`2^k · T10^[k](n) = decMult k n · n + decOffset k n`. -/
theorem two_pow_mul_iterate_T10 (k n : ℕ) :
    2 ^ k * T10^[k] n = decMult k n * n + decOffset k n := by
  sorry

/-- **Lemma 13(b) (`lem:affine-identity`):** Exact rational intercept expansion
`B_k(n) / D_k(n) = ∑_{0 ≤ r < k, a_r(n) = 1} 2^r / D_{r+1}(n)`. -/
theorem decOffset_div_decMult_eq_sum (k n : ℕ) :
    (decOffset k n : ℝ) / (decMult k n : ℝ) =
      ∑ r ∈ Finset.range k,
        if decStepParity (T10^[r] n) then (2 : ℝ) ^ r / (decMult (r + 1) n : ℝ) else 0 := by
  sorry

/-- **Sibling translation parity flip:** shifting `n ↦ n + 5 · 2^j` preserves chart and
steps `0, …, j - 1` and flips step `j` (because `5 · decMult j n` is odd). -/
theorem sibling_T10_parity_flip (j n : ℕ) :
    T10^[j] (n + 5 * 2 ^ j) = T10^[j] n + 5 * decMult j n ∧
    decStepParity (T10^[j] (n + 5 * 2 ^ j)) = !(decStepParity (T10^[j] n)) := by
  sorry

/-- **Exact Base-10 Coding Bijection Modulo `5 · 2^k`:**
The map `x ↦ (chartOf x, decParityWord k x)` is a bijection `Fin (5 · 2^k) ≃ Fin 5 × (Fin k → Bool)`. -/
theorem decimal_coding_bijective (k : ℕ) :
    Function.Bijective (fun x : Fin (5 * 2 ^ k) => (chartOf x.val, decParityWord k x.val)) := by
  sorry

/-- **Base-10 multiplier product non-uniqueness (`decimal-rate/README.md`):**
Unlike classical Collatz (where odd-step count fixes `3^s`), starting from chart `0`, the two
3-bit words `011` and `101` both have 2 odd steps yet distinct products `15 ≠ 45`. -/
theorem decimal_two_odd_product_nonunique :
    wordMult (0 : Fin 5) [false, true, true] = 15 ∧
    wordMult (0 : Fin 5) [true, false, true] = 45 := by
  sorry

/-- **Lemma 15(a) (`lem:intercept-floor`):** Under the prefix multiplier floor `D_r(n) ≥ 2^{(1 - ε) r}` (`0 ≤ r ≤ j`)
with `ε > 0`, the affine intercept satisfies `0 ≤ B_j(n) / D_j(n) ≤ j · 2^{ε j}`. -/
theorem intercept_bound_of_mult_floor {n j : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hfloor : ∀ r ≤ j, (2 : ℝ) ^ ((1 - ε) * (r : ℝ)) ≤ (decMult r n : ℝ)) :
    0 ≤ (decOffset j n : ℝ) / (decMult j n : ℝ) ∧
    (decOffset j n : ℝ) / (decMult j n : ℝ) ≤ (j : ℝ) * (2 : ℝ) ^ (ε * (j : ℝ)) := by
  sorry

/-- **Lemma 15(b) (`lem:intercept-floor`):** If `n ≥ 1` satisfies `T10^[r] n ≥ n` for all `0 ≤ r ≤ j` and
`n ≥ (2^ε - 1)⁻¹` (`ε > 0`), then `D_r(n) ≥ 2^{(1 - ε) r}` for every `0 ≤ r ≤ j`. -/
theorem mult_floor_of_never_drops {n j : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hε : 0 < ε)
    (hbig : ((2 : ℝ) ^ ε - 1)⁻¹ ≤ (n : ℝ))
    (hnd : ∀ r ≤ j, n ≤ T10^[r] n) :
    ∀ r ≤ j, (2 : ℝ) ^ ((1 - ε) * (r : ℝ)) ≤ (decMult r n : ℝ) := by
  sorry

/-- **Exact Perron probability normalization `p_0 + p_1 = 1` on every chart.** -/
theorem perron_prob_sum_one {v : Fin 5 → ℝ} (hv : ∀ c, 0 < v c) (t : ℝ) (c : Fin 5) :
    perronProb v t c false + perronProb v t c true = 1 := by
  sorry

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
  sorry

/-- Every chart `c₁ : Fin 5` reaches every chart `c₂ : Fin 5` in at most 3 steps of the
5-chart decimal automaton (Paper 2 Section 2). -/
theorem decimal_charts_strongly_connected (c₁ c₂ : Fin 5) :
    ∃ w : List Bool, w.length ≤ 3 ∧ wordChart c₁ w = c₂ := by
  sorry

/-- **Irreducibility diagonal-constancy theorem (Paper 2 Section 3.3):**
If `P(c, 0), P(c, 1) > 0` with `P(c, 0) + P(c, 1) = 1`, and a potential `V : Fin 5 → ℝ`
satisfies `P(c, 0) V(evenChart c) + P(c, 1) V(oddChart c) ≤ V c` on every chart `c`, then
`V` is constant across all five charts. -/
theorem diagonal_potential_const_of_bellman {P : Fin 5 → Bool → ℝ} {V : Fin 5 → ℝ}
    (hpos : ∀ c b, 0 < P c b)
    (hsum : ∀ c, P c false + P c true = 1)
    (hbell : ∀ c, P c false * V (evenChart c) + P c true * V (oddChart c) ≤ V c) :
    ∀ c₁ c₂ : Fin 5, V c₁ = V c₂ := by
  sorry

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
  sorry

/-- **Collatz–Wielandt Upper Bound:** Any positive test vector `v > 0` with
`(1 / 2) · 2^(-t) · perronRowSum v t c ≤ R · v c` certifies `perronRadius t ≤ R`. -/
theorem perronRadius_le_of_vec {t R : ℝ} {v : Fin 5 → ℝ}
    (hv : ∀ c, 0 < v c)
    (hR : ∀ c, (1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * perronRowSum v t c ≤ R * v c) :
    perronRadius t ≤ R := by
  sorry

/-- **Collatz–Wielandt Lower Bound:** Any positive test vector `v > 0` with
`L · v c ≤ (1 / 2) · 2^(-t) · perronRowSum v t c` certifies `L ≤ perronRadius t`. -/
theorem le_perronRadius_of_vec {t L : ℝ} {v : Fin 5 → ℝ}
    (hv : ∀ c, 0 < v c)
    (hL : ∀ c, L * v c ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * perronRowSum v t c) :
    L ≤ perronRadius t := by
  sorry

/-- **Convexity of `perronRadius`:**
`ρ(M_{(1 - w) t₁ + w t₂}) ≤ (1 - w) ρ(M_{t₁}) + w ρ(M_{t₂})` for all `t₁, t₂ ∈ ℝ` and `w ∈ [0, 1]`. -/
theorem perronRadius_convex {t₁ t₂ w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    perronRadius ((1 - w) * t₁ + w * t₂) ≤ (1 - w) * perronRadius t₁ + w * perronRadius t₂ := by
  sorry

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
  sorry

/-- **Proposition 3 (`prop:sigma-bracket`):** Three-point convexity bracket for the optimized
one-window Perron–Frobenius pressure ceiling `σ₁₀`:
`0.0051726329501765 < sigma10 < 0.00517263295019`. -/
theorem sigma10_three_point_bracket :
    (51726329501765 : ℝ) / 10 ^ 16 < sigma10 ∧
    sigma10 < (517263295019 : ℝ) / 10 ^ 14 := by
  sorry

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
  sorry

/-- **Exact `10^{-12}` enclosure of all 10 base-tilt edge probabilities and `|2p - 1| < 0.19`:**
Proved unconditionally from the `1129`-th power odds inequalities (`check_decimal_bellman.py`). -/
theorem bellman_base_odds_bounds (c : Fin 5) :
    (baseOddLower12 c : ℝ) / 10 ^ 12 < baseProb c true ∧
    baseProb c true < ((baseOddLower12 c + 1 : ℕ) : ℝ) / 10 ^ 12 ∧
    (∀ b : Bool, (baseBranchLo12 c b : ℝ) / 10 ^ 12 < baseProb c b ∧
      baseProb c b < (baseBranchHi12 c b : ℝ) / 10 ^ 12) ∧
    |2 * baseProb c true - 1| < 19 / 100 := by
  sorry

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
  sorry

/-- **Unconditional Dual Obstruction Theorem (infeasible for all `z ≥ 1.00088820`, giving `z_*(baseProb) ≤ 1.00088820`, Theorem 7):**
For ANY `z ≥ 100088820 / 10^8`, NO positive chart-pair potential `V : Fin 5 → Fin 5 → ℝ`
can satisfy the Bellman inequalities across all `(i, j, m)` for the explicit test-vector branch law
`baseProb := perronProb baseVecR (122 / 1129)`. -/
theorem bellman_dual_infeasible_100088820 {z : ℝ} (hz : (100088820 / 10 ^ 8 : ℝ) ≤ z)
    (V : Fin 5 → Fin 5 → ℝ) (hVpos : ∀ i j, 0 < V i j)
    (hfeas : ∀ (i j : Fin 5) (m : Bool),
      (if m then z else 1) *
        (Real.sqrt (baseProb i false * baseProb j (xor false m)) *
          V (stepChart i false) (stepChart j (xor false m)) +
         Real.sqrt (baseProb i true * baseProb j (xor true m)) *
          V (stepChart i true) (stepChart j (xor true m))) ≤ V i j) :
    False := by
  sorry

/-- **Swap invariance of tracked carry residues (Theorem 8 swap invariance, `thm:carry-law`):**
Swapping `x` and `y` transforms `D · y = M · x + E` into `M · x = D · y + (-E)`, leaving
both tracked residues `s = (M · D) mod 4` and `f = E mod 2` identically invariant. -/
theorem swap_carry_state_invariant (D M E x y : ℤ) (hrel : D * y = M * x + E) :
    M * x = D * y + (-E) ∧
    (D * M) % 4 = (M * D) % 4 ∧
    (-E) % 2 = E % 2 := by
  sorry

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
  sorry

/-- **Suffix-tilt (`u = 3/25`) uniform pressure certificate (Lemma 17, `lem:suffix-pressure`):**
On all five charts, `2^{-3/25} · perronRowSum suffixVecR (3/25) c / suffixVecR c < 2^{0.994888886}`. -/
theorem suffix_tilt_pressure_cert (c : Fin 5) :
    (2 : ℝ) ^ (-(3 / 25 : ℝ)) * (perronRowSum suffixVecR (3 / 25 : ℝ) c / suffixVecR c) <
      (2 : ℝ) ^ (994888886 / 10 ^ 9 : ℝ) := by
  sorry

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
  sorry

/-- Uniform constant bound `carryTreeSum ≤ V_max / V_min < 103 / 100` under the fixed suffix
test-vector law `suffixProb := perronProb suffixVecR (3 / 25)`, independent of depth `L`, state,
and shared-carry lift tree `tree : CarryTree L` (one shared high lift bit per parent node). -/
theorem carry_paired_tree_uniform_const {L : ℕ} (i j : Fin 5) (s f : Bool) (tree : CarryTree L) :
    carryTreeSum i j s f tree ≤ (carryVMax : ℝ) / (carryVMin : ℝ) ∧
    (carryVMax : ℝ) / (carryVMin : ℝ) < 103 / 100 := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
      (N_T X : ℝ) ≤ C * (X : ℝ) ^ (9947666 / 10 ^ 7 : ℝ)) := by
  sorry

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
  sorry

/-- **Odd-offset `T_c` `k`-step affine formula (positive integer `c ≡ 1 (mod 10)`):**
`2^k · (Tc c)^[k] n = decMultC c k n · n + c · decOffsetC c k n`. -/
theorem two_pow_mul_iterate_Tc {c : ℕ} (hc : c % 10 = 1) (k n : ℕ) :
    2 ^ k * (Tc c)^[k] n = decMultC c k n * n + c * decOffsetC c k n := by
  sorry

/-- **Exact `T_c` 5-chart coding bijection modulo `5 · 2^k` for every positive integer `c ≡ 1 (mod 10)`.** -/
theorem Tc_coding_bijective {c : ℕ} (hc : c % 10 = 1) (k : ℕ) :
    Function.Bijective (fun x : Fin (5 * 2 ^ k) => (chartOf x.val, decParityWordC c k x.val)) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end OuroborosTwoWindow
