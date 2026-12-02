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
# Unified Public Specification Definitions for `OuroborosTwoWindow`

Single authoritative module declaring all 53 public definitions and inductives of
`Challenge.lean` with the exact same `public import`s, section attributes, namespace,
and declaration order so every kernel `Expr` matches `Challenge.lean` verbatim.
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

/-- Perron row sum `(M_t v)_c = v(evenChart c) + a_c^t · v(oddChart c)`. -/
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

/-- Positive eigenvector at suffix tilt `u = 3 / 25` (`check_decimal_suffix_tilt.py`). -/
def suffixVec (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 100000000000000
  | 1 => 82437269671469
  | 2 => 96380703789991
  | 3 => 96103990558152
  | _ => 94048584644733

def suffixVecR (c : Fin 5) : ℝ := (suffixVec c : ℝ)

/-- Suffix-tilt Perron edge probability `P_{u}(c, b)` at `u = 3 / 25`. -/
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

/-- Mismatch-weighted geometric-mean path sum over all `2^L` leaves of a shared-carry tree,
weighting each mismatch by `z = 1.002064` (`1002064 / 10^6`). -/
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

/-- Positive eigenvector at base tilt `t = 122 / 1129` (`decimal-rate/check.py`, scale `10^{18}`). -/
def baseVec (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 1000000000000000000
  | 1 => 840367291052076529
  | 2 => 965799935875253463
  | 3 => 964608531727969389
  | _ => 945775918322128461

def baseVecR (c : Fin 5) : ℝ := (baseVec c : ℝ)

/-- Base-tilt Perron edge probability `P_t(c, b)` at `t = 122 / 1129`. -/
noncomputable def baseProb (c : Fin 5) (b : Bool) : ℝ :=
  perronProb baseVecR (122 / 1129 : ℝ) c b

/-- Exact refined one-window Perron row ratio upper bound `R_*` from `decimal-rate/README.md`. -/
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

/-- Exact Collatz–Wielandt Perron–Frobenius spectral radius of the 5-chart transfer matrix `M_t`:
`ρ(M_t) = inf_{v > 0} max_{c ∈ Fin 5} (M_t v)_c / v_c`. -/
noncomputable def perronRadius (t : ℝ) : ℝ :=
  sInf { R : ℝ | ∃ v : Fin 5 → ℝ, (∀ c, 0 < v c) ∧
    ∀ c, (1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * perronRowSum v t c ≤ R * v c }

/-- Exact one-window Perron–Frobenius pressure ceiling `σ₁₀ = -log_2 (inf_{t > 0} ρ(M_t))`. -/
noncomputable def sigma10 : ℝ :=
  -Real.logb 2 (sInf { r : ℝ | ∃ t : ℝ, 0 < t ∧ r = perronRadius t })

/-- Binary Shannon entropy `H_2(p) = -p log_2(p) - (1 - p) log_2(1 - p)`. -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  p * (-Real.logb 2 p) + (1 - p) * (-Real.logb 2 (1 - p))

/-- Conjugate decimal Ouroboros shortcut map `T_c(n) = n / 2` (`n` even),
`((n % 10) * n + c) / 2` (`n` odd). At `c = 1`, `Tc 1 = T10`. -/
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

/-- Unscaled affine offset `B_k(n)` in `2^k · (Tc c)^[k] n = decMultC c k n · n + c · decOffsetC c k n`. -/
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


end OuroborosTwoWindow
