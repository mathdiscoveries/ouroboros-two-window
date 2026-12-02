# Blind first reading: `OuroborosTwoWindow` (module `Challenge`)

Source: `fidelity-packet.json` only (kind `ourotrix-fidelity-packet`, schema 1).
No paper, ledger, README, barrier note, doc comment or proof file was read.

## 1. Packet identity

| Item | Value | Status |
|---|---|---|
| canonical JSON SHA-256 (`sort_keys`, `ensure_ascii=False`, `(",",":")`) | `66f0865fcd8e7fd7214d42753ff4252de76cb107bbb8623707a40898e2cf048e` | recomputed, matches |
| raw file SHA-256 | `4029f1f011cb933fba476ddcf9049267d46e0f9e1d8b904bd4c8f65dfff4258b` | recomputed, matches |
| definitions / inductives | 53 (1 inductive `CarryTree`, 52 defs) | counted |
| theorems | 36 | counted |
| kernel footguns | 63 = 34 `division_operator` + 15 `modulo_operator` + 12 `junk_value_api` + 2 `nat_truncating_sub` | counted (on 47 distinct declarations: 24 on definitions, 39 on theorems) |

All renderings are in `backtranslation.json` (53 definitions, 36 theorems; every packet name is covered).
The floating-point "seat checks" quoted below are spot computations made from the packet's constants.
They are not proofs.

## 2. Definitions (53)

### 2a. Decimal 5-chart dynamics and `T10` / `Tc` coding (20)
- `T10 n` = `n/2` (even n), else `((n % 10)·n + 1)/2` in ℕ. For odd n the numerator is even, so the division is exact. `Tc c n` is the same map with `+ c`: exact for odd c, floor-truncating for even c. The definition does not restrict c.
- `chartOf n = n % 5`. `oddDigit = [5,1,7,3,9]` is the odd decimal digit ≡ c (mod 5). `evenChart c = 3c % 5` = `[0,3,1,4,2]`. `oddChart c = 3(oddDigit c · c + 1) % 5` = `[3,1,0,0,1]`. `stepChart` picks between them. A seat check confirmed that these charts track `T10 n mod 5` for n < 2000. The `+1` in `oddChart` matches `Tc c` only when c ≡ 1 (mod 5), which explains the `c % 10 = 1` hypotheses.
- `branchMult c b` = `oddDigit c` on an odd step, else 1 (always odd). `wordMult`, `wordChart`: the product and the end chart along a Bool word. `lawWordProb P`: the product of `P` along a word.
- `decStepParity n = (n % 2 == 1)`. `decParityWord k n` / `decParityWordC c k n` are the length-k parity vectors of the `T10` / `Tc c` orbit.
- `decMult k x` / `decMultC c k x` are the products of step multipliers along the first k steps; each is ≥ 1 and odd. `decOffset` / `decOffsetC` follow the recurrence `off(k+1) = off(k)·mult_k + [odd_k]·2^k`. That is the offset in `2^k T^k n = mult·n + off`; the `Tc` version gets a factor c in the theorem.
- `NeverDropsC c n` := ∀ j, `n ≤ (Tc c)^[j] n`, an infinite quantifier. `N_Tc c X` = #{n ∈ [1, X] : NeverDropsC c n} via `Finset.filter` with `Classical.decPred`, so it is well defined but not computable. `N_T = N_Tc 1`.
- `shellSurvivorsC c k` = {n ∈ [2^k, 2^{k+1}) : ∀ j ≤ k + k/2 (ℕ floor), 2^{(1 − 10⁻⁹) j} ≤ decMultC c j n}. The `1/10^9` is a real division (Real exponent). If it were ℕ it would be 0, but the typed value shows ℝ. The test uses only the multiplier product, never the orbit values. `shellSurvivors = shellSurvivorsC 1`.

### 2b. Perron transfer, spectral radius, entropy (6)
- `perronRowSum v t c = v(evenChart c) + oddDigit(c)^t · v(oddChart c)` (real rpow, positive base).
- `perronProb v t c b` = the branch term divided by the row sum. Real division gives junk 0 on a zero row sum, which positive v excludes.
- `perronRadius t = sInf {R | ∃ v > 0, ∀ c, ½·2^{−t}·rowSum ≤ R·v c}`. The set is nonempty (v ≡ 1, R large), and every member is > 0, so it is bounded below and the `sInf` is a genuine infimum ≥ 0. This is the Collatz–Wielandt upper form, read as the spectral radius of ½·2^{−t}·M_t (a reading; the packet does not state it). Strict positivity follows from the packet's `le_perronRadius_of_vec` with v ≡ 1.
- `sigma10 = −logb 2 (sInf {perronRadius t | t > 0})`. If that infimum were 0, `logb 2 0 = 0` would give sigma10 = 0 (junk). The bracket theorem excludes this.
- `binEntropy p = −p log₂ p − (1−p) log₂(1−p)`, with `logb` junk-extended. It is 0 at p = 0, 1, and meaningless outside [0, 1]. It is only used at 0.45 and 0.4572.

### 2c. Base tilt t = 122/1129, tables, Bellman potential (8)
- `baseVec` (ℕ, ~10¹⁸, entry 0 = 10¹⁸) and `baseVecR` (its cast). `baseProb = perronProb baseVecR (122/1129)`. Seat check: every base row ratio is ≈ 0.99642102, so `baseVec` is very nearly the Perron vector at t = 122/1129.
- `baseOddLower12` holds 12-digit lower endpoints of `baseProb c true`. `baseBranchLo12` / `baseBranchHi12` give the brackets for both branches. The false branch uses `10^12 − L − 1` and `10^12 − L` with truncating ℕ subtraction, but every L < 10¹², so nothing truncates.
- `refinedRowRatioNum/Den`: two ~4.7·10³⁵ naturals with Num/Den ≈ 0.996421.
- `bellmanPrimalPot : Fin 15 → ℕ` holds ~10¹² values. The diagonal pair indices 0, 5, 9, 12, 14 are exactly 10¹², which is consistent with `diagonal_potential_const_of_bellman`. `pairIdx` is the symmetric bijection from unordered pairs {i, j} ⊂ Fin 5 to Fin 15; only (4,4) reaches the wildcard 14.

### 2d. Suffix tilt u = 3/25 and the 60-state carry automaton (11)
- `suffixVec` / `suffixVecR` (~10¹⁴) and `suffixProb = perronProb suffixVecR (3/25)`.
- `carryNextS`: `(s·B·A) % 4 == 3` in ℕ with s ∈ {1, 3}. `carryNextF`: `((B·o + bZ − s'·aZ)/2) % 2 == 1` in ℤ, where `o ∈ {0..3}` is built from flip and oHigh. The ℤ numerator can be negative (o = 0, a = b = true, s' = 3 gives −2 ↦ −1 ↦ 1), so Euclidean `/` and `%` decide the bit.
- `carryPotential : Fin 15 → Bool → Bool → ℕ` is a 15 × 4 table (col = 2·sIsThree + flip), 60 states. `carryVMin = 982341012346` and `carryVMax = 1006667557482`. A seat check confirmed these are the table's min and max; their ratio is ≈ 1.024764.
- `CarryTree L` is a complete binary tree of depth L with a Bool `oHigh` at each internal node. `carryTreeSum` is 1 at a leaf. At a node it is (1.002064 if flip) × (the √-weighted false-branch value on the left subtree plus the √-weighted true-branch value on the right subtree), where the tree supplies `oHigh` for `carryNextF`.
- `pairedMismatchMGF P w L x x1` is E[w^{#mismatched steps}] for two independent chart chains.

### 2e. Five-place arithmetic (3 + the hypothesis)
- `padicAbs p x` = 0 at x = 0, else `(p^{v_p(|x|)})⁻¹` in ℝ. It is junk (= 1) for p ∈ {0, 1}, but it is only used at p = 2, 3, 5, 7.
- `fivePlaceProduct X Z = |X−Z|·|Z|·∏_{p∈{2,3,5,7}} |XZ|_p`. The archimedean forms are X − Z and Z (not X). The product is 0 if X = 0, Z = 0 or X = Z.
- `IsSmooth357 D`: 0 < D and every prime divisor is 3, 5 or 7. D = 1 is included; even D is excluded.
- `SchlickeweiFivePlaceSubspace : Prop` is a definition, not an axiom and not a theorem. It says: ∀ δ > 0, ∃ H₀ ∈ ℝ, R ∈ ℕ, slopes : Fin R → ℚ, such that every coprime pair of integers x, z with x ≠ 0, z ≠ 0, x ≠ z, max(|x|, |z|) ≥ H₀ and fivePlaceProduct x z < (x² + z²)^{−δ/2} has z/x (in ℚ, safe since x ≠ 0) among the slopes. Because the pair is coprime, a slope fixes (x, z) up to sign, so this is "finitely many solutions for each δ". R = 0 is allowed. It has the shape of a two-variable, five-place subspace-type finiteness statement. The packet contains no proof of it.

## 3. Theorems (36)

**Conditional on `SchlickeweiFivePlaceSubspace` (exactly 3):** `five_place_wrap_separation`, `ouroboros_Tc_two_window_bound` and `ouroboros_two_window_main`. If the hypothesis were false, these three would be vacuous. The other 33 carry no such premise.

- **Headline (conditional):** `ouroboros_two_window_main` has two parts. (a) For all large k, #shellSurvivors k ≤ 2^{(1 − 0.0052334 − 10⁻⁸) k}. (b) There is C > 0 with N_T X ≤ C·X^{0.9947666} for all X ≥ 1. `ouroboros_Tc_two_window_bound` proves the same for every c with c % 10 = 1, with k₀ and C chosen after c. Both bounds are nontrivial (the trivial bounds are 2^k and X). The saving 0.0052334 exceeds sigma10 ≈ 0.0051726, and `paired_product_0052334_uniform_saving` shows θ + g = 0.00523343295 > 0.0052334 + 10⁻⁸.
- **`five_place_wrap_separation` (conditional):** for parameters with 0 < τ < 1, ε, η, σ > 0, τ + η + ε + σ < 1 and C ≥ 1, ∃ k₀ such that for all k ≥ k₀ and every 3,5,7-smooth D ≤ 2^{(1+η)k} the following holds. Set m = ⌊(1−τ)k⌋₊ and r₀ = ⌈(τ + max(0, ω) + ε + σ)k⌉₊. Then for all r ≥ r₀, every R ∈ [0, k^C 2^{εk}], and all integers d_i, t_i with |d_i − t_i 2^{k+m}/D| ≤ R and |t_i| ≤ C·D·2^{−m}, 2^r ∣ d₁ − d₂ implies d₁ = d₂. The `/k` would be junk at k = 0, but k₀ is existential. ω may be negative. Nat floor and ceil act on nonnegative arguments. The claim is not trivial: the triangle inequality only gives |d₁ − d₂| ≤ 2C·2^k + 2R.
- **Exact coding and affine identities:** `decimal_coding_bijective` and `Tc_coding_bijective` (c % 10 = 1) say that (n mod 5, first k parity bits) is a bijection on [0, 5·2^k). A seat check (k ≤ 8) found the bijection also holds for c = 3, so the hypothesis is stronger than bijectivity alone needs. The other theorems in this group: `two_pow_mul_iterate_T10/Tc` (2^k T^k n = mult·n + (c·)off); `decOffset_div_decMult_eq_sum` (a series for off/mult, with decMult ≥ 1); `sibling_T10_parity_flip` (adding 5·2^j shifts T^j by 5·decMult and flips the j-th parity); `Tc_explicit_cycles` (concrete cycles for c = 1, 21, 31, all recomputed); `decimal_charts_strongly_connected` (≤ 3 steps between any charts); and `decimal_two_odd_product_nonunique` (15 vs 45).
- **Carry algebra (ℤ, Euclidean % and /):** `affine_step_carry_transition` (b ≡ a + E is a hypothesis, though derivable). `Tc_affine_step_carry_transition` (with odd c, that parity is a derived conjunct). `swap_carry_state_invariant` (elementary; `−E % 2 = E % 2` relies on emod). In each, `num/2` and `(B·o + b − s'·a)/2` are exact because an earlier conjunct proves evenness.
- **Never-drop bridge:** `mult_floor_of_never_drops` gives, for n ≥ (2^ε − 1)⁻¹, never dropping for j steps ⇒ decMult r n ≥ 2^{(1−ε)r}. It is stated for `T10` only; no `Tc` version is in the packet. `intercept_bound_of_mult_floor` gives that multiplier floor ⇒ 0 ≤ off/mult ≤ j·2^{εj}.
- **Perron layer:** `perronRadius_le_of_vec` and `le_perronRadius_of_vec` (Collatz–Wielandt both ways), `perronRadius_convex` (on all ℝ), `perron_prob_sum_one` (v > 0), and `perron_symmetry_p0_p1_eq_one`. The last needs an exact eigenvector and is vacuous where none exists. It holds because evenChart 0 = 0 and oddChart 1 = 1 with oddDigit 1 = 1, so its √ radicands are P0² and P1². `perron_word_weight_lower` gives a word-probability lower bound; `diagonal_potential_const_of_bellman` says a superharmonic V on the irreducible 5-chart chain is constant, with no sign condition.
- **Certified numerics:** `one_window_pressure_00517263295017` (row ratios ≤ Num/Den; −log₂(Num/Den) > 0.00517263295017; two log facts at 0.19⁴ and 0.19⁶) and `sigma10_three_point_bracket` (0.0051726329501765 < sigma10 < 0.00517263295019, width ≈ 1.4·10⁻¹⁵; seat estimate ≈ 0.00517263295018 near t ≈ 0.1080602). Also `bellman_base_odds_bounds` (12-digit brackets; |2p − 1| < 0.19, with max ≈ 0.18977 at c = 2, a thin margin), `bellman_primal_100088819` and `bellman_dual_infeasible_100088820` (together they put the critical paired-Bellman z in (1.00088819, 1.0008882]; the dual allows asymmetric V), and `suffix_tilt_pressure_cert` (row ratios at u = 3/25 < 2^{0.994888886}, with no ½ factor). Finally `carry_bellman_real_row` (oHigh is universally quantified, so it holds for both choices) and `carry_paired_tree_uniform_const` (every carryTreeSum ≤ VMax/VMin < 1.03, uniform in depth and labels).
- **Numeric slack statements:** `chart_only_slice_ceiling` covers the 1/10 and 3/25 pressure margins plus five slack inequalities. Its `∀ dl ∈ [−ε, 0, ct]` ranges over three list points, not an interval. One junk caution: if perronRadius were 0, (1) and (2) would hold trivially through `logb 2 0 = 0`. They do not on the actual values (seat check: 0.994831 < 0.994855 and 0.994833 < 0.994889). `paired_product_0052334_uniform_saving` is universal over unbounded δ and d_r ≥ −10⁻⁹. The `b = 0` disjunct makes its second inequality optional, and at δ = η the first branch has the thin margin t·η ≈ 6.0805·10⁻⁵ > g = 6.08·10⁻⁵. `subspace_scale_benchmarks` holds the scale facts (k > 8·10⁹; s_w = 22713482485 brackets; middle quantity ≈ 0.149558 ∈ (0.1495, 0.1496); 2³⁸ < 4.56·10¹¹; the k = 5.5·10¹⁰ and 1.5·10¹¹ margins).

## 4. Independent check of the 63 kernel footguns

**`nat_truncating_sub` (2):** `baseBranchLo12` and `baseBranchHi12`. Benign: every `baseOddLower12` value is < 10¹², so `10^12 − L − 1` and `10^12 − L` never truncate.

**`modulo_operator` (15):**
- ℕ `%` as intended (residues, parity, digits): `T10`, `Tc`, `chartOf`, `decStepParity`, `evenChart`, `oddChart`, `oddDigit`, `carryNextS`, plus the `c % 10 = 1` guards in `Tc_coding_bijective`, `two_pow_mul_iterate_Tc` and `ouroboros_Tc_two_window_bound`.
- ℤ `%` in `affine_step_carry_transition`, `Tc_affine_step_carry_transition`, `carryNextF` and `swap_carry_state_invariant`. These depend on Euclidean emod (residues in {0, 1} and {0..3}). Under truncating mod, `−E % 2 = E % 2` and `c % 2 = 1` for negative odd c would fail. The reading assumes Lean 4's standard emod, which the statements need.

**`division_operator` (34):**
- ℕ `/`: `T10` and `Tc` (exact on odd steps for odd c; truncating only for even c, which no theorem uses) and `shellSurvivorsC` (`k/2` is an intended floor).
- ℤ `/`: `affine_step_carry_transition` and `Tc_affine_step_carry_transition` (exact, since evenness is proved in an earlier conjunct) and `carryNextF` (the numerator may be negative or odd; floor semantics define the bit).
- ℚ `/`: `SchlickeweiFivePlaceSubspace` (`z/x`, guarded by x ≠ 0; also ℝ `−δ/2`).
- ℝ `/` with literal or positive-constant denominators (safe): `baseProb`, `suffixProb`, `perronRadius`, `perronRadius_le_of_vec`, `le_perronRadius_of_vec`, `bellman_base_odds_bounds`, `bellman_primal_100088819`, `bellman_dual_infeasible_100088820`, `carry_bellman_real_row`, `chart_only_slice_ceiling`, `one_window_pressure_00517263295017` (Den > 0), `paired_product_0052334_uniform_saving`, `sigma10_three_point_bracket`, `subspace_scale_benchmarks` (8/δ_S with δ_S > 0), `ouroboros_two_window_main`, `ouroboros_Tc_two_window_bound` and `independent_mismatch_mgf_bound`.
- ℝ `/` by quantities: `perronProb` (row sum; > 0 when v > 0), `carry_paired_tree_uniform_const` (carryVMin > 0), `decOffset_div_decMult_eq_sum` and `intercept_bound_of_mult_floor` (decMult ≥ 1), `suffix_tilt_pressure_cert` (suffixVecR > 0), `perron_word_weight_lower` (v > 0, vmax ≥ vmin > 0), `five_place_wrap_separation` (D ≥ 1; `/k` only at k = 0, avoidable through the existential k₀), and `perron_symmetry_p0_p1_eq_one` (also `Inv` of 2^{1+t}ρ, ρ > 0).
- `Inv.inv` on ℝ: `padicAbs` (p^v ≥ 1 for the primes used) and `mult_floor_of_never_drops` ((2^ε − 1)⁻¹ with ε > 0).
- None of the 34 produces a division-by-zero junk value under the stated hypotheses.

**`junk_value_api` (12):**
- `Real.sqrt` in `bellman_primal_100088819`, `bellman_dual_infeasible_100088820`, `carry_bellman_real_row` and `perron_symmetry_p0_p1_eq_one`. The radicands are products of positive probabilities (or squares under the hypotheses), so they are never negative.
- `Real.logb` in `binEntropy` (junk outside (0, 1); evaluated only at 0.45 and 0.4572), `chart_only_slice_ceiling` (see the perronRadius caution in Section 3), `one_window_pressure_00517263295017`, `paired_product_0052334_uniform_saving`, `subspace_scale_benchmarks` (positive constants; N > 0 by hypothesis) and `five_place_wrap_separation` (D ≥ 1).
- `InfSet.sInf` in `perronRadius` (nonempty and bounded below, so a genuine infimum) and `sigma10` (`sInf` + `logb`; the bracket theorem excludes the zero-junk case).

**Items the extractor did not flag (seat observations):**
- `carryTreeSum`'s equation lemma contains ℝ division `1002064/10^6` and `Real.sqrt`, hidden behind `brecOn` in the value. Both are benign: the denominator is a constant and the radicands are positive.
- `five_place_wrap_separation` uses `Nat.floor`/`Nat.ceil`, which clamp negatives to 0; its arguments are nonnegative here.
- Real `rpow` with real exponents appears throughout. The bases are positive, except `k^C` with k ≥ 0 and C ≥ 1, where 0^C = 0.
- `padicValNat` sits behind the x = 0 guard in `padicAbs`.
- `Classical.decPred` in `N_Tc` is a computability point, not a junk value.
- Wildcard (`x =>`) branches in the lookup tables are reached only by index 4, index 14, or column 3, as intended.

## 5. Notable observations
1. Exactly three theorems, including the headline, are conditional on `SchlickeweiFivePlaceSubspace`, a Prop the packet does not prove.
2. `shellSurvivorsC` filters by multiplier products, while `N_Tc` counts actual never-dropping orbits. The packet's bridge between them (`mult_floor_of_never_drops`) is stated only for `T10`.
3. Several certified margins are thin: |2p − 1| ≈ 0.18977 vs 0.19; t·η − g ≈ 5.5·10⁻⁹ absolute; and the sigma10 bracket width ≈ 1.4·10⁻¹⁵.
4. The ℤ carry statements need Euclidean `%`/`/`; `carryNextF` evaluates on negative numerators.
5. No vacuity, division-by-zero, `sInf`-emptiness or truncation defect was found in the unconditional statements under their stated hypotheses. `perron_symmetry_p0_p1_eq_one` is vacuous at any (t, ρ) that has no exact positive eigenvector.
