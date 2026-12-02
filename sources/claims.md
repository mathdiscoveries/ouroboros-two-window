# Canonical Claim Ledger — `ouroboros-two-window` (`OuroborosTwoWindow`)

Source document for `ourotrix check-lean` statement-fidelity verification of `lean/Challenge.lean` and `lean/OuroborosTwoWindow/`.
Companion paper: *Two-Window Passage and Correlated 2-Adic Carry Coupling for Decimal Ouroboros* (version 2), `https://mathdiscoveries.org/results/ouroboros-two-window`.

Every compared theorem (`C1`–`C36`, in exact `Challenge.lean` order) is stated below with exact checked quantifiers, domains, numeric constants, and conjuncts matching `Challenge.lean`. All 17 numbered theorems, propositions, and lemmas of Paper 2 (version 2) are formalized across these 36 compared theorems in pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`, zero `sorry` outside `Challenge.lean`, zero `admit`, zero `native_decide`, standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}` only): 33 theorems are proved completely unconditionally, and 3 asymptotic theorems (`C29`, `C30`, `C36`) are parameterized explicitly by the sole external literature hypothesis `OuroborosTwoWindow.SchlickeweiFivePlaceSubspace` (never axiomatized).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Coverage Summary

- **Main results (`12` compared theorems covering all `10` numbered main theorems/propositions of Paper 2 version 2):** `C12` (Proposition 4(a)), `C16` (Theorem 2), `C17` (Proposition 3), `C18` (Proposition 4(b)), `C20` (Theorem 5), `C21` (Theorem 6), `C23` (Theorem 7), `C26` (Theorem 8), `C28` (Theorem 9), `C30` (Theorem 1 — conditional on `SchlickeweiFivePlaceSubspace`), `C31` (Proposition 10(a)), and `C36` (Proposition 10(b) asymptotic — conditional on `SchlickeweiFivePlaceSubspace`).
- **Supporting theorems (`24` compared theorems covering all `7` numbered lemmas `11`–`17` and foundational structural theorems):** `C1`–`C11`, `C13`–`C15`, `C19`, `C22`, `C24`–`C25`, `C27`, `C29` (Lemma 14 — conditional on `SchlickeweiFivePlaceSubspace`), and `C32`–`C35`.
- **Total compared Lean 4 theorems (`Challenge.lean` / `Solution.lean` / `comparator.json`):** `36 / 36` pure-kernel theorems (`100` `#print axioms`-verified declarations in `Verify.lean` across `11` `.lean` files; `53` transitive public definitions/inductives in `Challenge.lean`; `135` `Sanity.lean` declarations: `29` non-vacuity witnesses for all `29` binder-bearing compared theorems after stripping the cited `SchlickeweiFivePlaceSubspace` hypothesis, `7` zero-binder theorems after stripping, and `53` affirmative plus `53` negative definition tests covering all `52` testable public definitions/inductives and `CarryTree.brecOn.go`).

---

## Section 1: Compared Lean 4 Theorem Claims (`C1`–`C36`)

### 1.1 Five-Chart Coding, Affine Identities, Intercept Floors, and Perron Framework (`C1`–`C15`)

- **C1 (`OuroborosTwoWindow.two_pow_mul_iterate_T10` — supporting; Paper 2 Lemma 11(a), `lem:affine-identity`):**
  For every natural numbers k and n, 2 ^ k * T10^[k] n = decMult k n * n + decOffset k n.

- **C2 (`OuroborosTwoWindow.decOffset_div_decMult_eq_sum` — supporting; Paper 2 Lemma 11(b), `lem:affine-identity`):**
  For every natural numbers k and n, in ℝ we have (decOffset k n : ℝ) / (decMult k n : ℝ) = ∑_{r ∈ range k} (if decStepParity (T10^[r] n) then 2 ^ r / (decMult (r + 1) n : ℝ) else 0).

- **C3 (`OuroborosTwoWindow.sibling_T10_parity_flip` — supporting; Paper 2 Lemma 12 step, `lem:coding-bijection`):**
  For every natural numbers j and n, T10^[j] (n + 5 * 2 ^ j) = T10^[j] n + 5 * decMult j n and decStepParity (T10^[j] (n + 5 * 2 ^ j)) = !(decStepParity (T10^[j] n)).

- **C4 (`OuroborosTwoWindow.decimal_coding_bijective` — supporting; Paper 2 Lemma 12, `lem:coding-bijection`):**
  For every natural number k, the map sending x : Fin (5 * 2 ^ k) to (chartOf x.val, decParityWord k x.val) : Fin 5 × (Fin k → Bool) is bijective.

- **C5 (`OuroborosTwoWindow.decimal_two_odd_product_nonunique` — supporting; Paper 2 Sections 1–2 contrast):**
  Starting from chart 0 : Fin 5, the two 3-bit words [false, true, true] and [true, false, true] satisfy wordMult 0 [false, true, true] = 15 and wordMult 0 [true, false, true] = 45.

- **C6 (`OuroborosTwoWindow.intercept_bound_of_mult_floor` — supporting; Paper 2 Lemma 13(a), `lem:intercept-floor`):**
  For any natural numbers n and j and real ε > 0, if (2 : ℝ) ^ ((1 - ε) * r) ≤ (decMult r n : ℝ) for all r ≤ j, then 0 ≤ (decOffset j n : ℝ) / (decMult j n : ℝ) and (decOffset j n : ℝ) / (decMult j n : ℝ) ≤ (j : ℝ) * (2 : ℝ) ^ (ε * j).

- **C7 (`OuroborosTwoWindow.mult_floor_of_never_drops` — supporting; Paper 2 Lemma 13(b), `lem:intercept-floor`):**
  For any natural numbers n ≥ 1 and j and real ε > 0, if ((2 : ℝ) ^ ε - 1)⁻¹ ≤ (n : ℝ) and n ≤ T10^[r] n for all r ≤ j, then (2 : ℝ) ^ ((1 - ε) * r) ≤ (decMult r n : ℝ) for all r ≤ j.

- **C8 (`OuroborosTwoWindow.perron_prob_sum_one` — supporting; Paper 2 Section 2 eq. (2.4)):**
  For any positive vector v : Fin 5 → ℝ (∀ c, 0 < v c), any real t, and any chart c : Fin 5, perronProb v t c false + perronProb v t c true = 1.

- **C9 (`OuroborosTwoWindow.perron_word_weight_lower` — supporting; Paper 2 Section 2 eq. (2.5)):**
  For any positive vector v : Fin 5 → ℝ and real t, H, vmin, vmax with 0 < vmin, vmin ≤ v c ≤ vmax for all c : Fin 5, and 2 ^ (-t) * perronRowSum v t c / v c ≤ 2 ^ H for all c : Fin 5, every chart c : Fin 5 and word w : List Bool satisfy (vmin / vmax) * 2 ^ (-H * w.length) * ((wordMult c w : ℝ) / 2 ^ w.length) ^ t ≤ lawWordProb (perronProb v t) c w.

- **C10 (`OuroborosTwoWindow.decimal_charts_strongly_connected` — supporting; Paper 2 Section 2):**
  For every pair of charts c₁, c₂ : Fin 5, there exists a word w : List Bool with w.length ≤ 3 and wordChart c₁ w = c₂.

- **C11 (`OuroborosTwoWindow.diagonal_potential_const_of_bellman` — supporting; Paper 2 Section 3.3):**
  For any P : Fin 5 → Bool → ℝ and V : Fin 5 → ℝ satisfying 0 < P c b for all c, b, P c false + P c true = 1 for all c, and P c false * V (evenChart c) + P c true * V (oddChart c) ≤ V c for all c, the potential V is constant: V c₁ = V c₂ for all c₁, c₂ : Fin 5.

- **C12 (`OuroborosTwoWindow.perron_symmetry_p0_p1_eq_one` — main; Paper 2 Proposition 4(a), `prop:perron-symmetry`):**
  For any positive vector v : Fin 5 → ℝ and reals t and ρ > 0 satisfying (1 / 2) * 2 ^ (-t) * perronRowSum v t c = ρ * v c for all c : Fin 5, we have 1 - perronProb v t 0 true = perronProb v t 1 true, perronProb v t 1 true = (2 ^ (1 + t) * ρ)⁻¹, perronProb v t 0 true + perronProb v t 1 true = 1, and √(perronProb v t 0 true * (1 - perronProb v t 1 true)) + √((1 - perronProb v t 0 true) * perronProb v t 1 true) = 1.

- **C13 (`OuroborosTwoWindow.perronRadius_le_of_vec` — supporting; Paper 2 Section 2 Collatz–Wielandt upper bound):**
  For any reals t and R and any positive vector v : Fin 5 → ℝ satisfying (1 / 2) * 2 ^ (-t) * perronRowSum v t c ≤ R * v c for all c : Fin 5, we have perronRadius t ≤ R.

- **C14 (`OuroborosTwoWindow.le_perronRadius_of_vec` — supporting; Paper 2 Section 2 Collatz–Wielandt lower bound):**
  For any reals t and L and any positive vector v : Fin 5 → ℝ satisfying L * v c ≤ (1 / 2) * 2 ^ (-t) * perronRowSum v t c for all c : Fin 5, we have L ≤ perronRadius t.

- **C15 (`OuroborosTwoWindow.perronRadius_convex` — supporting; Paper 2 Proposition 3 convexity foundation):**
  For any reals t₁, t₂, and w with 0 ≤ w ≤ 1, perronRadius ((1 - w) * t₁ + w * t₂) ≤ (1 - w) * perronRadius t₁ + w * perronRadius t₂.

### 1.2 One-Window Pressure Certificates and Chart-Only Bellman Wall (`C16`–`C21`)

- **C16 (`OuroborosTwoWindow.one_window_pressure_00517263295017` — main; Paper 2 Theorem 2, `thm:one-window-lower`):**
  At base tilt t = 122 / 1129 with baseVecR, every chart c : Fin 5 satisfies 2 ^ (-(122 / 1129)) * perronRowSum baseVecR (122 / 1129) c / (2 * baseVecR c) ≤ refinedRowRatioNum / refinedRowRatioDen; moreover 517263295017 / 10 ^ 14 < -Real.logb 2 (refinedRowRatioNum / refinedRowRatioDen), 9981 / 10000 < 1 - Real.logb 2 (1 + (19 / 100) ^ 4), and 99993 / 100000 < 1 - Real.logb 2 (1 + (19 / 100) ^ 6).

- **C17 (`OuroborosTwoWindow.sigma10_three_point_bracket` — main; Paper 2 Proposition 3, `prop:sigma-bracket`):**
  The optimized one-window Perron–Frobenius pressure ceiling satisfies 51726329501765 / 10 ^ 16 < sigma10 and sigma10 < 517263295019 / 10 ^ 14.

- **C18 (`OuroborosTwoWindow.chart_only_slice_ceiling` — main; Paper 2 Proposition 4(b), `prop:perron-symmetry`):**
  With θ = 517263295017 / 10 ^ 14, H_base = 1 - θ, H_min = 1 - 517263295019 / 10 ^ 14, t_base = 122 / 1129, t_lo = 1 / 10, t_hi = 3 / 25, z = 100088819 / 10 ^ 8, δ = 25 / 10 ^ 5, τ_lo = 47 / 100, τ_hi = 495 / 1000, and cut = 45 / 100: (1) H_base + (5 / 10000) * |t - t_base| < 1 + Real.logb 2 (perronRadius t) at both t = t_lo and t = t_hi; (2) the chart-only slice gains satisfy H_base - H_min + t_hi * δ < 3001 / 10 ^ 8, (H_base - H_min + (1 - τ_lo - δ) * cut * Real.logb 2 z - (H_base + t_lo - t_base) * δ) / 2 < 2932 / 10 ^ 8, and (2 * (H_base - H_min) + H_base * τ_hi + (t_hi - t_lo) * δ - (1 - τ_hi - δ) * binEntropy cut) / 2 < 0; and (3) with ε = 1 / 10 ^ 9, mm = 4572 / 10000, and ct = 24167 / 10 ^ 8, we have 519874 / 10 ^ 8 < θ + t_base * ct and for every dl ∈ [-ε, 0, ct], setting rh = 1 / 2 + max 0 dl + 2 * ε, ls = 1 - rh, and dr = t_base * ε * (3 / 2), both θ + (ls * (mm * Real.logb 2 z) - H_base * (rh - 1 / 2) - t_base * ε - dr) / 2 and θ + (H_base * (1 / 2) - ls * binEntropy mm - (rh - 1 / 2 - ε) - ε * rh - dr) / 2 exceed 519874 / 10 ^ 8.

- **C19 (`OuroborosTwoWindow.bellman_base_odds_bounds` — supporting; Paper 2 Section 3.3):**
  For every chart c : Fin 5, (baseOddLower12 c : ℝ) / 10 ^ 12 < baseProb c true < ((baseOddLower12 c + 1 : ℕ) : ℝ) / 10 ^ 12, every branch b : Bool satisfies (baseBranchLo12 c b : ℝ) / 10 ^ 12 < baseProb c b < (baseBranchHi12 c b : ℝ) / 10 ^ 12, and |2 * baseProb c true - 1| < 19 / 100.

- **C20 (`OuroborosTwoWindow.bellman_primal_100088819` — main; Paper 2 Theorem 5, `thm:bellman-primal`):**
  For every i, j : Fin 5 and m : Bool, (bellmanPrimalPot (pairIdx i j) : ℝ) > 0 and (if m then 100088819 / 10 ^ 8 else 1) * (√(baseProb i false * baseProb j (xor false m)) * (bellmanPrimalPot (pairIdx (stepChart i false) (stepChart j (xor false m))) : ℝ) + √(baseProb i true * baseProb j (xor true m)) * (bellmanPrimalPot (pairIdx (stepChart i true) (stepChart j (xor true m))) : ℝ)) ≤ (bellmanPrimalPot (pairIdx i j) : ℝ).

- **C21 (`OuroborosTwoWindow.bellman_dual_infeasible_100088820` — main; Paper 2 Theorem 6, `thm:bellman-dual`):**
  For any real z ≥ 100088820 / 10 ^ 8 and any positive potential V : Fin 5 → Fin 5 → ℝ (∀ i j, 0 < V i j), it is impossible that (if m then z else 1) * (√(baseProb i false * baseProb j (xor false m)) * V (stepChart i false) (stepChart j (xor false m)) + √(baseProb i true * baseProb j (xor true m)) * V (stepChart i true) (stepChart j (xor true m))) ≤ V i j holds for all i, j : Fin 5 and m : Bool.

### 1.3 60-State 2-Adic Carry Automaton and Paired-Product Optimization (`C22`–`C28`)

- **C22 (`OuroborosTwoWindow.swap_carry_state_invariant` — supporting; Paper 2 Theorem 7 swap invariance, `thm:carry-law`):**
  For any integers D, M, E, x, y satisfying D * y = M * x + E, we have M * x = D * y + (-E), (D * M) % 4 = (M * D) % 4, and (-E) % 2 = E % 2.

- **C23 (`OuroborosTwoWindow.affine_step_carry_transition` — main; Paper 2 Theorem 7, `thm:carry-law`):**
  For any integers D, M, E, x, y, x', y', A, B, a, b with D % 2 = 1, M % 2 = 1, A % 2 = 1, B % 2 = 1, D * y = M * x + E, 2 * x' = A * x + a, 2 * y' = B * y + b, and b % 2 = (a + E) % 2, setting D' = D * A, M' = M * B, num = A * B * E + D * A * b - M * B * a, E' = num / 2, s = (M * D) % 4, o = (E * D) % 4, and s' = (s * B * A) % 4 gives D' % 2 = 1, M' % 2 = 1, num % 2 = 0, D' * y' = M' * x' + E', (M' * D') % 4 = s', (B * o + b - s' * a) % 2 = 0, and (E' * D') % 2 = ((B * o + b - s' * a) / 2) % 2.

- **C24 (`OuroborosTwoWindow.suffix_tilt_pressure_cert` — supporting; Paper 2 Lemma 15, `lem:suffix-pressure`):**
  For every chart c : Fin 5, 2 ^ (-(3 / 25)) * (perronRowSum suffixVecR (3 / 25) c / suffixVecR c) < 2 ^ (994888886 / 10 ^ 9).

- **C25 (`OuroborosTwoWindow.carry_bellman_real_row` — supporting; Paper 2 Lemma 16, `lem:carry-bellman`):**
  For every i, j : Fin 5 and sIsThree, flip, oHigh : Bool, (if flip then 1002064 / 10 ^ 6 else 1) * (√(suffixProb i false * suffixProb j (xor false flip)) * (carryPotential (pairIdx (stepChart i false) (stepChart j (xor false flip))) (carryNextS i j sIsThree flip false) (carryNextF i j sIsThree flip oHigh false) : ℝ) + √(suffixProb i true * suffixProb j (xor true flip)) * (carryPotential (pairIdx (stepChart i true) (stepChart j (xor true flip))) (carryNextS i j sIsThree flip true) (carryNextF i j sIsThree flip oHigh true) : ℝ)) ≤ (carryPotential (pairIdx i j) sIsThree flip : ℝ).

- **C26 (`OuroborosTwoWindow.carry_paired_tree_uniform_const` — main; Paper 2 Theorem 8, `thm:carry-tree`):**
  For every depth L : ℕ, charts i, j : Fin 5, bits s, f : Bool, and shared-carry lift tree tree : CarryTree L, we have carryTreeSum i j s f tree ≤ (carryVMax : ℝ) / (carryVMin : ℝ) and (carryVMax : ℝ) / (carryVMin : ℝ) < 103 / 100.

- **C27 (`OuroborosTwoWindow.independent_mismatch_mgf_bound` — supporting; Paper 2 Lemma 17, `lem:mismatch-mgf`):**
  For any P : Fin 5 → Bool → ℝ and reals b, w satisfying 0 ≤ P c a for all c, a, P c false + P c true = 1 for all c, 0 ≤ b, |2 * P c true - 1| ≤ b for all c, and 0 ≤ w ≤ 1, every length L : ℕ and charts c₁, c₂ : Fin 5 satisfy pairedMismatchMGF P w L c₁ c₂ ≤ (1 - (1 - b ^ 2) / 2 + ((1 - b ^ 2) / 2) * w) ^ L.

- **C28 (`OuroborosTwoWindow.paired_product_0052334_uniform_saving` — main; Paper 2 Theorem 9, `thm:paired-slice`):**
  For all reals δ ≥ -(1 / 10 ^ 9) and d_r ≥ -(1 / 10 ^ 9), with θ = 517263295017 / 10 ^ 14, H = 1 - θ, t = 122 / 1129, u = 3 / 25, Hu = 994888886 / 10 ^ 9, β = 1 / 2, ε = 1 / 10 ^ 9, η = 5627 / 10 ^ 7, g = 608 / 10 ^ 7, qε = t * ε * (1 + β), logZ = Real.logb 2 (1002064 / 10 ^ 6), a = -Real.logb 2 (973 / 1000), and A = -Real.logb 2 (1 - ((1 - (19 / 100) ^ 2) / 2) * (1 - 973 / 1000)): we have θ + g > 52334 / 10 ^ 7 + 1 / 10 ^ 8, and either (η ≤ δ and g < t * δ), or (δ < η and, setting ρ = 1 - β + max 0 δ + 2 * ε and len = 1 - ρ, there exists b ≥ 0 with g ≤ (len * (H - Hu) - H * (ρ - 1 + β) + (u - t) * δ + (2 * t - u) * d_r + b * logZ - qε) / 2 and either b = 0 or g < (H * (ρ - β) + t * (δ - d_r) - max 0 (ρ + d_r - β) + len * A - a * b - ε * ρ - qε) / 2).

### 1.4 Five-Place Wrap Separation, Main Two-Window Bound, Scales, and Conjugate `T_c` Family (`C29`–`C36`)

- **C29 (`OuroborosTwoWindow.five_place_wrap_separation` — supporting, conditional on cited external literature hypothesis `SchlickeweiFivePlaceSubspace`; Paper 2 Lemma 14, `lem:separation`):**
  Assuming the cited external literature hypothesis SchlickeweiFivePlaceSubspace, for any reals τ, ε, η, σ, C with 0 < τ < 1, 0 < ε, 0 < η, 0 < σ, τ + η + ε + σ < 1, and 1 ≤ C, there exists k₀ : ℕ such that for every k ≥ k₀, every {3, 5, 7}-smooth D : ℕ (IsSmooth357 D) with Real.logb 2 (D : ℝ) / (k : ℝ) - 1 ≤ η, setting m = Nat.floor ((1 - τ) * k), ω = Real.logb 2 (D : ℝ) / (k : ℝ) - 1, and r₀ = Nat.ceil ((τ + max 0 ω + ε + σ) * k), for every r ≥ r₀, every real R with 0 ≤ R ≤ (k : ℝ) ^ C * 2 ^ (ε * k), and all integers d₁, d₂, t₁, t₂ satisfying |d₁ - t₁ * 2 ^ (k + m) / D| ≤ R, |d₂ - t₂ * 2 ^ (k + m) / D| ≤ R, |t₁| ≤ C * D * 2 ^ (-m), |t₂| ≤ C * D * 2 ^ (-m), and (2 : ℤ) ^ r ∣ (d₁ - d₂), we have d₁ = d₂.

- **C30 (`OuroborosTwoWindow.ouroboros_two_window_main` — main, conditional on cited external literature hypothesis `SchlickeweiFivePlaceSubspace`; Paper 2 Theorem 1, `thm:main`):**
  Assuming the cited external literature hypothesis SchlickeweiFivePlaceSubspace, (1) there exists k₀ : ℕ such that for every k ≥ k₀, ((shellSurvivors k).card : ℝ) ≤ 2 ^ ((1 - 52334 / 10 ^ 7 - 1 / 10 ^ 8) * k), and (2) there exists C > 0 such that for every natural number X ≥ 1, (N_T X : ℝ) ≤ C * (X : ℝ) ^ (9947666 / 10 ^ 7).

- **C31 (`OuroborosTwoWindow.subspace_scale_benchmarks` — main; Paper 2 Proposition 10(a), `prop:scales`):**
  All four ineffective Subspace scale benchmarks hold simultaneously: (1) for all reals δ_S > 0, N > 0, and k with δ_S * Real.logb 2 N < (1 / 10 ^ 9) * k and 8 / δ_S ≤ Real.logb 2 N, we have 8 * 10 ^ 9 < k; (2) for k_w = 36000000000, s_w = 22713482485, η₁ = 1 / (2 * 10 ^ 6), and ε = 1 / 10 ^ 9, we have s_w * Real.logb 2 3 < (1 + η₁) * k_w < (s_w + 1) * Real.logb 2 3 and 1495 / 10000 < Real.logb 2 ((199 / 100) ^ 2 * (3 * k_w / 4)) + s_w * Real.logb 2 3 + ε * k_w - (k_w + 18072) < 1496 / 10000; (3) 2 ^ ((1 / 10 ^ 9) * 38000000000) < 12 * 38000000000; and (4) with ε = 1 / 10 ^ 9, η = 5627 / 10 ^ 7, k₅₅ = 55000000000, ds₅₅ = 148 / 10 ^ 12, k₁₅₀ = 150000000000, and ds₁₅₀ = 54 / 10 ^ 12, we have Real.logb 2 (96 * k₅₅) < (ε - (3 / 2 + η) * ds₅₅) * k₅₅, 8 / ds₅₅ < (1 - ε) * k₅₅, Real.logb 2 (96 * k₁₅₀) < (ε - (2 + η) * ds₁₅₀) * k₁₅₀, and 8 / ds₁₅₀ < (1 - ε) * k₁₅₀.

- **C32 (`OuroborosTwoWindow.two_pow_mul_iterate_Tc` — supporting; Paper 2 Proposition 10(b) affine identity, `prop:scales`):**
  For any natural number c with c % 10 = 1 and any natural numbers k and n, 2 ^ k * (Tc c)^[k] n = decMultC c k n * n + c * decOffsetC c k n.

- **C33 (`OuroborosTwoWindow.Tc_coding_bijective` — supporting; Paper 2 Proposition 10(b) coding bijection, `prop:scales`):**
  For any natural number c with c % 10 = 1 and any natural number k, the map sending x : Fin (5 * 2 ^ k) to (chartOf x.val, decParityWordC c k x.val) : Fin 5 × (Fin k → Bool) is bijective.

- **C34 (`OuroborosTwoWindow.Tc_affine_step_carry_transition` — supporting; Paper 2 Proposition 10(b) carry invariance, `prop:scales`):**
  For any integers c, D, M, E, x, y, x', y', A, B, a, b with c % 2 = 1, D % 2 = 1, M % 2 = 1, A % 2 = 1, B % 2 = 1, D * y = M * x + c * E, 2 * x' = A * x + c * a, and 2 * y' = B * y + c * b, setting D' = D * A, M' = M * B, num = A * B * E + D * A * b - M * B * a, E' = num / 2, s = (M * D) % 4, o = (E * D) % 4, and s' = (s * B * A) % 4 gives b % 2 = (a + E) % 2, D' % 2 = 1, M' % 2 = 1, num % 2 = 0, D' * y' = M' * x' + c * E', (M' * D') % 4 = s', (B * o + b - s' * a) % 2 = 0, and (E' * D') % 2 = ((B * o + b - s' * a) / 2) % 2.

- **C35 (`OuroborosTwoWindow.Tc_explicit_cycles` — supporting; Paper 2 Proposition 10(b) explicit cycles, `prop:scales`):**
  The maps Tc 1, Tc 21, and Tc 31 exhibit the exact finite cycles: Tc 1 fixes 1 and cycles (5, 13, 20, 10); Tc 21 fixes 21 and cycles (1, 11, 16, 8, 4, 2) and (9, 51, 36, 18); and Tc 31 fixes 31 and cycles (1, 16, 8, 4, 2) and (5, 28, 14, 7, 40, 20, 10).

- **C36 (`OuroborosTwoWindow.ouroboros_Tc_two_window_bound` — main, conditional on cited external literature hypothesis `SchlickeweiFivePlaceSubspace`; Paper 2 Proposition 10(b) asymptotic, `prop:scales`):**
  Assuming the cited external literature hypothesis SchlickeweiFivePlaceSubspace, for every natural number c with c % 10 = 1, (1) there exists k₀ : ℕ such that for every k ≥ k₀, ((shellSurvivorsC c k).card : ℝ) ≤ 2 ^ ((1 - 52334 / 10 ^ 7 - 1 / 10 ^ 8) * k), and (2) there exists C > 0 such that for every natural number X ≥ 1, (N_Tc c X : ℝ) ≤ C * (X : ℝ) ^ (9947666 / 10 ^ 7).

---

## Section 2: Sole Cited External Literature Hypothesis and Non-Theorem Diagnostics (`BARRIERS.md`)

1. **Cited external literature hypothesis `OuroborosTwoWindow.SchlickeweiFivePlaceSubspace` (`external_literature_not_in_mathlib`):**
   - Used as an explicit `Prop` hypothesis parameter (never an axiom) by `C29` (`five_place_wrap_separation`), `C30` (`ouroboros_two_window_main`), and `C36` (`ouroboros_Tc_two_window_bound`).
   - States only the atomic two-variable, five-place (`S = {∞, 2, 3, 5, 7}`) specialization of H. P. Schlickewei, *The quantitative Subspace Theorem for number fields*, *Compositio Math.* **82** (1992), no. 3, 245–273, eqs. (1.3)–(1.5): for every `δ > 0`, there exist `H₀ : ℝ`, `R : ℕ`, and rational slopes `slopes : Fin R → ℚ` such that every coprime `(x, z) ∈ ℤ²` with `x ≠ 0`, `z ≠ 0`, `x ≠ z`, `max(|x|, |z|) ≥ H₀`, and `fivePlaceProduct x z < (x² + z²)^(-δ / 2)` satisfies `(z : ℚ) / (x : ℚ) = slopes i` for some `i : Fin R`.
   - Not formalized in Mathlib `v4.35.0` (requires adelic geometry of numbers, Schmidt–Schlickewei successive minima, Roth's lemma, and Vojta/Dyson auxiliary polynomials). Every original step of Paper 2 is proved inside pure-kernel Lean 4.
2. **Stage-1 witness rounding precision note (Proposition 10(a) / `C31`):**
   - At `k = 36,000,000,000` and `s = 22,713,482,485`, the exact quantity `log_2((1.99)^2 · (3 k / 4)) + s log_2 3 + ε k - (k + 18072)` equals `0.149558... ∈ (1495 / 10000, 1496 / 10000)`. Paper 2 version 2 rounded `0.149558...` to four decimal places as `0.1496`; `subspace_scale_benchmarks` certifies the exact open interval `(1495 / 10000, 1496 / 10000)`.
3. **Non-theorem descriptive material outside Lean (`BARRIERS.md`):**
   - Finite-shell numerical table (`k = 6..14` in `paper/draft2/recompute.py`): descriptive diagnostic statistics in Section 6, not a theorem claim.
   - Proposition 10(c) architectural remark: states that uniform two-parameter first-landing transport `E(X, Y) ≤ K X Y^(-0.0052334)` is explicitly separated into a separate paper rather than proved in Paper 2.
   - Prior Draft 2 `paper/draft2/trust-boundary.json` baseline (`68` declarations, `6/10` main results in Lean) is superseded by the upgraded `100`-declaration / `36`-compared-theorem `OuroborosTwoWindow` formalization.
