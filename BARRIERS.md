# Formalization Scope and Irreducible Barriers (`ouroboros-two-window`)

## Coverage Summary

All **17 of 17** numbered theorems, propositions, and lemmas of Paper 2 (*Two-Window Passage and Correlated 2-Adic Carry Coupling for Decimal Ouroboros*, version 2) are formalized in pure-kernel Lean 4 (`OuroborosTwoWindow`, `v4.35.0` + Mathlib `v4.35.0`: `11` `.lean` files, `10,486` lines, `100` `#print axioms`-verified declarations in `Verify.lean`, `36/36` compared theorems in `Challenge.lean` ↔ `Solution.lean`, `53` transitive public definitions/inductives, `135` `Sanity.lean` declarations, zero `sorry` outside `Challenge.lean`, zero `admit`, zero `native_decide`, standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}` only).

- **33 of 36 compared theorems** (`10` of `12` main theorems and `23` of `24` supporting theorems, covering 14 of 17 paper claims plus the unconditional halves of Proposition 10) are proved **completely unconditionally** in Lean 4 + Mathlib.
- **3 of 36 compared theorems** (`five_place_wrap_separation`, `ouroboros_two_window_main`, `ouroboros_Tc_two_window_bound` — corresponding to Lemma 14, Theorem 1, and the asymptotic half of Proposition 10(b)) are proved in Lean 4 **parameterized explicitly** by the single external literature hypothesis `SchlickeweiFivePlaceSubspace` (never axiomatized).
- **Non-vacuity & definition calibration (`Sanity.lean`):** `29` non-vacuity witnesses cover all `29` binder-bearing compared theorems after stripping the cited `SchlickeweiFivePlaceSubspace` hypothesis (`7` compared theorems are zero-binder after stripping), plus `53` affirmative and `53` negative tests covering all `52` testable public definitions/inductives and Lean's equation-compiler auxiliary `CarryTree.brecOn.go`.
- **Supersession of pre-upgrade baseline:** This formalization completely supersedes the earlier 68-declaration (`2,785`-line, `6/10` main results in Lean) baseline recorded in `paper/draft2/trust-boundary.json`.

## Sole Irreducible External Literature Barrier

1. **`OuroborosTwoWindow.SchlickeweiFivePlaceSubspace` (`external_literature_not_in_mathlib`):**
   - **Published source:** H. P. Schlickewei, *The quantitative Subspace Theorem for number fields*, *Compositio Math.* **82** (1992), no. 3, 245–273, equations (1.3)–(1.5) (restating Schlickewei 1990), instantiated at the five places `S = {∞, 2, 3, 5, 7}` in two variables with linear forms `(X - Z, Z)` at `∞` and `(X, Z)` at `p ∈ {2, 3, 5, 7}`.
   - **Why irreducible in Mathlib `v4.35.0`:** The `p`-adic Schmidt–Schlickewei Subspace Theorem (geometry of numbers over adeles, index theorem / Roth's lemma, Dyson/Vojta auxiliary polynomials across archimedean and non-archimedean places) is not present in Mathlib `v4.35.0` and is a multi-thousand-line standalone number-theory library project.
   - **Anti-bloat compliance:** `SchlickeweiFivePlaceSubspace` states ONLY the atomic external five-place Subspace Theorem conclusion. Every original step of Paper 2 — primitive reduction, five-place product upper bound, slope-gap extraction, wrap separation (Lemma 14), exact 60-state carry-tree pairing for every `T_c` (`c ≡ 1 (mod 10)`), Cauchy–Schwarz collision split, close-pair MGF and soft-lift bounds, `O(k^6)` slice summation, and dyadic shell summation (Theorem 1 & Proposition 10(b)) — is proved in full inside Lean 4.

## Non-Theorem Diagnostics and Architectural Remarks Outside Lean

1. **Finite-shell computational table (`k = 6..14` in `paper/draft2/recompute.py`):** Descriptive numerical diagnostics of finite-shell collision statistics included for exposition in Section 6; not a theorem claim.
2. **Stage-1 witness margin rounding note (Proposition 10(a)):** Exact arithmetic gives `log_2((1.99)^2 · (3 k / 4)) + s log_2 3 + ε k - (k + 18072) = 0.149558... ∈ (0.1495, 0.1496)` at `k = 3.6 × 10^{10}`, `s = 22,713,482,485`. Paper 2 version 2 rounded `0.149558...` to four decimal places as `0.1496`; `subspace_scale_benchmarks` certifies the exact rigorous interval `(1495 / 10000, 1496 / 10000)`.
3. **Proposition 10(c) architectural separation remark:** States that uniform two-parameter first-landing transport `E(X, Y) ≤ K X Y^(-0.0052334)` is explicitly separated into a separate manuscript rather than proved in Paper 2; this is a scope boundary statement rather than a theorem proved in Paper 2.
4. **Unread background references (`[to check]` in `paper/draft2/references-checked.md`):** The 7 classical background entries not read in full primary text are excluded from `formalization.yaml` `sources`, which lists only the companion paper and the 4 directly-read primary texts (`schlickewei1992`, `evertseferretti2013`, `lagarias1985`, `nashida2026`).
