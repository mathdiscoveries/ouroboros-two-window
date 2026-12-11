# `OuroborosTwoWindow` — Lean 4 Formalization

Pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of *Two-Window Passage and Correlated 2-Adic Carry Coupling for Decimal Ouroboros* (version 3).

Companion paper and verification archive: [https://mathdiscoveries.org/results/ouroboros-two-window](https://mathdiscoveries.org/results/ouroboros-two-window).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Scope & Structure

All **19 of 19** numbered theorems, propositions, and lemmas of the companion preprint (version 3: `12` main + `7` supporting) are formalized across **36 compared theorems** (`Challenge.lean` intentionally holds the 36 Palomar Comparator specification `sorry` placeholders; `Solution.lean` and the audited `OuroborosTwoWindow` library across `11` `.lean` files / `10,530` lines / `100` `#print axioms` theorems explicitly queried in `Verify.lean` prove `33` unconditional theorems + `3` asymptotic theorems parameterized explicitly by `SchlickeweiFivePlaceSubspace`, with zero `sorry`, zero `admit`, zero `native_decide`, and standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}` only; Palomar Comparator checks `Solution.lean` against `Challenge.lean` in the submission pipeline):

- `OuroborosTwoWindow/Defs.lean` — the 53 Challenge specification definitions and inductives (`T10`, `Tc`, 5-chart transitions, Perron transfer law, `perronRadius`, `sigma10`, `binEntropy`, `baseVec`, `bellmanPrimalPot`, `suffixVec`, `carryPotential`, `CarryTree`, `carryTreeSum`, `pairedMismatchMGF`, `padicAbs`, `fivePlaceProduct`, `SchlickeweiFivePlaceSubspace`, `IsSmooth357`, `shellSurvivorsC`, `NeverDropsC`, `N_Tc`, `N_T`) in pure term mode matching the corresponding declarations in `Challenge.lean` (checked locally for definitionally equal kernel statements across all 36 compared theorems in `comparator.json`; `comparator.json` selects 36 theorems and no standalone definitions; separate from additional auxiliary library definitions such as `checkCarryRow`, `dualCoord`, `dualCoeffInt`, and `NeverDrops`).
- `OuroborosTwoWindow/ChartCoding.lean` — 5-chart decimal coding bijection modulo `5 · 2^k`, affine formula, multiplier non-uniqueness, Perron transition law and word-weight lower bound, strong connectivity, diagonal constancy, and independent mismatch MGF bound.
- `OuroborosTwoWindow/CarryAutomaton.lean` — exact 2-adic affine-step and swap carry invariance in `ℤ`, suffix-tilt `u = 3/25` probability brackets, pure-kernel 200-ordered-row (120-unordered-row) carry Bellman certificate at `z = 1.002064` under the fixed suffix test-vector law `suffixProb := perronProb suffixVecR (3/25)`, and uniform depth-independent paired-tree bound `< 103 / 100` over shared-carry lift trees (`CarryTree L`, one shared high lift bit per parent node).
- `OuroborosTwoWindow/Certificates.lean` — pure-kernel `atanh` logarithm bounds, suffix-tilt pressure `< 2^0.994888886`, refined one-window pressure `> 0.00517263295017` and numerical lower-bound certificates `1 - log_2(1 + (19/100)^r)` at `r = 4` (`> 0.9981`) and `r = 6` (`> 0.99993`), base-tilt odds enclosure with bias `< 19/100`, chart-pair Bellman primal (`z = 1.00088819`, Theorem 6) and dual (`z ≥ 1.00088820`, Theorem 7) theorems giving `z = 1.00088819` feasible and no `z ≥ 1.00088820` feasible (`z_*(baseProb) ∈ [1.00088819, 1.00088820]`, every feasible `z < 1.00088820`) for the explicit `baseVecR` branch law `baseProb := perronProb baseVecR (122/1129)`, and uniform `> 0.0052334 + 10⁻⁸` paired-product saving theorem (Theorem 10).
- `OuroborosTwoWindow/PerronAndScales.lean` — Lemma 13(b) & Lemma 15 intercept/never-dropping floors, Proposition 4 exact Perron symmetry, Collatz–Wielandt characterizations and convexity of `perronRadius`, Proposition 3 three-point bracket `0.0051726329501765 < sigma10 < 0.00517263295019`, Proposition 5 chart-only slice ceiling and soft-lift `0.00519874`, Proposition 11 numerical arithmetic scale benchmarks, and Proposition 12 odd-offset `T_c` (`c ≡ 1 (mod 10)`) coding, carry, and explicit cycle theorems.
- `OuroborosTwoWindow/TwoWindowMain.lean` — Lemma 16 (`five_place_wrap_separation`), generalized `T_c` 60-state carry-tree pairing, Theorem 1 (`ouroboros_two_window_main`), and Proposition 12 asymptotic bound (`ouroboros_Tc_two_window_bound`) parameterized explicitly by `SchlickeweiFivePlaceSubspace` (never axiomatized; see `BARRIERS.md`).
- `Challenge.lean` / `Solution.lean` / `comparator.json` — standalone Mathlib-only Palomar Challenge specification and re-exporting Solution module (`36/36` compared theorems).
- `OuroborosTwoWindow/Sanity.lean` — `135` Sanity declarations: `29` non-vacuity witnesses for all `29` binder-bearing compared theorems after stripping the cited `SchlickeweiFivePlaceSubspace` hypothesis (`7` compared theorems are zero-binder after stripping; for the infeasibility theorem `bellman_dual_infeasible_100088820`, the witness also omits `hfeas`, exhibiting an admissible `z ≥ 1.00088820` and a positive candidate potential `V > 0` before the feasibility constraint whose impossibility is the theorem's conclusion), plus `53` affirmative and `53` negative tests covering the `52` testable Challenge specification definitions/inductives in `Challenge.lean` and `CarryTree.brecOn.go` (not every auxiliary definition in the proof library).
- `OuroborosTwoWindow/Verify.lean` — `#print axioms` audit across all `100` public theorems in all five proof modules.
- `https://mathdiscoveries.org/results/ouroboros-two-window` — companion write-up and canonical claim ledger (`C1`–`C36`) aligned 1-to-1 with `Challenge.lean`.

## Building & Checking

`lake build` builds the default targets (`OuroborosTwoWindow`, `OuroborosTwoWindow.Sanity`, `Challenge`, and `Solution`). To also build and run the axiom verification module (`Verify.lean`), run the commands below:

```sh
lake build
lake build OuroborosTwoWindow.Verify
lake env lean OuroborosTwoWindow/Verify.lean
```

## Prior Work and Antecedents

- **Hans Peter Schlickewei**, *"The quantitative Subspace Theorem for number fields"* (`https://www.numdam.org/item/CM_1992__82_3_245_0/`) — Read primary open-access Numdam PDF pp. 245-247 directly. Provides eqs. (1.3)-(1.5) and height normalizations (1.6)-(1.8) instantiated at five places {infinity, 2, 3, 5, 7} via SchlickeweiFivePlaceSubspace (never axiomatized in Lean).
- **Jan-Hendrik Evertse and Roberto G. Ferretti**, *"A further improvement of the Quantitative Subspace Theorem"* (`https://doi.org/10.4007/annals.2013.177.2.4`) — Read primary open-access Annals PDF pp. 522-525 (Theorem 3.1, eqs. (3.9)-(3.10)). Quantitative Subspace Theorem context for porting explicit line-count bounds to five places.
- **Jeffrey C. Lagarias**, *"The 3x + 1 problem and its generalizations"* (`https://doi.org/10.1080/00029890.1985.11971528`) — Read primary scanned journal pages pp. 9, 11-12 (Theorems D and F). Classical one-window baseline contrasted with decimal sigma_10.
- **H. Nashida**, *"A strict improvement of the Terras-type bound for integers with long Collatz stopping times"* (`https://doi.org/10.5281/zenodo.23019994`) — Read primary open-access Zenodo PDF pp. 1-4, Prop. 15.5, Rem. 16.3, Secs. 17-18. Contrast between effective 2-adic linear-form bounds and ineffective Subspace bounds, and 3n + d transfer parallel to T_c.

## License

Apache-2.0 (see `LICENSE`).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
