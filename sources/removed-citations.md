# Removed Unread Background Citations (`ouroboros-two-window`)

- **Unread classical background references note** (previously item 4 of `findings/ouroboros-two-window/lean/BARRIERS.md`, referencing the 7 background keys `terras1976`, `matthewswatts1984`, `matthewswatts1985`, `seneta1981`, `ridout1958`, `schlickewei1977`, `schlickewei1990`).
  - **Action:** Removed item 4 from `findings/ouroboros-two-window/lean/BARRIERS.md` on 2026-12-03 (G4 Option (b)).
  - **Reason:** Those 7 classical background entries were already excluded from `findings/ouroboros-two-window/lean/formalization.yaml` and `.zenodo.json` because their primary texts were not read in full and no theorem or proof in `OuroborosTwoWindow` depends on them (the sole external hypothesis `SchlickeweiFivePlaceSubspace` cites read-in-full `schlickewei1992` from Numdam, and the Collatz–Wielandt brackets are proved directly in Lean). Removing item 4 eliminates the stale pointer to the legacy Draft 2 reference ledger from the reader-exported `BARRIERS.md`.
  - **Receipt preservation note:** `papers/ouroboros-two-window/draft3/references-checked.md` is untouched so the Draft 3 receipt stays byte-identical.
