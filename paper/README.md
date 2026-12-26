# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact-arithmetic verifier and emitter for ouroboros-two-window D3. | Sections 1, 3, 4, 6 | 1 s |
| `paper/figures/make_carry_automaton_and_slices.py` | Generate Figure 3: 60-State Carry Potential & Paired-Product Slice Gains. | not named in the text | 3 s |
| `paper/figures/make_climb_and_bellman_wall.py` | Generate Figure 2: Eight-Stage Exponent Climb and the p_0 + p_1 = 1 Wall. | not named in the text | 2 s |
| `paper/figures/make_discovery_architecture.py` | Generate Figure 1: Discovery, Proof & Verification Architecture (Draft 2). | not named in the text | 5 s |
| `paper/figures/make_figures.py` | Regenerate all figures for ouroboros-two-window Draft 3. | Section 6 | 9 s |
| `paper/figures/make_hero_ouroboros_two_window.py` | Generate Page-1 Panoramic Hero Graphic for ouroboros-two-window (Draft 2). | not named in the text | 1 s |
| `paper/figures/make_scales_and_finite_shells.py` | Generate Figure 4: Subspace Scale Anatomy and Exhaustive Finite Shells. | not named in the text | 2 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte, but for the lines shown below. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

`figures/discovery_architecture.out` is the file recorded for the paper. A new run gives 1 of its lines in other words, with the same numbers and verdicts:

    line 2, recorded:  Layout: 3-column governed discovery/proof/trust-boundary schematic (Draft 3)
    line 2, new run:   Layout: 3-column governed discovery/proof/trust-boundary schematic (Draft 4)

These files belong to the edition 2026-12-21-v4 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `ef0e54635ff8377526174e3adfaa5c5b2a5b90d1ca11441ba9b6f2cdb4d12d7f`; of this copy: `68fcefab6afe087838b777a0ae7c6b3190e732933224b43cf3b9e628d61054ab`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
