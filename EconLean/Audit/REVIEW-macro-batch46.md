# Review: macro batch 46 (n-dimensional Blanchard–Kahn)

Module: `EconLean/Macro/DSGE/BlanchardKahnGeneral.lean`. Frozen statements:
`EconLean/Audit/Statements/MacroBatch46.lean` (`frozen_bkg46_*`).

## Adversarial statement review (context-isolated agent, 2026-12-01)

Round 1: no MAJOR. MINOR points, all fixed:
1. Sims (2002) citation overclaimed (QZ / singular lead matrix). Deviations now say explicit form only; Sims cited for counting logic.
2. Homogeneous system (no forcing) undisclosed. Now disclosed.
3. Indeterminacy only gave one extra solution. Added `solutions_infinite_of_card_lt` (infinite solution set).
4. Example too degenerate (P = 1, no policy function). Added `example_coupled` (P ≠ 1, policy c_t = -(2/3) k_t proved), `example_nonexistence`, `example_indeterminacy`.
5. Rank condition stated on the P block, not the textbook Q block. Jacobi equivalence noted in Deviations (not formalized).
6. Counting necessary but not sufficient was not stated. Added `rank_failure`; also `exists_iff`.

Round 2: no MAJOR or MINOR. Wording notes ("continuum", "sunspots") fixed.

## Machine checks
- Compiles warning-free; `lake build EconLean.Audit.Statements.MacroBatch46` OK.
- `#print axioms`: 33 declarations, all `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for the module and MacroBatch46.
- nanoda: 19,397 declarations, no typechecker errors (usual 1 pretty-printer error).
