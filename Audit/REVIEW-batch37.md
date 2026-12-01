# Review: batch 37, Conway's lattice theorem, women's side

File: `EconLean/Matching/StableLatticeDual.lean`; frozen statements
`EconLean/Audit/Statements/Batch37.lean`; blueprint `thm:stable-lattice-dual` (matching.tex).
Also a docstring-only update in `Matching/StableLattice.lean` (batch 36) pointing to this file.

## Content
- `menJoin_eq_some_iff` (men's join = women's meet), `menMeet_eq_some_iff` (men's meet = women's join).
- `WomenPrefers`, `menPrefers_iff_womenPrefers`: on stable matchings the men's and women's orders are opposite.
- `woman_prefers_right_of_man_prefers_left` (Knuth + uniqueness, with existence of her ν-partner),
  `woman_prefers_left_of_man_prefers_right` (decomposition lemma), `menJoin_comm`.
- Witness `latEx_menJoin_womenMeet` on the 4×4 market of batch 36.

## Step 1: two context-isolated adversarial reviews (statements only)
Both verdicts: minor. Brute force over ~3000 random markets up to 4×4 (unequal sides) found no
counterexample to either iff or either lemma. Findings and resolution:
1. Header claimed "orders are opposite" without an order theorem: added `WomenPrefers` and
   `menPrefers_iff_womenPrefers`.
2. Example claimed every woman strictly loses but witnessed only woman 0: added a conjunct that each
   woman's two partners differ.
3. Stale "not formalized" note in StableLattice.lean: now points here.
4. Hidden-vacuity risk in the unprimed lemma (∀ over ν-partners): conclusion now also asserts existence.
5. Confusing primed/unprimed names: renamed to `woman_prefers_right_of_man_prefers_left` /
   `woman_prefers_left_of_man_prefers_right`.
Not done (nit): deriving the example from `menJoin_eq_some_iff`; it is checked directly instead.

## Step 2: mechanical checks
- Full `lake build`: 8218 jobs, 0 warnings, no `sorry`.
- `#print axioms`: standard axioms only (example: propext only).
- `leanchecker` on StableLatticeDual and StableLattice: OK.
- nanoda over all theorems of both files and Batch37: 8768 declarations, no typechecker errors.
- `leanblueprint pdf`: builds.
- Frozen statements compile against the library.
