# Review: batch 38, stable strategy-proof matching on small markets (converse to Roth)

File: `EconLean/Matching/StableStrategyProofSmall.lean`; frozen statements
`EconLean/Audit/Statements/Batch38.lean`; blueprint `thm:stable-sp-small` (matching.tex).
Docstring-only updates: `Matching/StableImpossibility.lean`, `Matching/StableImpossibilityGeneral.lean`.

## Content
- `daMatching_women_strategyproof_of_card_le_two`: with ≤ 2 men, men-proposing DA is strategy-proof
  for women (case split: distinct favourites ⇒ `daMatching_eq_tops`; common favourite w₀ ⇒ she gets
  her favourite man, and other women's reports do not change stability).
- `womenDA` via `transposeMatching`; stable and two-sided strategy-proof with ≤ 2 women.
- `exists_stable_strategyproof_iff`: a stable two-sided strategy-proof mechanism exists iff
  card M ≤ 2 ∨ card W ≤ 2 (combined with batch 34). Examples: 2×5 exists, 3×3 does not.

## Step 1: two context-isolated adversarial reviews
Both verdicts OK (the first attempt was interrupted by a usage limit and resumed). Brute force over all
strict profiles: DA women-SP at 1×n and 2×n (n ≤ 5 / ≤ 4), fails at 3×2 (24 cases), 4×2, 3×3; womenDA
SP at 3×1, 3×2, 4×2; every helper lemma true, `isStable_of_change_of_commonTop` fails with 3 men.
Findings and resolution:
1. Converse is not from the literature: header now says it is proved here for the no-truncation
   model and contrasts with Roth–Sotomayor Thm 4.4 (truncation).
2. Stale docstrings in StableImpossibility(General).lean ("converse not formalized"; a wrong 2×2
   argument): both now point to this file.
3. `huw'` required all rows injective: weakened to the deviator's row, matching
   `IsMatchingStrategyProof`.
4. Wording: "she gets her favourite man in every stable matching".

## Step 2: mechanical checks
- Full `lake build`: 8222 jobs, 0 warnings, no `sorry`.
- `#print axioms`: propext, Classical.choice, Quot.sound only.
- `leanchecker EconLean.Matching.StableStrategyProofSmall`: OK.
- nanoda over all theorems of the file and Batch38: 8958 declarations, no typechecker errors.
- `leanblueprint pdf`: builds. Frozen statements compile.
