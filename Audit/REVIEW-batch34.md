# Batch 34 review: Roth's impossibility on every market with at least three agents per side

Module: `EconLean/Matching/StableImpossibilityGeneral.lean`. Frozen statements: `EconLean/Audit/Statements/Batch34.lean`.
Blueprint: `thm:roth-impossibility-general` in `chapters/matching.tex`.
Also changed: the Scope paragraph of `Matching/StableImpossibility.lean` (batch 31), which now points to the general theorem.

## Step 1: two context-isolated adversarial reviews (proofs stripped)

Neither reviewer found a Major issue.

- Reviewer A ran a brute force over 3000 random markets with |M| and |W| in {3, 4, 5}. It found 5178 stable matchings and no counterexample to `extU_restrict_stable`.
- Reviewer B checked every embedding exhaustively for |M| and |W| in {3, 4}. The stable sets restricted correctly, and there were 0 failures with non-strict tables.
- Reviewer B also checked that three is the threshold in the all-acceptable model. On 2×n markets with n ≤ 4, the men-optimal stable mechanism is strategy-proof.

Minor findings, all applied:
- The stale scope note in StableImpossibility.lean is updated.
- The overclaim "arbitrary strict rankings" now reads that one fixed enumeration ranking is used, and that one market suffices.
- The header now states the model: everyone is acceptable, preferences are strict, and with truncation two agents per side suffice. It also gives the threshold remark, which is not formalized.
- Added the cardinality form, `not_stable_strategyproof_of_card`.
- `extU` and the restriction lemma have clearer docstrings.

Not done: the formal 2×n converse. The `[DecidableEq M]` instance on the main theorem is kept, because `daMatching` and callers use it.

## Step 2: mechanical checks
- Full `lake build`: 8502 jobs, 0 warnings.
- `#print axioms` shows only standard axioms.
- `leanchecker` returned rc 0 on both modules.
- nanoda checked 8179 declarations with no typechecker errors.
- `leanblueprint pdf` builds.
