# Batch 31 review: no stable matching mechanism is strategy-proof (Roth 1982)

Module: `EconLean/Matching/StableImpossibility.lean`. Frozen statements: `EconLean/Audit/Statements/Batch31.lean`.
Blueprint: `thm:roth-impossibility` in `chapters/matching.tex`.

## Step 1: two context-isolated adversarial reviews (proofs stripped)
Both reviewers found no Major issues. Each brute-forced the 3x3 example in Python, and both confirmed the stable sets and DA outcomes. They agreed that real-valued (cardinal) reports, stability required only at strict profiles, and strict-only misreports all make the impossibility stronger.

Minor and Nit findings, all applied:
- Uncertain citation numbers ("Thm. 3", "Example 4.5", "Cor. 4.8") were removed; the file now cites Roth (1982) and Roth–Sotomayor Thm. 4.4.
- Added non-vacuity witnesses. `isStableMatchingMechanism_daMatching` shows DA is a stable mechanism. `isMatchingStrategyProof_const` shows constant mechanisms are strategy-proof.
- Added the corollary `not_matchingStrategyProof_daMatching`.
- Added `Function.Injective (natU rothWomen' 0)` as a conjunct of `daMatching_women_manipulable`.
- Docstrings now say:
  - why the example is 3x3 (with complete lists no 2x2 example works),
  - that "no truncation" refers to this example only,
  - which agents deviate,
  - that the scope is 3x3 (the extension to larger markets is not formalized),
  - that cardinal reports only enlarge the class of mechanisms ruled out.
- Names were prefixed (`IsMatchingStrategyProof`, `IsStableMatchingMechanism`) to avoid clashing with `Econ.IsStrategyProof` in Mechanism/GreenLaffont.

## Step 2: mechanical checks
- Full `lake build`: 8332 jobs, 0 warnings.
- `#print axioms` on all headline and frozen theorems: propext, Classical.choice, Quot.sound only.
- `leanchecker` on EconLean.Matching.StableImpossibility and EconLean.Audit.Statements.Batch31: rc 0.
- nanoda on the export of the headline and frozen declarations (8623 declarations): no typechecker errors. The one pretty-printer error is the usual cosmetic one.
- `leanblueprint pdf` builds.
