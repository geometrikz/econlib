# Review: batch 54 — optimal stable matchings with unacceptable partners

Files: `EconLean/Matching/AcceptableOptimal.lean` (new); "Not formalized" note updated in `Matching/Acceptable.lean`;
frozen statements `EconLean/Audit/Statements/Batch54.lean`; blueprint `thm:acceptable-optimal` in
`chapters/matching.tex` (after `thm:acceptable-partners`).

## Content
- `exists_accStable_menOptimal` / `_womenOptimal`: men-optimal & women-pessimal stable matching (and dual), with
  unacceptable partners, from Hatfield–Milgrom's doctor-optimal/hospital-pessimal allocation via the batch-53 bridge
  (helpers `exists_accD_ge`, `exists_accH_ge`, `menPrefers_of_accD`, `womenPrefers_of_accH`).
- `womenPrefers_of_menPrefers` (opposition of interests, pairwise), `womenPessimal_of_menOptimal`.
- `eq_of_menPrefers_antisymm` (IR only), `eq_of_womenPrefers_antisymm`, `accStable_menOptimal_unique`,
  `accStable_womenOptimal_unique`.
- `daMatching_accMenOptimal`: on fully acceptable markets, men-proposing DA computes the men-optimal stable matching.
- `roth_menOptimal`: in Roth's 3×3 market, `rothMenOpt` is stable and men-optimal, `rothWomenOpt` stable and
  women-optimal, and they differ.

## Check 1: two context-isolated adversarial reviews (proofs stripped)
Both: **no errors**; argument order of MenPrefers/WomenPrefers verified; reviewer A enumerated all 34 partial
matchings of Roth's market in Python and confirmed the stable, men-optimal and women-optimal sets. Fixes:
1. `roth_menOptimal` stated only "any optimal μ equals …" (vacuous alone) and repeated a truncation conjunct.
   **Fixed**: now positive (stable and optimal) for both sides, plus `rothMenOpt ≠ rothWomenOpt`; duplicate dropped.
2. Pairwise opposition of interests missing. **Added** `womenPrefers_of_menPrefers`, `womenPessimal_of_menOptimal`.
3. `eq_of_menPrefers_antisymm` assumed full stability. **Weakened** to individual rationality.
4. Women-side uniqueness and the DA link missing. **Added** `accStable_womenOptimal_unique`, `daMatching_accMenOptimal`.
5. Stale "Not formalized" note in `Acceptable.lean`. **Updated**.
6. Roth–Sotomayor theorem numbers uncertain (2.12/2.13 vs 2.13/2.14). **Changed** to "§2.4".
Not done: DA with unacceptable partners; lattice with unacceptable partners.

## Check 2: machine checks
- Full `lake build` of the shared tree (9044 jobs): exit 0, 0 warnings.
- `#print axioms` on all 7 `frozen_b54_*`: only propext, Classical.choice, Quot.sound.
- `leanchecker` on `EconLean.Matching.AcceptableOptimal` and `EconLean.Audit.Statements.Batch54`: exit 0.
- nanoda over the export of all `frozen_b54_*` (11137 declarations incl. dependencies): no typechecker errors
  (the usual single "Unable to print axioms" pretty-printer message).
- `leanblueprint pdf`: exit 0. No `sorry`; all lines ≤ 100 characters.
