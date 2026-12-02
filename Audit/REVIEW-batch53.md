# Review: batch 53 — marriage markets with unacceptable partners

Files: `EconLean/Matching/Acceptable.lean` (new); header pointers in `Matching/RuralHospitals.lean` and
`Matching/StableImpossibility.lean`; frozen statements `EconLean/Audit/Statements/Batch53.lean`; blueprint
`thm:acceptable-partners` in `chapters/matching.tex` (after `thm:hm-rural-agent`).

## Content
- `AccBlocking`, `IsAccStable` (Roth–Sotomayor Def. 2.3, outside option worth 0; `0 < u` = acceptable);
  `isAccStable_iff_of_pos` (= `IsStableMatching` when everybody is acceptable).
- Bridge to Hatfield–Milgrom: contracts = mutually acceptable pairs (`AccPair`), unit-demand choice by rank
  (`lowerCard`), `accD_spec`/`accH_spec` (substitutes, IRC, agent-level LAD), `isStableAlloc_accToAlloc`,
  `isAccStable_accOfAlloc`, round trips `accToAlloc_accOfAlloc`, `accOfAlloc_accToAlloc`.
- `exists_isAccStable` (existence), `accStable_rural` (same men and same women matched in every stable matching).
- Truncation: `rothTrunc_stable` (Roth's 3×3 market: true stable set {μ_W, μ_M}, DA = μ_M gives w0 her 2nd
  choice; truncated report → unique stable matching μ_W gives her 1st choice); `IsAccStableMechanism`,
  `rothTrunc_manipulates` (every stable mechanism returning μ_M at the truth is manipulated by this truncation;
  the report is a genuine truncation: other rows unchanged, kept men a top segment with the same ranks).

## Check 1: two context-isolated adversarial reviews (proofs stripped)
Both: **no errors**; both brute-forced the 3×3 example in Python and confirmed the stable sets. Concerns and fixes:
1. Strictness hypotheses `Injective (um m)` too strong (excluded the truncated profile itself, whose unacceptable
   entries tie at 0). **Fixed**: all theorems now assume `Set.InjOn (um m) {w | 0 < um m w}` (strict over
   acceptable partners only), as in Roth–Sotomayor.
2. "Correspond" overstated (no round trip). **Fixed**: added both round-trip lemmas; docstring reworded.
3. Manipulation not stated as a theorem; DA not defined with unacceptable partners. **Fixed**: added
   `IsAccStableMechanism` and `rothTrunc_manipulates`; docstrings now say DA is applied only to the true market
   (everybody acceptable), and the claim is about any stable mechanism that is men-optimal at the truth.
4. Utility exactly 0 (tie with being single) silently unacceptable. **Documented** in the module header.
5. Citations: Ch. 4 / Roth–Rothblum now cited as "an instance of"; Thm 2.8 / 2.22 / Def 2.3 kept (both reviewers
   found them plausible).
6. Truncation property formalized as conjuncts of `rothTrunc_manipulates` (reviewer suggestion).
Not done: DA algorithm with unacceptable partners, lattice/men-optimality with unacceptable partners, general
truncation theorems (listed under "Not formalized").

## Check 2: machine checks
- Full `lake build` of the shared tree (9032 jobs): exit 0, 0 warnings.
- `#print axioms` on all 9 `frozen_b53_*`: only propext, Classical.choice, Quot.sound.
- `leanchecker` on `EconLean.Matching.Acceptable` and `EconLean.Audit.Statements.Batch53`: exit 0.
- nanoda over the export of all `frozen_b53_*` (11200 declarations incl. dependencies): no typechecker errors
  (the usual single "Unable to print axioms" pretty-printer message).
- `leanblueprint pdf`: exit 0. No `sorry`; all lines ≤ 100 characters.
