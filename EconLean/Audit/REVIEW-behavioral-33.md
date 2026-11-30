# Review: behavioral round 33 (Gabaix–Laibson shrouding with partial education λ)

Files: `EconLean/Behavioral/ShroudedEducation.lean` (new; namespace `Econ.Shrouding.Market`)
and a one-line header edit in `EconLean/Behavioral/ShroudedAttributes.lean` (points to the
new file instead of saying λ < 1 is not covered).
Frozen statements: `EconLean/Audit/Statements/BehavioralXXXIII.lean` (7 theorems).
Blueprint: `thm:beh-gl-education` in behavioral.tex (Behavioral IO section, uses `thm:beh-gl`).

## Step 1: adversarial statement review (context-isolated agent)
No false or vacuous statements. Findings, all addressed:
1. (borderline MAJOR) `shrouded_equilibrium_iff` only covered unshrouding deviations with
   rate λ; it now also requires `profitShrouded ≤ 0`, so it is a genuine no-deviation iff.
2. The profitable witness `(p*, e)` ties rivals and uses deviator-favoring tie-breaking;
   header now says so (undercutting works under tie-sharing, not formalized).
3. Base file header updated to point to the new file.
4. Header explains `ĉ ≤ e` also forces `ĉ ≤ v̂`, without which the claim fails.
5. Header states that education is market-wide and the deviator charges one add-on price.
Non-vacuity: `example_shrouded` (α = 1/2), `example_unshrouded` (α = 1/4), λ = 1/2.

## Step 2: mechanical checks
- Full `lake build EconLean` on the shared tree: success (8156 jobs), no warnings.
- `#print axioms` on 7 library + 7 frozen theorems: only propext, Classical.choice, Quot.sound.
- leanchecker: ShroudedEducation, ShroudedAttributes, BehavioralXXXIII pass.
- leanexport + nanoda: 7409 declarations, no typechecker errors.
