# Review: behavioral round 38 (CPE respects FOSD iff η(λ−1) ≤ 1)

File: `EconLean/Behavioral/CPEDominance.lean` (extends `Econ.ReferenceDependence`).
Frozen statements: `EconLean/Audit/Statements/BehavioralXXXVIII.lean` (5 theorems).
Blueprint: `thm:beh-kr-cpe-fosd` in behavioral.tex (after `thm:beh-kr-cpe-general`).

## Step 1: adversarial statement review (context-isolated agent)
No MAJOR findings: survival-function FOSD (P(X > t) ≤ P(Y > t) ∀t) is the standard weak
FOSD; the layer-cake identity U = a + ∫ₐᵇ G(S), G(s) = s − ks(1 − s), re-derived; hypotheses
of `cpeU_fosd` are the economic ones and allow different index types; `cpeU_fosd_iff` over a
common `Fin n` is a fair stand-in (pad with zero-probability outcomes); citations OK.
MINOR findings, addressed in the header:
1. States that padding reduces any pair of finite lotteries to a common `Fin n`.
2. Notes that `cpeU_eq_integral` uses only Σp = 1, not p ≥ 0.
3. Says "weakly" respects FOSD.

## Step 2: mechanical checks
- Full `lake build EconLean` on the shared tree: success (8274 jobs), no warnings.
- `#print axioms` on 5 library + 5 frozen theorems: only propext, Classical.choice, Quot.sound.
- leanchecker: CPEDominance and BehavioralXXXVIII pass.
- leanexport + nanoda: 36411 declarations, no typechecker errors.

Note: the round-37 imports (CPEGeneral, BehavioralXXXVII) had disappeared from the shared
EconLean.lean (overwritten around 16:21 UTC); re-inserted in place with sed together with
this round's lines.
