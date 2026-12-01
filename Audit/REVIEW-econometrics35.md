# Batch 35 review: the causal AR satisfies the Yule–Walker equations

File: EconLean/Econometrics/TimeSeries/ARYuleWalkerCausal.lean (namespace Econ.TimeSeries.MA; imports ARMAAutocov).
Blueprint: sec:ar-yule-walker-causal in chapters/econometrics5.tex. Import added to EconLean.lean after TimeSeries.ARMAAutocov.

## Step 1: adversarial statement review
Context-isolated agent: independent-econometrics35-statement_review.md. 0 defects, 4 nits.
- Nit 1 (witness docstring overclaims): `ar1_yule_walker_witness` now also exports `Autocov`; docstring reworded to cite `ar_causal_yule_walker`.
- Nit 2 (blueprint \uses missing thm:linear-process-autocov): added.
- Nit 3 (citation missing B–D §3.3): added.
- Nit 4 (AR results in namespace MA): left as is; cosmetic, names consistent with blueprint.

## Step 2: mechanical checks
- `lake build EconLean`: no warnings, no errors.
- #print axioms: 7/7 declarations use only [propext, Classical.choice, Quot.sound]; no sorry.
- leanchecker EconLean.Econometrics.TimeSeries.ARYuleWalkerCausal: exit 0.
- nanoda: 50422 declarations, no typechecker errors (usual "Unable to print axioms" pretty-printer note).
- leanblueprint pdf: success, 0 undefined references.
- Non-vacuity: `ar1_yule_walker_witness` (φ = 1/2, Rademacher noise; forces γ(0) = 4/3).
