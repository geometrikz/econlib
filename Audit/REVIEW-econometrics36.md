# Batch 36 review: the autocorrelation function

File: EconLean/Econometrics/TimeSeries/Autocorrelation.lean (namespace Econ.TimeSeries.MA; imports ARYuleWalkerCausal).
Blueprint: sec:acf in chapters/econometrics5.tex. Import added to EconLean.lean after TimeSeries.ARYuleWalkerCausal.

## Step 1: adversarial statement review
Context-isolated agent: independent-econometrics36-statement_review.md. 0 defects, 5 nits.
- Nit 1 (uncentred moments): noted in the header and the blueprint.
- Nit 2 (formula-level results): header note says linAutocov_zero_ge / ar1_acf / arma11_acf_succ are about the formula and points to linProc_autocov / arma_causal_autocov.
- Nit 3 (ar2_lagPoly_roots docstring): reworded to "every root is 2 or 3".
- Nit 4 ("stationary" in the AR(2) witness): witness now also exports mean zero; docstring and blueprint reworded.
- Nit 5 (general AR(2) formulas cited but not proved): added `ar_causal_acf_rec` (ρ(h) = Σ φⱼ ρ(h−1−j), h ≥ 1, for the causal AR(p+1)), with blueprint thm:ar-acf-rec.

## Step 2: mechanical checks
- `lake build EconLean`: no warnings, no errors.
- #print axioms: 12/12 declarations use only [propext, Classical.choice, Quot.sound]; no sorry.
- leanchecker EconLean.Econometrics.TimeSeries.Autocorrelation: exit 0.
- nanoda: 50478 declarations, no typechecker errors (usual "Unable to print axioms" pretty-printer note).
- leanblueprint pdf: success, 0 undefined references.
- Non-vacuity: `ar2_acf_witness` (causal AR(2) with roots 2, 3; Rademacher noise; ρ(1) = 5/7, ρ(2) = 3/7).
