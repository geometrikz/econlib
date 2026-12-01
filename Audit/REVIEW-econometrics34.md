# Batch 34 review: autocovariances of a causal ARMA process

File: EconLean/Econometrics/TimeSeries/ARMAAutocov.lean (namespace Econ.TimeSeries.MA; imports LinearProcessAutocov, PsiARMA). Doc-only header fixes in LinearProcessAutocov.lean (batch 33).
Blueprint: sec:arma-autocov in chapters/econometrics5.tex. Import added to EconLean.lean after TimeSeries.LinearProcessAutocov.

## Step 1: adversarial statement review
Context-isolated agent: independent-econometrics34-statement_review.md. 0 defects, 6 nits.
- N1 (bounded noise, no uniqueness): already disclosed in the Scope.
- N2 (no L² membership in the stationarity statement): added `memLp_linProc` and a `MemLp (x t) 2` conjunct to `arma_causal_autocov`; docstring notes covariances need a probability measure.
- N3 (witness drops white noise / bound / mean): `arma11_causal_witness` now exports all three.
- N4 (stale LinearProcessAutocov header): fixed ("finite (e.g. probability) measure"; pointer to ARMAAutocov for γ(h), h ≥ 1).
- N5 (wrong blueprint \uses edge): now thm:psi-summable-witness.
- N6 (unverifiable equation numbers): removed; citation is to §3.5.

## Step 2: mechanical checks
- `lake build EconLean`: no warnings, no errors.
- #print axioms: 5/5 declarations use only [propext, Classical.choice, Quot.sound]; no sorry.
- leanchecker on ARMAAutocov and LinearProcessAutocov: exit 0.
- nanoda: 50460 declarations, no typechecker errors (usual "Unable to print axioms" pretty-printer note).
- leanblueprint pdf: success, 0 undefined references.
- Non-vacuity: `arma11_causal_witness` (Rademacher noise, a = 1/2, any b).
