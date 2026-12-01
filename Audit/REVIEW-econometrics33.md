# Batch 33 review: autocovariances of a linear process (MA(∞))

File: EconLean/Econometrics/TimeSeries/LinearProcessAutocov.lean (namespace Econ.TimeSeries.MA; imports MAAutocov, PsiWeights, Mathlib.Analysis.Normed.Group.Tannery). Doc-only scope edit in MAAutocov.lean pointing here.
Blueprint: sec:linear-process-autocov in chapters/econometrics5.tex. Import added to EconLean.lean after TimeSeries.MAAutocov.
Note for the integrator: Mathlib.Analysis.Normed.Group.Tannery was not in the prebuilt Mathlib cache here; `lake build` builds it in a few seconds.

## Step 1: adversarial statement review
Context-isolated agent: independent-econometrics33-statement_review.md. 0 defects, 6 nits.
- Nit 1 (ARMA(1,1) not tied to psiW): added `arma11_psiW_closed` and `arma11_psiW_autocov_zero`.
- Nit 2 (only γ(0) for ARMA(1,1)): stated in the Scope.
- Nit 3 (bounded noise, one-sided weights, absolute summability, finite measure): spelled out in the Scope; blueprint says "finite (e.g. probability) measure".
- Nit 4 (witness does not export white noise / bound): witness now exports IsWhiteNoise, the bound |ε| ≤ 1, and γ(1) = γ(0)/2; docstring says the Yule–Walker match is numerical and Innovation is not derived.
- Nit 5 (MAAutocov scope note stale): updated.
- Nit 6 (loose §3.5 citation): softened to "cf.".

## Step 2: mechanical checks
- `lake build EconLean`: no warnings, no errors.
- #print axioms: 18/18 declarations use only [propext, Classical.choice, Quot.sound]; no sorry.
- leanchecker on LinearProcessAutocov and MAAutocov: exit 0.
- nanoda: 37326 declarations, no typechecker errors (the usual "Unable to print axioms" pretty-printer note).
- leanblueprint pdf: success, 0 undefined references.
- Non-vacuity: `ar1_causal_witness` (Rademacher noise; causal AR(1) solves the recursion pathwise, mean 0, γ(h) = (4/3)(1/2)^|h|).
