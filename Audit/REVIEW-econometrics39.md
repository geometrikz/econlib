# Batch 39 review: innovation variance bounds and the AR(1) spectrum

Files: EconLean/Econometrics/TimeSeries/InnovationBound.lean, EconLean/Econometrics/TimeSeries/ARSpectrum.lean (namespace Econ.TimeSeries.MA).
Blueprint: sec:innovation-bound and sec:ar-spectrum in chapters/econometrics5.tex. Imports added to EconLean.lean after TimeSeries.PACF.

## Step 1: adversarial statement review
Context-isolated agent: independent-econometrics39-statement_review.md. 0 defects, 6 nits.
- Nit 1 (hypothesis description): docstring and blueprint now describe Innovation (only t = 1 used) and the separate E[ε₁²] = σ² hypothesis.
- Nit 2 (hσ redundant in ar_causal_acf1_sq_lt): kept; harmless.
- Nit 3 (specOf on non-summable γ): docstring notes the tsum convention.
- Nit 4 (specOf vs maSpec): already stated as not proved; unchanged.
- Nit 5 (witness not tied to the process): ar1_spec_witness now exports the Autocov conjunct from ar1_causal_witness.
- Nit 6 (specOf without its own blueprint definition): added def:spec-of.

## Step 2: mechanical checks
- `lake build EconLean`: no warnings, no errors.
- #print axioms: 12/12 declarations use only [propext, Classical.choice, Quot.sound]; no sorry.
- leanchecker on both modules: exit 0.
- nanoda: no typechecker errors (usual "Unable to print axioms" pretty-printer note).
- leanblueprint pdf: success, 0 undefined references.
- Non-vacuity: ar2_causal_pacf2' applies to ar2φ (ar2_pacf2_witness_general's hypotheses); ar1_spec_witness (s(0) = 2/π, s(π) = 2/(9π)).
