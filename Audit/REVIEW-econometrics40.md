# Batch 40 review: specOf = maSpec, and the ARMA(1,1) spectrum

File: EconLean/Econometrics/TimeSeries/ARMASpectrum.lean (namespace Econ.TimeSeries.MA; imports ARSpectrum, MASpectrum, ARMAAutocov).
Blueprint: sec:arma-spectrum in chapters/econometrics5.tex. Import added to EconLean.lean after TimeSeries.ARSpectrum.

## Step 1: adversarial statement review
Context-isolated agent: independent-econometrics40-statement_review.md. 0 defects, 5 nits.
- Nit 1 (cancel theorem near-definitional): docstring now calls it a consistency check (ψ = δ₀).
- Nit 2 (witness lacks IsARMA conjunct): added.
- Nit 3 (stated on closed-form weights): added `arma11_psiW_specOf` in terms of psiW.
- Nit 4 (sign convention): stated in the blueprint and docstring (+b, not Box–Jenkins −θ).
- Nit 5 (def:spec-of wording): blueprint now says the tsum is 0 by convention if not summable.

## Step 2: mechanical checks
- `lake build EconLean`: no warnings, no errors.
- #print axioms: all declarations use only [propext, Classical.choice, Quot.sound]; no sorry.
- leanchecker EconLean.Econometrics.TimeSeries.ARMASpectrum: exit 0.
- nanoda: no typechecker errors (usual "Unable to print axioms" pretty-printer note).
- leanblueprint pdf: success, 0 undefined references.
- Non-vacuity: `arma11_spec_witness` (a = 1/2, any b, Rademacher noise).
