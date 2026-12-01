# Batch 32 review: MA(q) autocovariances

File: EconLean/Econometrics/TimeSeries/MAAutocov.lean (namespace Econ.TimeSeries.MA). Blueprint: sec:ma-autocov in chapters/econometrics5.tex.
Import added to EconLean.lean after TimeSeries.YuleWalkerPD.

## Step 1: adversarial statement review
Context-isolated agent: independent-econometrics32-statement_review.md. 0 defects, 4 nits.
- Nit 1 (covariance claim needs a probability measure): docstring fixed to say so, citing ma_mean.
- Nit 2 (cutoff sharpness): added `maAutocov_last` : γ(q) = σ² θ₀ θ_q.
- Nit 3 (θ₀ normalisation): added to the blueprint definition.
- Nit 4 (naming of def:white-noise vs IsWhiteNoise): left as is; the labels are distinct and both are cited.

## Step 2: mechanical checks
- `lake build EconLean`: no warnings, no errors.
- #print axioms: 13/13 declarations use only [propext, Classical.choice, Quot.sound]; no sorry.
- leanchecker EconLean.Econometrics.TimeSeries.MAAutocov: exit 0.
- nanoda (export of the 13 names plus dependencies): 37130 declarations, no typechecker errors (the usual "Unable to print axioms" pretty-printer note).
- leanblueprint pdf: success, 0 undefined references.
- Non-vacuity: `ma1_witness` (Rademacher white noise, MA(1) with any b: γ(0)=1+b², γ(±1)=b, γ(h)=0 for |h|≥2).
