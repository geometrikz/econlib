# Batch 38 review: MA(q) spectral inversion and the lag-2 PACF

Files: EconLean/Econometrics/TimeSeries/MASpectralInversion.lean, EconLean/Econometrics/TimeSeries/PACF.lean (namespace Econ.TimeSeries.MA).
Blueprint: sec:ma-spectral-inversion and sec:pacf2 in chapters/econometrics5.tex. Imports added to EconLean.lean after TimeSeries.MASpectrum.

## Step 1: adversarial statement review
Context-isolated agent: independent-econometrics38-statement_review.md. 0 defects, 5 nits (+1 docstring slip).
- Nit 1 (complex form claimed): header now says only the cosine form is proved.
- Nit 2 (ρ(1)² ≠ 1 redundant for causal AR): kept as a hypothesis, docstring explains why it always holds.
- Nit 3 (AR(1) "cuts off" overclaim): reworded to lag 2 only; σ² ≠ 0 hypothesis kept (harmless).
- Nit 4 (MA(1) nonzero claim unproved): added `ma1_pacf2_ne_zero`; σ² = 1 noted as w.l.o.g.
- Nit 5 (blueprint hypothesis / \uses): blueprint states the ρ(1)² ≠ 1 assumption; removed unused \uses edge.
- Docstring slip in ar2_pacf2_witness: fixed.

## Step 2: mechanical checks
- `lake build EconLean`: no warnings, no errors.
- #print axioms: 11/11 declarations use only [propext, Classical.choice, Quot.sound]; no sorry.
- leanchecker on both modules: exit 0.
- nanoda: no typechecker errors (usual "Unable to print axioms" pretty-printer note).
- leanblueprint pdf: success, 0 undefined references.
- Non-vacuity: `ma1_inversion_witness`, `ar2_pacf2_witness`, `ar2_pacf2_witness_general`.
