# Batch 37 review: the spectral density of a finite moving average

File: EconLean/Econometrics/TimeSeries/MASpectrum.lean (namespace Econ.TimeSeries.MA; imports MAAutocov, Mathlib.Analysis.SpecialFunctions.Integrals.Basic).
Blueprint: sec:ma-spectrum in chapters/econometrics5.tex. Import added to EconLean.lean after TimeSeries.Autocorrelation.

## Step 1: adversarial statement review
Context-isolated agent: independent-econometrics37-statement_review.md. 0 defects, 4 nits.
- N1 (maSpec is a formula, link to the process): header note explains the link (ma_autocov, maAutocov_cutoff) and that maSpec_eq needs hq.
- N2 (complex forms only in docs): header says only the real form is proved.
- N3 (witness only cites the process): ma1_spec_witness now also exports the Autocov conjunct for the Rademacher MA(1).
- N4 (blueprint hypotheses implicit; equation numbers): blueprint states θ_j = 0 for j > q and the link to thm:ma-autocov, notes integral_maSpec needs no condition; equation numbers removed from the header.

## Step 2: mechanical checks
- `lake build EconLean`: no warnings, no errors.
- #print axioms: 11/11 declarations use only [propext, Classical.choice, Quot.sound]; no sorry.
- leanchecker EconLean.Econometrics.TimeSeries.MASpectrum: exit 0.
- nanoda: no typechecker errors (usual "Unable to print axioms" pretty-printer note).
- leanblueprint pdf: success, 0 undefined references.
- Non-vacuity: `ma1_spec_witness` (Rademacher MA(1), any b).
