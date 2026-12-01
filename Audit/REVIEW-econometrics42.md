# Econometrics batch 42: spectrum of a general linear process

File: EconLean/Econometrics/TimeSeries/LinearProcessSpectrum.lean (namespace Econ.TimeSeries.MA)
Import: after TimeSeries.ARMASpectralInversion in EconLean.lean
Blueprint: sec:linproc-spectrum in chapters/econometrics5.tex
New Mathlib dependency: Mathlib.NumberTheory.ZetaValues (built from source; it was not prebuilt).

## Results
- abs_le_tsum_abs, summable_abs_cross: Σ_h Σ_j |ψ_j||ψ_{j+h+1}| ≤ (Σ|ψ|)².
- linProc_specOf: for Σ|ψ_j| < ∞, specOf(linAutocov σ² ψ)(ω) = (σ²/2π)((Σψ_j cos jω)² + (Σψ_j sin jω)²) (Hamilton 6.1.14; Brockwell–Davis Thm 4.4.1).
  - Proof: truncate to MA(N) (specOf_eq_maSpec, maSpec_eq), then pass to the limit with Tannery's theorem.
- linProc_specOf_nonneg: s ≥ 0 when σ² ≥ 0.
- hasSum_inv_succ_sq, zeta_spec_witness: ψ_j = 1/(j+1)² (not an ARMA) with Rademacher noise.
  - The process has mean zero, Autocov holds, and the spectrum formula holds.
  - s ≥ 0, and s(0) = π³/72.

## Check 1: context-isolated adversarial review
Report: Audit/independent-econometrics42-statement_review.md.
- Lean statements: 0 defects. Numerical agreement to 2e-15, and s(0) = π³/72 to 30 digits.
- Blueprint: 1 defect, a broken \uses label (thm:linproc-autocov). Fixed to thm:linear-process-autocov, and the label was also added to the witness.
- Nits addressed:
  - The blueprint now says only the real form is formalized and names the process.
  - The witness now includes the mean-zero conjunct.
- Nit 4 (only absolutely summable weights with bounded noise are covered, not L²) is already disclosed in LinearProcessAutocov.lean.

## Check 2: Comparator / proof reverifiers
- #print axioms: 6/6 standard [propext, Classical.choice, Quot.sound]
- lake build EconLean: warning-free; no sorry
- leanchecker: exit 0
- nanoda: no typechecker errors
- leanblueprint pdf: 0 undefined references
