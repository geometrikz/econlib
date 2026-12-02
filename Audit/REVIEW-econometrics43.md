# Econometrics batch 43: lag-3 PACF, and inversion/Parseval for linear processes

Files (namespace Econ.TimeSeries.MA):
- EconLean/Econometrics/TimeSeries/PACF3.lean
- EconLean/Econometrics/TimeSeries/LinearProcessInversion.lean

Imports: both after TimeSeries.LinearProcessSpectrum in EconLean.lean.
Blueprint: sec:pacf3 and sec:linproc-inversion in chapters/econometrics5.tex.

## Results
### PACF3
- dl21, pacf3: Durbin–Levinson φ₃₃ (B–D Prop. 5.2.1).
- pacf3_of_solution: pacf3 is the last coefficient of the order-3 Yule–Walker solution. This justifies the definition.
- pacf3_of_yw, ar2_causal_pacf3, ar1_pacf3: the PACF cuts off after lag 2 for AR(2), and for AR(1).
- ma1_pacf3, ma1_pacf3_ne_zero: α₃ = b³/((1+b²)(1+b⁴)) = b³(1−b²)/(1−b⁸) (B–D Ex. 3.4.2).
- Witnesses with Rademacher noise:
  - ar2_pacf3_witness: AR(2) with φ = (5/6, −1/6) has α₂ = −1/6, α₃ = 0.
  - ma1_pacf3_witness: MA(1) with b = 1 has α₃ = 1/4.

### LinearProcessInversion
- linAutocov_summable, linProc_inversion: ∫(σ²/2π)|ψ(e^{−iω})|² cos kω = σ²Σψ_jψ_{j+k}.
- linProc_parseval: (1/2π)∫|ψ|² = Σψ_j².
- hasSum_inv_succ_pow_four, zeta_parseval_witness: ψ_j = 1/(j+1)² gives ∫ s = γ(0) = π⁴/90.

## Check 1: context-isolated adversarial review
Report: Audit/independent-econometrics43-statement_review.md.
- 0 defects. Numerical checks: pacf3 vs a 3×3 Toeplitz solve on 4000 random ρ (max error 1.5e-13); MA(1), AR(2), Parseval and ζ(4) all checked.
- Nits addressed:
  - 2: documented when pacf3 is meaningful.
  - 7: added the missing \uses label.
  - 8: fixed the witness docstring chain.
- Nits not acted on:
  - 1, 3, 4: harmless, disclosed restrictions (bounded noise, σ² = 1 for MA(1), ar1_pacf3 stated on the autocovariance function alone).
  - 5: negative lags follow by symmetry.
  - 6: the witness exercises the specOf form, not the |ψ|² form directly; linProc_inversion and linProc_parseval only need Σ|ψ| < ∞, so they are not vacuous.

## Check 2: Comparator / proof reverifiers
- #print axioms: 15/15 standard
- lake build EconLean: warning-free; no sorry
- leanchecker: exit 0 for both modules
- nanoda: no typechecker errors
- leanblueprint pdf: 0 undefined references
