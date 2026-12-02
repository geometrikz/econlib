# Econometrics batch 44: PACF of any order and the AR cutoff

File: EconLean/Econometrics/TimeSeries/PACFGeneral.lean (namespace Econ.TimeSeries.MA)
Import: after TimeSeries.LinearProcessInversion in EconLean.lean
Blueprint: sec:pacf-general in chapters/econometrics5.tex

## Results
- pacf γ m: the lag-(m+1) PACF, the last entry of Γ_{m+1}⁻¹(γ(1), …, γ(m+1)) (Hamilton eq. 4.8.6; B–D Def. 3.4.2).
- pacf_of_solution: pacf equals the last coefficient of any solution when Γ is invertible.
- pacf_zero: α₁ = ρ(1).
- pacf_one: α₂ = pacf2 (consistency with batch 38).
- padCoef, sum_padCoef, ar_causal_pacf: for a causal autoregression with p+1 lags and bounded white noise (σ² > 0), α_{m+1} = φ_{p+1} if m = p and 0 if m > p.
  - Invertibility of every Γ comes from toeplitz_posDef, so no rank hypothesis is needed.
- ar2_pacf_witness: φ = (5/6, −1/6), Rademacher noise. IsAR, mean zero and Autocov hold, and α₁ = 5/7, α₂ = −1/6, α_m = 0 for m ≥ 3.

## Check 1: context-isolated adversarial review
Report: Audit/independent-econometrics44-statement_review.md.
- 0 defects. Numerical Toeplitz solves confirm the witness, and pacf_one = pacf2 to machine precision.
- Nits addressed:
  - 1: AR(p+1) indexing is spelled out.
  - 3: added \uses thm:toeplitz-pd and def:yule-walker.
  - 6: the witness now includes mean zero.
  - 7: the pacf docstring has the singular-matrix caveat.
- Nits not acted on:
  - 2: the names pacf_zero/pacf_one follow the Lean index; the docstrings explain the lag.
  - 4: bounded noise loses no generality.
  - 5: linAutocov is tied to the process by ar_causal_yule_walker.

## Check 2: Comparator / proof reverifiers
- #print axioms: 8/8 standard
- lake build EconLean: warning-free; no sorry
- leanchecker: exit 0
- nanoda: no typechecker errors
- leanblueprint pdf: 0 undefined references
