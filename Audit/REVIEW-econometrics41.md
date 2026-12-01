# Econometrics batch 41: spectral inversion for AR(1) and ARMA(1,1)

File: EconLean/Econometrics/TimeSeries/ARMASpectralInversion.lean (namespace Econ.TimeSeries.MA)
Import: after TimeSeries.ARMASpectrum in EconLean.lean
Blueprint: sec:arma-spectral-inversion in chapters/econometrics5.tex

## Results
- integral_cos_succ_mul_cos, specOf_inversion: if Σ_{h≥1}|γ(h)| < ∞ then ∫_{−π}^{π} s(ω) cos(kω) dω = γ(k) for all k ∈ ℕ (Brockwell–Davis Cor. 4.3.2; Hamilton 6.1.15). Proved by the M-test (continuous_tsum), dominated convergence (intervalIntegral.hasSum_integral_of_dominated_convergence) and cosine orthogonality.
- ar1_summable, ar1_inversion, integral_cos_div_poisson: ∫ cos(kω)/(1−2a cos ω+a²) dω = 2π aᵏ/(1−a²) for |a| < 1.
- arma11_summable, arma11_inversion: the ARMA(1,1) spectrum returns γ(0) = σ²(1+2ab+b²)/(1−a²) and γ(n+1) = σ² aⁿ(a+b)(1+ab)/(1−a²).
- Witnesses tied to actual processes (Autocov conjunct):
  - ar1_inversion_witness: a = 1/2, Rademacher noise, ∫ cos(kω)/(2π(5/4 − cos ω)) = (4/3)(1/2)ᵏ.
  - arma11_inversion_witness: a = 1/2, b = 1, γ(0) = 4, γ(1) = 3.

## Check 1: context-isolated adversarial statement review
Report: Audit/independent-econometrics41-statement_review.md. It found 0 defects and checked every formula numerically (max error 1e−12).
Nits addressed:
1. Documented that only the cosine form is proved; the sine part vanishes by evenness.
2. Title changed from "absolutely summable autocovariance" to "AR(1) and ARMA(1,1)".
3. Added the ARMA(1,1) witness with b ≠ 0.
4. Blueprint now restates the +b convention and references thm:arma11-spectrum.
6. Citation now gives B–D §4.4 Thm 4.4.2 for the ARMA densities.
Kept as is: nit 5, because helper lemmas are listed in \lean{} by convention.

## Check 2: Comparator / proof reverifiers
- #print axioms: 9/9 [propext, Classical.choice, Quot.sound]
- lake build EconLean: warning-free
- leanchecker: exit 0
- nanoda: no typechecker errors (only the usual "Unable to print axioms" pretty-printer note)
- leanblueprint pdf: 0 undefined references
- No sorry.
