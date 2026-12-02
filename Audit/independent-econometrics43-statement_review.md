# Independent statement review: PACF3.lean and LinearProcessInversion.lean

Scope: the theorem statements and definitions in
`EconLean/Econometrics/TimeSeries/PACF3.lean` and `EconLean/Econometrics/TimeSeries/LinearProcessInversion.lean`,
the definitions they use (`acf`, `pacf2`, `linAutocov`, `maAutocov`, `specOf`, `psiW`, `lagPoly`, `ar2φ`, `IsAR`,
`linProc_specOf`, `specOf_inversion`, `ma1_witness`, `zeta_spec_witness`), and the blueprint sections
"The lag-3 partial autocorrelation" and "Spectral inversion and Parseval for a linear process" in
`blueprint/src/chapters/econometrics5.tex`. I did not check the proofs.

References: Hamilton (1994) §4.8 and §6.1 (eqs. 6.1.14–15); Brockwell and Davis (1991) §3.4 (Ex. 3.4.2), §5.2 (Prop. 5.2.1), §4.3–4.4.

## Verdict

**No DEFECTs found.** All formulas match the references and pass the numerical checks. The witnesses are tied to
actual processes (`IsAR` together with `Autocov`, or `Autocov` alone). There are 8 NITs, listed below.

## Numerical checks (numpy)

| Check | Result |
|---|---|
| `pacf3` vs φ₃₃ from solving the 3×3 Toeplitz Yule–Walker system, for 2000 random MA(5) ACFs | max error 6.7e-16 |
| Same check for 2000 random spectral-mixture ACFs, ρ(h)=Σ wᵢ cos(h λᵢ) | max error 1.5e-13 |
| MA(1): φ₃₃ vs b³/((1+b²)(1+b⁴)) vs B&D −(−b)³(1−b²)/(1−b⁸), for b ∈ {0.3, −0.7, 1, 2, −1.5, 0.999} | all agree to about 1e-15; b=1 gives 1/4 |
| AR(2) with φ=(5/6, −1/6), ψ-weights truncated at 400 terms | φ₂₂ = −0.16667, φ₃₃ ≈ −1.8e-16, `pacf3` ≈ −2.6e-16 |
| Inversion ∫(σ²/2π)\|ψ(e^{−iω})\|² cos kω = σ² Σψⱼψⱼ₊ₖ, random geometrically damped ψ (N=60), σ²=1.7, k=0,1,3,7 | agree to about 1e-15 |
| Parseval (1/2π)∫\|ψ\|² = Σψⱼ² | 4.616534227398638 on both sides |
| Σ_{j≥0} 1/(j+1)⁴ vs π⁴/90 | 1.0823232337 on both sides |
| (also) s(0) = (π²/6)²/(2π) = π³/72 (from `zeta_spec_witness`) | agree |

## PACF3.lean

- **`dl21`, `pacf3` (definitions).** These match Durbin–Levinson (B&D Prop. 5.2.1) with v-normalisation:
  φ₂₁ = φ₁₁ − φ₂₂φ₁₁ = ρ(1)(1−α₂), and
  φ₃₃ = (ρ(3) − φ₂₁ρ(2) − φ₂₂ρ(1)) / (1 − φ₂₁ρ(1) − φ₂₂ρ(2)).
  The denominator equals v₂/γ(0) = det R₃ / det R₂. The numerical check confirms that `pacf3` equals φ₃₃. Correct.
- **`pacf3_of_solution`.** The equations e1–e3 are exactly ρ(k) = Σⱼ aⱼ ρ(k−j) for k = 1, 2, 3, with ρ(0) = 1 and ρ(−1) = ρ(1) already substituted. This is Hamilton's α₃⁽³⁾ (last coefficient of the regression on 3 lags). The hypotheses `ρ(1)² ≠ 1` and `hD` together are equivalent to R₂ and R₃ being nonsingular, so they are the right conditions and can be satisfied (the MA(1) case satisfies them). Correct.
- **`pacf3_of_yw`.** This is the AR(2) recursion at lags 1–3, with ρ(0)=1 and ρ(−1)=ρ(1) substituted. The conclusion α₃ = 0 is the correct cutoff. Correct.
- **`ar2_causal_pacf3`.** The condition that every root of `lagPoly` (1 − φ₁z − φ₂z²) lies outside the unit circle is the causality condition. The statement concerns `linAutocov σ² (psiW φ δ₀)`, which is the causal AR(2) autocovariance. Correct.
- **`ar1_pacf3`.** Correct. Note that it holds for a = 0 too.
- **`ma1_pacf3`, `ma1_pacf3_ne_zero`.** These match B&D Ex. 3.4.2 at h = 3, α(3) = −(−θ)³/(1+θ²+θ⁴+θ⁶) = θ³/((1+θ²)(1+θ⁴)), with θ = b (B&D convention X_t = Z_t + θZ_{t−1}). The formula holds for every real b, including non-invertible |b| ≥ 1. Correct.
- **`ar2_pacf3_witness`, `ma1_pacf3_witness`.** Both are tied to concrete processes on `coins ℤ` with Rademacher noise. The AR(2) witness gives `IsAR ar2φ` and `Autocov`; the MA(1) witness gives `Autocov` of `maProc`. The values −1/6, 0 and 1/4 are correct. The lag polynomial 1 − (5/6)z + (1/6)z² has roots 2 and 3. Correct.

## LinearProcessInversion.lean

- **`linAutocov_summable`.** It states Σ_{h≥0} |γ(h+1)| < ∞, which is exactly the hypothesis form that `specOf_inversion` takes. Correct.
- **`linProc_inversion`.** This is Hamilton eq. 6.1.15 combined with 6.1.14 in real form. The quantity (Σψⱼ cos jω)² + (Σψⱼ sin jω)² equals |ψ(e^{−iω})|². The right side σ²Σψⱼψⱼ₊ₖ equals γ(k). Correct (checked numerically).
- **`linProc_parseval`.** Correct.
- **`hasSum_inv_succ_pow_four`.** This is ζ(4) = π⁴/90, shifted to start at j=0. Correct.
- **`zeta_parseval_witness`.** It gives `Autocov` of the actual `linProc` with Rademacher noise, ∫ specOf γ = γ(0), and γ(0) = π⁴/90. Correct.

## Blueprint

All `\uses` labels in the two sections exist in `econometrics5.tex`, each exactly once. These are thm:pacf2-yw, thm:ar-acf-rec,
thm:ar-causal-acf1, thm:acf-ar1-arma11, thm:pacf2-ar1-ma1, thm:ma1-witness, thm:ar2-acf-witness,
thm:ar2-pacf2-witness, thm:linproc-spectrum, thm:specof-inversion, lem:summable-abs-cross, thm:zeta-spec-witness,
def:pacf3, thm:pacf3-ar, thm:pacf3-ma1 and thm:linproc-inversion. The blueprint statements match the Lean statements, including the explicit
"bounded white noise of variance σ²>0" restriction.

## Findings

1. **NIT: extra hypotheses in `ar2_causal_pacf3`.** The conclusion depends only on (φ, σ²), but the theorem also assumes
   a white noise ε on some finite measure space, bounded by some K. These come from `ar_causal_yule_walker`. Hamilton needs neither
   bounded noise nor any noise at all for this algebraic fact. The statement is not vacuous, because the AR(2) witness instantiates it, but it is narrower than the textbook statement.
   The blueprint states the restriction openly.
2. **NIT: degenerate values of `pacf3`.** `pacf3` is a closed formula and returns junk values in degenerate cases: if γ(0)=0, if
   ρ(1)²=1, or if det R₃=0, where Lean's x/0 = 0 applies. The link to the PACF holds only through `pacf3_of_solution` under its two
   non-degeneracy hypotheses. This is standard, and the docstring says so implicitly.
3. **NIT: `ar1_pacf3` is stated for the function `linAutocov σ² (aʲ)`, not for a process.** It is not tied to an `IsAR` witness in this file.
   It is tied to one elsewhere (Autocorrelation and PACF files). It requires σ² ≠ 0 rather than σ² > 0, which is harmless because acf is scale-invariant.
4. **NIT: `ma1_pacf3` fixes σ² = 1.** This is harmless, since the ACF does not depend on scale, and the docstring says so.
5. **NIT: `linProc_inversion` covers only k ∈ ℕ.** Negative lags follow from evenness, but they are not stated. This is consistent with
   `specOf_inversion`.
6. **NIT: the witness does not use the Parseval statement.** `zeta_parseval_witness` states ∫ `specOf` γ = γ(0) and does not
   use the |ψ|² form of `linProc_parseval` or `linProc_inversion`. As a non-vacuity witness it does not exercise those two
   statements directly. Their only hypothesis is Σ|ψⱼ| < ∞, so they are trivially non-vacuous anyway.
7. **NIT: blueprint proof and `\uses` disagree.** In thm:zeta-parseval-witness, the proof says "Apply Theorem specof-inversion", but
   `\uses` lists thm:linproc-inversion and thm:zeta-spec-witness, not thm:specof-inversion. The dependency is reached
   transitively through linproc-inversion, so the graph is not broken, but the text and the dependency list differ.
8. **NIT: the witness docstring claims more than the conjunction states.** The `zeta_parseval_witness` docstring says "γ(0) = ∫ s = Σ 1/(j+1)⁴ = π⁴/90". The
   Lean conjunction states only ∫ s = γ(0) and γ(0) = π⁴/90. The Σ 1/(j+1)⁴ step is in the separate lemma
   `hasSum_inv_succ_pow_four`. The docstring is accurate in substance.

I did not check the citations against the books directly. They are consistent with the sibling files: Hamilton eqs. 6.1.14–15, B&D Cor. 4.3.2, Thm. 4.4.1,
Ex. 3.4.2 and Prop. 5.2.1. The formulas themselves match the textbook results named above.
