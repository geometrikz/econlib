# Independent statement review: `ARMASpectrum.lean` (econometrics40)

File: `EconLean/Econometrics/TimeSeries/ARMASpectrum.lean`
Blueprint: `econometrics5.tex`, `sec:arma-spectrum`
Dependencies read: `ARSpectrum.lean` (`specOf`, `hasSum_pow_cos`, `one_sub_two_mul_cos_pos`),
`MASpectrum.lean` (`maSpec`), `MAAutocov.lean` (`maAutocov`, `maAutocov_cutoff`),
`LinearProcessAutocov.lean` (`linAutocov`, `arma11_linAutocov_zero`, `arma11_psiW_closed`),
`ARMAAutocov.lean` (`arma11_linAutocov_succ`, `arma11_causal_witness`), plus `ARMA.IsARMA` and
`ARMA.psiW` / `psiW_arma11` to check the sign convention. Read-only review; nothing was built.

## Reference
Hamilton (1994) §6.1: s(ω) = (σ²/2π)|1+θe^{−iω}|²/|1−φe^{−iω}|², which for ARMA(1,1) is
σ²(1+2θ cos ω+θ²)/(2π(1−2φ cos ω+φ²)). With θ = −φ the result is white noise, σ²/(2π).

## Conventions checked
- `specOf γ ω = (1/2π)(γ(0) + 2 Σ_{h≥0} γ(h+1) cos((h+1)ω))`. This is the real form of
  Hamilton's (1/2π) Σ_h γ_h e^{−iωh} for even γ, so the normalisation matches (1/2π, no σ² factored out).
- `maSpec σ2 θ q ω = (1/2π) Σ_{|h|≤q} maAutocov σ2 θ q h · cos(hω)`. This is consistent.
- ARMA(1,1) sign. `IsARMA c φ w x : x t = c + Σ φ_j x(t−1−j) + w t` with
  `w t = Σ θ_j ε_{t−j} = ε_t + b ε_{t−1}`, so x_t = a x_{t−1} + ε_t + b ε_{t−1}, which is Hamilton's
  φ = a, θ = b. `psiW_arma11` gives ψ₀ = 1 and ψ_{j+1} = aʲ(a+b). This is correct for that
  convention: the MA sign enters as +b, and the spectrum numerator 1+2b cos ω+b² follows.
- Autocovariances. γ(0) = σ²(1+2ab+b²)/(1−a²) and γ(n+1) = σ²aⁿ(a+b)(1+ab)/(1−a²) are
  Hamilton's (3.5.x) / Brockwell–Davis values.
- Hand checks of the final formula: at a = 0 it gives the MA(1) value σ²(1+2b cos ω+b²)/2π; at
  b = 0 it gives the AR(1) value. The identity (1+2ab+b²)D + 2(a+b)(1+ab)(cos ω − a) =
  (1−a²)(1+2b cos ω+b²) holds (Lean checks it with `field_simp; ring`).

## Verdicts

| Declaration | Verdict | Notes |
|---|---|---|
| `sum_Icc_even` | OK | The folding identity for even f is correct, and the evenness hypothesis is necessary and not vacuous. |
| `specOf_eq_maSpec` | OK | `hq : ∀ j, q < j → θ j = 0` is **genuinely needed**, not decorative. `maAutocov σ2 θ q h = σ² Σ_{j≤q} θ_j θ_{j+|h|}` reads θ beyond q. For example, with q = 0, θ₀ = θ₁ = 1 and θ_j = 0 otherwise, `maAutocov` at lag 1 is σ², so `specOf` = σ²(1+2cos ω)/2π while `maSpec` = σ²/2π. The hypothesis is also harmless: `maProc` uses only θ_j for j ≤ q, so any MA(q) can be normalised to satisfy it. It is not vacuous, since finitely supported θ satisfy it. |
| `hasSum_pow_sin` | OK | Σ aⁿ sin(nω) = a sin ω/(1−2a cos ω+a²) is correct (the imaginary part of 1/(1−ae^{iω})). The hypothesis \|a\|<1 is the right one. |
| `hasSum_pow_cos_succ` | OK | Σ aⁿ cos((n+1)ω) = (cos ω − a)/D is correct (the real part of e^{iω}/(1−ae^{iω})). |
| `arma11_specOf` | OK (NIT) | It matches Hamilton exactly with φ = a, θ = b. Hypotheses: \|a\|<1 (causality) only; σ2 and b are free, which is correct because the formula holds for non-invertible b and any real σ². **NIT:** the statement is about `linAutocov` of the closed-form weights `if j=0 then 1 else a^(j−1)(a+b)`, not of `psiW` or a process. The link to the ARMA recursion goes through `arma11_psiW_closed` and the witness. The docstring ("from the ARMA(1,1) autocovariances") is accurate about this. |
| `arma11_specOf_cancel` | OK (NIT) | The result σ²/(2π) is correct. **NIT:** the statement spells the weights as `a^(j−1) * (a + -a)`, which equals δ₀ by inspection. The theorem is therefore just "the white-noise spectrum is σ²/2π", reached through the general formula. The docstring's "AR and MA factors cancel" describes the proof route (D/D = 1), not anything visible in the statement. That is acceptable, but the cancellation is close to definitional and is not shown at the level of `psiW` or a process. |
| `arma11_spec_witness` | OK (NIT) | Not trivial: the first conjunct is the real `Autocov` fact for `linProc (psiW …)` driven by Rademacher noise on `coins ℤ`, taken from `arma11_causal_witness`. Since `Autocov` fixes E[x_t x_s] = γ(t−s) for all t and s, the spectrum is that of an actual stationary process. Also, 1 − 2(1/2)cos ω + 1/4 = 5/4 − cos ω, and σ² = 1 is correct for Rademacher noise. **NIT:** the statement does not restate the `IsARMA` recursion conjunct (that is in `arma11_causal_witness`). On its face, the theorem shows only that some linear process with weights `psiW` has this spectrum, so the label "causal ARMA(1,1)" depends on a cited lemma. Including the recursion conjunct (or the mean-zero conjunct) would make the witness self-contained. |

## Docstrings and blueprint
- The module docstring and blueprint claims are backed by the Lean statements. I found no overclaims.
- **NIT (blueprint):** `thm:arma11-spectrum` says only "the ARMA(1,1) autocovariances". It does not
  state the sign convention x_t = a x_{t−1} + ε_t + b ε_{t−1}. The convention is only implied by the
  cited `thm:arma11-autocov` and the result 1+2b cos ω. A reader using Box–Jenkins (−θ)
  conventions would get the wrong sign. Stating the model inline would remove the ambiguity.
- **NIT (blueprint):** `def:spec-of` (previous section) says "for an even γ with summable tail",
  but the Lean `specOf` has no such hypothesis: it is a `tsum`, which gives junk 0 if the series is
  not summable, and it reads only nonnegative lags. Every use in this file has summable or
  finitely supported γ, so nothing is affected. The blueprint wording should still say these are
  conditions for the definition to be meaningful, not hypotheses that Lean checks.
- The blueprint proof sketch for `thm:arma11-spectrum` (the identity
  (1+2ab+b²)D + 2(a+b)(1+ab)(cos ω−a) = (1−a²)(1+2b cos ω+b²)) is correct.

## Summary
- DEFECTS: none.
- NITs: (1) `arma11_specOf_cancel` is close to definitional (ψ = δ₀ is visible in the statement);
  (2) `arma11_spec_witness` omits the `IsARMA` recursion conjunct; (3) `arma11_specOf` is phrased
  on closed-form weights, not `psiW`; (4) the blueprint does not state the ARMA(1,1) sign
  convention inline; (5) the blueprint `def:spec-of` describes "even γ with summable tail" as if
  it were a hypothesis, but the Lean definition has none (tsum junk value).
