# Independent statement review: `Econometrics/Asymptotics/RobustTTest.lean`

Reviewer scope: theorem statements and definitions only. Proofs are machine-checked and were not reviewed. Context read: `olsScalar` and `ols_scalar_asymptotic_normal` (OLSAsymptoticNormal.lean), and `cell`, `cellSeq`, `xCell`, `ηOf` (HC0Heteroskedastic.lean, OLSAsymptoticNormal.lean). References: White (1980); Hayashi (2000), Prop. 2.3/2.4 and §2.4; Wooldridge (2010), §4.2.3.

## Verdict

**No defects found.** The HC0 formula, the probability limit `V = E[x²ε²]/q²`, the robust t statistic, how the null is encoded, and the asymptotic-size conclusion all match the textbook results. The hypotheses are satisfiable and the witness is non-degenerate and really heteroskedastic. There are a few NITs: two hypotheses are redundant, and one docstring claims more than its statement shows. A Lean division-by-zero convention gives `t = 0` in degenerate finite samples, but this has no effect on any asymptotic claim.

## Findings

1. **OK: HC0 formula (`hc0Scalar`).** `V̂ₙ = (n⁻¹Σxᵢ²)⁻² · n⁻¹Σeᵢ²xᵢ²` with `eᵢ = yᵢ − xᵢβ̂ₙ`. In the scalar case this is exactly Hayashi's `S_xx⁻¹ Ŝ S_xx⁻¹` (eq. 2.3.4/2.5.x) and White's HC0 without a degrees-of-freedom correction. It is the estimator of `Avar(√n(β̂−β))`, not of `Var(β̂)`, so the t statistic must use `√n`, and it does (see 2). Residuals use OLS `β̂ₙ`, not the true β, so this is the feasible estimator. The definition is generic in `y`, so it does not silently use the true errors.

2. **OK: t statistic (`tRobust`).** `√n(β̂ₙ − β₀)/√V̂ₙ = (β̂ₙ − β₀)/√(V̂ₙ/n)`, which is the robust t ratio with robust standard error `√(V̂ₙ/n)` (Wooldridge 4.2.3, Hayashi 2.4). `V̂ₙ ≥ 0` always, because it is a square times a sum of squares times `n⁻¹ ≥ 0`. So `√` of a negative number never occurs.

3. **OK: null hypothesis encoding.** Every theorem generates `y = xβ + ε` and evaluates `tRobust … β`. So `β₀` is the true coefficient, the null is true, and `β` is universally quantified. This is the right way to state a size result. Behaviour under alternatives (consistency of the test, or power) is out of scope and is not claimed.

4. **OK: `hc0Scalar_consistent`.** The conclusion is `V̂ₙ → q⁻²·E[(xε)²]` a.s. This is the correct limit `V = E[x²ε²]/q²`, and a.s. convergence is stronger than the in-probability consistency in Hayashi Prop. 2.4. The hypotheses are i.i.d. pairs `(xᵢ, εᵢ)`, `E[x²] > 0`, `E[(xε)²] < ∞`, orthogonality `E[xε] = 0` (Wooldridge OLS.1, weaker than `E[ε|x]=0`), `E|εx³| < ∞` and `E[x⁴] < ∞`. The `E[x⁴] < ∞` condition is Hayashi's extra moment assumption for Prop. 2.4 (finite `E[(x_ik x_ij)²]`). The i.i.d. assumption is stronger than Hayashi's ergodic-stationary MDS setting. It matches White (1980) and Wooldridge, so it is a defensible scope choice and is documented in the header.

5. **NIT: redundant hypothesis `hx3`.** By Cauchy–Schwarz, `E|εx³| = E|(xε)·x²| ≤ (E[(xε)²]·E[x⁴])^{1/2}`. So `hx3` follows from `hL2` and `hx4`. The header says the result "needs `E|εx³|` … finite" as if this were an extra condition. It is harmless and makes the statement weaker, not wrong. The same applies to `tRobust_tendsto` and `tRobust_normal`.

6. **NIT: redundant hypothesis `hxx`.** In Lean, `∫` of a non-integrable function is `0`, so `hq : 0 < ∫ x₀²` already implies `Integrable x₀²`. On a probability space it also follows from `hx4`. This is inherited from `ols_scalar_asymptotic_normal` and is harmless.

7. **OK: `hpos : 0 < E[(xε)²]`.** This is the scalar version of "S nonsingular" (Hayashi Assumption 2.5). It is needed so that `V > 0` and the studentization is well defined. It is not stronger than the textbook assumption. It is not vacuous, because the witness meets it.

8. **OK: `tRobust_tendsto`.** The conclusion is `tₙ →d q⁻¹·Y·(√(q⁻²E[(xε)²]))⁻¹` with `Y ∼ N(0, Var(xε))`. The `Var(...).toNNReal` truncation does nothing, because variance is nonnegative. Under `hexo`, `Var(xε) = E[(xε)²]`, and `tRobust_normal` proves this. The `HasLaw Y …` hypothesis on an arbitrary `P'` can always be met, for example by `Y = id` under the Gaussian itself, as the witness does. So it does not make the statement vacuous.

9. **OK: `tRobust_normal`, standard normal limit.** The first conjunct shows the limit law is exactly `gaussianReal 0 1`. Check: `c = q⁻¹/√(q⁻²E) = 1/√E` (q > 0), so `c²·Var = E/E = 1`. Correct.

10. **OK, with a NIT on phrasing: asymptotic size.** The second conjunct is `∀ a, P(|tₙ| > a) → N(0,1){|t| > a}`, which is pointwise in the data-generating process. With `a = z_{1−α/2}` this is asymptotic size α. That is the textbook (Hayashi 2.4, Wooldridge 4.2.3) notion. It is not uniform size over the composite null, and the docstring does not claim uniform size. The theorem never names α or the critical value explicitly, which is a cosmetic point. Negative `a` gives the trivial limit 1, which is consistent.

11. **OK: Lean edge cases do not trivialise anything.** At `n = 0`, or whenever `Σxᵢ² = 0`, `n⁻¹ = 0` and `0⁻¹ = 0` give `β̂ = 0` and `V̂ = 0`. Whenever `V̂ₙ = 0`, `(√0)⁻¹ = 0` gives `tₙ = 0`, which "never rejects" where a real implementation would return ±∞ or NaN. This can happen in a finite sample even when `β̂ ≠ β`. In the witness, if all `ηᵢ` are equal, every residual is 0, which has probability `2^{1−n}`. These events have probability tending to 0, because `V̂ₙ → V > 0` a.s., so they do not affect any limit statement. They do mean that `tRobust` is not a faithful finite-sample object. Nothing in the file claims finite-sample properties.

12. **OK: the witness exercises genuine heteroskedasticity.** Cells are uniform on Fin 4, with `x ∈ {1,1,2,2}`, `η ∈ {1,−1,1,−1}` (Rademacher, independent of x) and `ε = xη`. So `E[ε|x] = 0` and `Var(ε|x) = x² ∈ {1, 4}`, which is non-constant. The witness values check out by hand: `q = 5/2`, `E[x²ε²] = E[x⁴] = (1+1+16+16)/4 = 17/2`, and `E[εx³] = E[x⁴η] = 0`. The robust variance is `V = (17/2)/(25/4) = 34/25`, while the classical `σ²/q = 1`. So the example separates robust inference from classical inference. `x` is bounded away from 0, so `Σxᵢ² > 0` for every `n ≥ 1`. All hypotheses of `tRobust_normal` are non-degenerate here, including `hpos`. `β` is universal.

13. **NIT: the witness docstring claims more than the statement shows.** The docstring cites `E[εx³] = 0` and `E[x⁴] = 17/2`, but the statement only exposes `E[(xε)²] = 17/2` and the size limit. The proof only needs integrability of these moments, not their values. It also does not re-export the first conjunct (limit law = N(0,1)). This is not misleading about the main claim. It is a docstring/statement mismatch.

14. **OK: the header claim "no limit theorem is assumed."** All theorem hypotheses are distributional and moment conditions on the data. The SLLN and CLT come in through Mathlib, `strong_law_ae`, and the proved `ols_scalar_asymptotic_normal`, not as hypotheses.

## Summary

- DEFECT: none.
- NIT 5: `hx3` (`E|εx³| < ∞`) is implied by `hL2` and `hx4` through Cauchy–Schwarz, and the header presents it as an extra requirement.
- NIT 6: `hxx` is redundant given `hq`, because of Lean's `∫` = 0 convention, and also given `hx4`.
- NIT 10: size is stated as a rejection-probability limit for every `a`, not with an explicit α / `z_{1−α/2}`. It is pointwise, not uniform, size, which is the textbook notion.
- NIT 11: when `V̂ₙ = 0`, Lean gives `tₙ = 0`, so the test silently does not reject in degenerate finite samples. This is asymptotically negligible.
- NIT 13: the witness docstring cites `E[εx³] = 0` and `E[x⁴] = 17/2`, which the statement does not show.
