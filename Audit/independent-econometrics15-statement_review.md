# Independent statement review: `Econometrics/NormalLinearMoments.lean`

Reviewer: context-isolated adversarial statement reviewer (proofs not evaluated; machine-checked).
Scope: statements of every declaration in `EconLean/Econometrics/NormalLinearMoments.lean`, read against
Hayashi (2000) §1.3–1.4 and Greene ch. 4–5, using the definitions in `NormalLinear.lean`
(`stdG`, `yObs`, `olsCoef`, `ssr`, `tStatNL`, `fStatNL`, `studentT`, `fisherF`), `chiSq` in
`Asymptotics/ChiSquared.lean`, `rowMat` in `Asymptotics/OneSidedT.lean`, and Mathlib's `multivariateGaussian`.

**Bottom line: no defects.** Two minor concerns (a superfluous hypothesis and a docstring that
understates when another hypothesis holds); a few caveats and missing results are listed below.

---

## Per-declaration verdicts

### `map_olsCoef_sub` — OK
Statement: under `IsUnit (XᵀX).det`, the law of `ω ↦ β̂(yObs ω) − β` under `stdG n` equals
`(multivariateGaussian 0 (σ² • (XᵀX)⁻¹)).map ofLp`.

* Matches the textbook result (Hayashi §1.4; Greene §4.3/§5.2): `β̂ − β | X ∼ N(0, σ²(XᵀX)⁻¹)`. The covariance is
  correct (σ², not σ; `(XᵀX)⁻¹`, not `XᵀX`), and the mean is 0.
* Lean conventions: Mathlib's `multivariateGaussian μ S` silently becomes `dirac μ` when `S` is not
  PSD. Under `hX`, `(XᵀX)⁻¹` is the true inverse of a PD matrix and hence PD, and `σ²≥0`, so
  `σ²(XᵀX)⁻¹` is PSD; the fallback is never triggered. The singular-inverse-is-0 convention is
  excluded by `hX`.
* No condition on `σ`: correct. For `σ = 0` both sides are the point mass at 0 (the covariance is
  the zero matrix), and for `σ < 0` only `σ²` matters, as it should.
* The `.map ofLp` on the right correctly transports the `EuclideanSpace` law to `Fin k → ℝ`, the
  codomain of `olsCoef`. The statement is not vacuous: `stdG n` is a probability measure and the
  right-hand side is a genuine Gaussian.

### `integral_ssr_div` — OK (minor concern: superfluous hypothesis)
Statement: under `hX`, `σ ≠ 0` and `k < n`, `∫ SSR/(n−k) d(stdG n) = σ²`.

* Matches `E[s²] = σ²` with `s² = e'e/(n−K)` (Greene §4.3; Hayashi Prop. 1.2). The degrees of
  freedom `n − k` are right, and the `ℕ` subtraction is safe because `k < n`.
* `k < n` is necessary: at `n = k` the Lean `s²` is `SSR/0 = 0`, so the claim would be false for
  `σ ≠ 0`. That rules out a trivial truth through `x/0 = 0`.
* Bochner convention (a non-integrable function integrates to 0): the right-hand side `σ² > 0`
  forces a real integral, so the statement cannot hold by that convention.
* **Minor concern:** `hσ : σ ≠ 0` is superfluous. At `σ = 0`, `SSR(yObs) = 0` identically (because
  `y = Xβ` is fitted exactly under `hX`), so both sides are 0. Keeping it is harmless but makes the
  result slightly weaker than the textbook statement. The docstring states the hypothesis
  honestly.

### `fStatNL_rowMat_eq_sq` — OK (minor docstring concern)
Statement: for any `X` (no rank assumption), any `r`, `c`, `y`, if `0 ≤ rᵀ(XᵀX)⁻¹r` then
`fStatNL X (rowMat r) (fun _ => c) y = (tStatNL X r c y)²`.

* Textbook content: for `q = 1`, `R = rᵀ`, `F = (rᵀβ̂ − c)² / (s² rᵀ(XᵀX)⁻¹r) = t²` (Greene §5.3;
  Hayashi §1.4). `rowMat r` is the `1 × k` matrix whose single row is `r`, so `R = rᵀ` is
  encoded correctly, and `q = 1` makes the `/q` in `fStatNL` a no-op.
* The hypothesis is genuinely needed under Lean conventions. If `v := rᵀ(XᵀX)⁻¹r < 0`, `F` would
  be negative while `t = d/√(negative) = d/0 = 0`. Degenerate cases are consistent: with `v = 0`,
  `ssr = 0` or `n = k`, both sides are 0 (via `0⁻¹ = 0`, `x/0 = 0`, `√0 = 0`). The pointwise
  identity is therefore true in every case the hypothesis allows; it is not trivially true and it
  is not true for the wrong reason.
* **Minor concern (docstring):** the docstring says `v ≥ 0` "holds whenever `XᵀX` is positive
  definite". In fact it holds for every real `X`. `XᵀX` is always PSD, so Mathlib's `(XᵀX)⁻¹` is
  either a PD inverse or the zero matrix. Either way `v ≥ 0`, so the hypothesis is always
  dischargeable. This is not a defect (the statement is correct), but the docstring understates
  how general the result is, and the hypothesis could be removed with a lemma.
* Generality without `hX` is fine: this is an algebraic identity between two statistics, and the
  distributional content is elsewhere.

### `onesDesign` — OK
`onesDesign m` is the `(m+1) × 1` all-ones design (intercept only). Using `m + 1` rows by
construction guarantees `n − k = m` with no truncation (`Nat.add_sub_cancel`).

### `onesDesign_gram` — OK
`1ᵀ1 = m + 1` as a `1×1` matrix. Correct.

### `onesDesign_gramInv` — OK
`(1ᵀ1)⁻¹ = 1/(m+1)`. Correct, and non-degenerate because `m + 1 > 0` (the `0⁻¹ = 0` convention is
not involved).

### `onesDesign_isUnit` — OK
`det(1ᵀ1) = m + 1 ≠ 0`. Correct; this discharges `hX` for every `m`, including `m = 0`.

### `onesDesign_v` — OK
`rᵀ(XᵀX)⁻¹r = 1/(m+1)` for `r = (1)`. Correct; it is the variance factor of the sample mean.

### `studentT_sq` — OK
Statement: `(studentT m).map (·²) = fisherF 1 m` for every `m : ℕ`.

* Canonical fact: if `T ∼ t(m)` then `T² ∼ F(1, m)`. `studentT m` is the law of `Z/√(C/m)` and
  `fisherF 1 m` the law of `(C₁/1)/(C₂/m)`, with `Z ∼ N(0,1)` and `C, C₁, C₂` chi-squared,
  independent (product measures). `chiSq r` is the law of a sum of `r` squared iid `N(0,1)`
  variables, which is standard.
* **Genuine instantiation check.** The proof realises both laws in the model `X = onesDesign m`
  (`n = m+1`, `k = 1`), `β = 0`, `σ = 1`, `r = (1)`, `R = rowMat r`, `c = 0`. Every hypothesis of
  `map_tStatNL` and `map_fStatNL` holds non-vacuously:
  * `hX`: `det = m+1 ≠ 0`;
  * `hσ`: `σ = 1`;
  * `hv`: `v = 1/(m+1) > 0`;
  * `hR`: `det(R(XᵀX)⁻¹Rᵀ) = 1/(m+1) ≠ 0`;
  * null hypotheses `rᵀ0 = 0` and `R0 = 0`.
  
  The degrees of freedom `(m+1) − 1` simplify to exactly `m`. The pointwise bridge
  `fStatNL_rowMat_eq_sq` is applied with `hv.le`, which is legitimately true. So the identity is
  derived from two independently proved exact-distribution theorems plus an algebraic identity,
  with no vacuous step.
* Edge case `m = 0`: both sides degenerate to `dirac 0` through `x/0 = 0` (`t(0)` is `Z/√(C/0) = 0`
  and `F(1,0)` is `C₁/(C₂/0) = 0`). The statement is still true, consistent with the
  degenerate-df caveat already documented in `NormalLinear.lean`. It is substantive for `m ≥ 1`.
  The docstring does not repeat this caveat; that is acceptable, since the convention is
  documented at the definitions.
* The statement is a pure fact about distributions and does not depend on the regression model.
  This is correct and is the cleanest possible form.

### `one_sample_moments_witness` — OK
Setting: `n = 3`, intercept only, `β = 0`, `σ = 1`.

* Part 1: `ȳ − 0 ∼ N(0, 1²·(1/3))`, the correct `Var(ȳ) = σ²/n = 1/3`. The covariance is PSD, so
  Mathlib's dirac fallback is not triggered.
* Part 2: `E[SSR/(3−1)] = 1 = σ²`. The df is `3 − 1 = 2` with no truncation, and the non-zero
  value shows that the integral is not 0 by the Bochner convention for non-integrable
  functions.
* Part 3: `F = t²` for `H₀: β = 0`, for every `y ∈ ℝ³`, with `v = 1/3 ≥ 0`.
* It genuinely instantiates `map_olsCoef_sub` and `integral_ssr_div` with all hypotheses satisfied
  (`hX`, `σ ≠ 0`, `1 < 3`), so those hypothesis sets are jointly satisfiable. The docstring
  matches the statement.
* Caveat (not a defect): with `β = 0` and `σ = 1`, the witness does not exercise the `σ²` scaling or
  a non-zero `β`. Since the general theorems are proved for arbitrary `β` and `σ`, this matters
  only for illustration.

### Module docstring — OK
It accurately summarises the four results and the witness. It describes the F = t² hypothesis as
"whenever `rᵀ(XᵀX)⁻¹r ≥ 0`", which is accurate (see the docstring concern above about it always
holding).

---

## Defects

None.

## Minor concerns (non-blocking)

1. `integral_ssr_div`: `hσ : σ ≠ 0` is superfluous; the identity also holds at `σ = 0` (0 = 0).
2. `fStatNL_rowMat_eq_sq`: the docstring says `rᵀ(XᵀX)⁻¹r ≥ 0` holds "whenever `XᵀX` is positive
   definite". Under Mathlib's `Matrix.inv` (0 for singular matrices) it holds for every real `X`,
   so the hypothesis is always dischargeable and could be removed.

## Caveats

* `studentT_sq` at `m = 0`, and `t(0)` and `F(·,0)` in general, are degenerate point masses at 0
  because `x/0 = 0`. This is true but not meaningful; it is documented in `NormalLinear.lean`.
* `map_olsCoef_sub` is conditional on `X` (fixed design), as in Hayashi §1.3–1.4. Unconditional
  statements with stochastic `X` are out of scope.
* `E[s²] = σ²` is stated via the Bochner integral. Integrability of `s²` is implied by the
  non-zero value, but no separate `Integrable` lemma is exported.

## Missing results (natural next steps, not required for correctness)

* `E[β̂] = β` and `Var(β̂) = σ²(XᵀX)⁻¹` as integral or covariance statements. Both follow from
  `map_olsCoef_sub` but are not stated.
* The law of β̂ itself, `β̂ ∼ N(β, σ²(XᵀX)⁻¹)`, without subtracting β.
* `Var(s²) = 2σ⁴/(n−k)` and `(n−k)s²/σ² ∼ χ²(n−k)` stated in terms of `s²`. The latter exists
  only as `SSR/σ²` (`map_ssr_div`).
* Gauss–Markov (BLUE) and the exact confidence interval `β̂ⱼ ± t_{α/2}(n−k)·SE`.
* Removing the always-true `hv` from `fStatNL_rowMat_eq_sq`, via a lemma `0 ≤ rᵀ(XᵀX)⁻¹r` for
  all real `X`.
