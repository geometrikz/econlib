# Independent statement review: `Econometrics/NormalLinearCI.lean`

Reviewer: context-isolated adversarial statement reviewer. Scope: theorem statements only (proofs are machine-checked).
Definitions checked: `yObs`, `olsCoef`, `resid`, `ssr`, `tStatNL`, `studentT`, `stdG` (NormalLinear.lean), `onesDesign` (+ `onesDesign_v`, `onesDesign_isUnit`) (NormalLinearMoments.lean), `ncChiSq`, `noncentrality_eq` (Asymptotics/LocalPower.lean), `chiSq` (Asymptotics/ChiSquared.lean).

References: Hayashi (2000) §1.4; Greene §5.2; Johnson–Kotz–Balakrishnan vol. 2 ch. 29.

## Definitions recap (as used)

- `stdG n` = standard Gaussian on `EuclideanSpace ℝ (Fin n)`; `yObs X β σ ω = Xβ + σ·ω`, so `y ~ N(Xβ, σ²I)`: the classical normal linear model with true `β`, `σ`.
- `olsCoef X y = (XᵀX)⁻¹Xᵀy`, `ssr = eᵀe` with `e = y − Xβ̂`.
- `studentT m` = law of `Z / √(C/m)`, `Z ~ N(0,1)` independent of `C ~ χ²(m)` (product measure). Standard.
- `ncChiSq μ` = law of `Σ_i (Z_i + μ_i)²`, `Z` iid `N(0,1)`: noncentral χ² with `|ι|` d.f. and noncentrality `λ = ‖μ‖²` (JKB convention, λ = Σμ_i², not the λ/2 Poisson-mixture convention).

## Per-declaration verdicts

### `ssr_ne_zero_ae` — OK
`IsUnit det(XᵀX)`, `σ ≠ 0`, `k < n` ⟹ `SSR ≠ 0` a.s. under `stdG n`. Correct: `SSR/σ² ~ χ²(n−k)` with `n−k ≥ 1`, which has no atom at 0. `k < n` makes `n − k` (ℕ subtraction) non-truncated and positive; the hypothesis is necessary (for `n = k`, SSR ≡ 0). `σ ≠ 0` (rather than `σ > 0`) is the right, weaker condition. Hypotheses jointly satisfiable (witnessed below). Docstring omits mention of the full-rank hypothesis but the statement carries it; harmless.

### `t_interval_coverage` — OK
Statement: for full-rank `X`, `σ > 0`, `k < n`, any `r` with `rᵀ(XᵀX)⁻¹r > 0`, and **every** real `a`,
`P(rᵀβ ∈ [rᵀβ̂ − a·se, rᵀβ̂ + a·se]) = P_{t(n−k)}(|T| ≤ a)`, with `se = √(SSR/(n−k) · rᵀ(XᵀX)⁻¹r)`.

- Formula: `s² = SSR/(n−k)`, `se = √(s² rᵀ(XᵀX)⁻¹r)` matches Hayashi §1.4 / Greene §5.2 exactly. The cast `((n − k : ℕ) : ℝ)` is safe because `k < n`.
- `Real.sqrt` convention: the radicand is `SSR/(n−k) · v` with `SSR ≥ 0`, `v > 0`, so it is ≥ 0 everywhere and > 0 a.s.; the √-of-negative = 0 convention cannot bite. On the null set `SSR = 0`, se = 0 and the interval degenerates — measure-zero, irrelevant to an equality of measures.
- `hv` is not vacuous and not superfluous: given `hX`, `hv ⇔ r ≠ 0` ((XᵀX)⁻¹ is PD). Stating it as `hv` is slightly stronger-looking than the textbook `r ≠ 0` but equivalent under `hX`. For `k = 0`, `hv` is `0 < 0`, so the theorem is vacuous there — correct, there is no coefficient.
- Quantifier over `a`: universal, which is stronger than the textbook "for the quantile". Edge cases are consistent rather than trivial: `a < 0` ⟹ interval empty a.s. and `P(|T| ≤ a) = 0`; `a = 0` ⟹ point interval, probability 0, and `P(T = 0) = 0`. So no convention makes the equality vacuous.
- Coverage is evaluated at the **true** `β` that generates the data (`yObs X β σ`), and `σ` is unknown to the interval (se uses `s²`, not `σ²`) — this is the genuine exact-t CI, not the known-σ z interval.
- Both sides are `ℝ≥0∞`-valued measures of sets; the LHS set is a genuine event (measurability is not a hypothesis that could fail silently, since a measure of a non-measurable set would still be an outer measure; the proof establishes equality regardless).

### `integral_add_sq_gaussian` — OK
`E[(Z + a)²] = 1 + a²`, `Z ~ N(0,1)`. Correct. Bochner-integral 0-default cannot make it trivial: RHS ≥ 1 > 0.

### `integral_ncChiSq` — OK
`∫ x d(ncChiSq μ) = |ι| + μ·μ`, i.e. E = d.f. + λ (JKB 29). Correct for λ = ‖μ‖² convention (which is the convention of `ncChiSq`'s definition). Integrability-default check: whenever `ι` is nonempty the RHS is > 0, so the equation forces a genuine (integrable) mean; when `ι` is empty `ncChiSq μ = δ₀` and both sides are 0 — consistent. Not trivially true.

### `integral_ncChiSq_whitened` — OK
For `M` PD, `E[ncChiSq(M^{-1/2}h)] = q + hᵀM⁻¹h`. Correct (`noncentrality_eq`). `PosDef` ensures `CFC.sqrt M` is invertible so the singular-inverse-is-0 convention does not apply; `M⁻¹` on the RHS is also a true inverse. Name/docstring ("local Wald limit") match LocalPower's use of `ncChiSq((CFC.sqrt M)⁻¹ *ᵥ h)`.

### `ci_witness` — OK (genuine instantiation)
- First conjunct is literally `t_interval_coverage` at `n = 3`, `k = 1`, `X = onesDesign 2` (3×1 column of ones), `β = 0`, `σ = 1`, `r = ![1]`; `((3 − 1 : ℕ) : ℝ)` and `studentT 2` are the general statement's `n − k` at these values. All hypotheses are discharged with real content: `onesDesign_isUnit 2` (det = 3), `one_pos`, `1 < 3`, and `hv` via `onesDesign_v` (= 1/3 > 0). This shows the hypothesis set of `t_interval_coverage` (and hence `ssr_ne_zero_ae`) is satisfiable — non-vacuity established. `a` remains universally quantified, so it is not a cherry-picked degenerate `a`.
- Second conjunct: `μ = (1, 0)`, `E = 2 + 1 = 3`. Correct.
- Docstring values (`rᵀ(XᵀX)⁻¹r = 1/3`, `t(2)`) are correct.
- Minor: the witness does not evaluate `studentT 2 {|x| ≤ a}` numerically (e.g. for `a = 4.303`, ≈ 0.95), so it exhibits satisfiability, not a numeric coverage level. That is all a non-vacuity witness needs.

## Defects

None.

## Concerns / caveats

1. **Module docstring over-states slightly**: it says "choosing `a` as the `1 − α/2` quantile of `t(n − k)` gives coverage `1 − α`". No quantile is defined and no theorem states coverage `= 1 − α`. The step is immediate *given* continuity and symmetry of `studentT` (P(|T| ≤ a) = 2F(a) − 1), but neither the existence of the quantile, continuity (no atoms), nor symmetry of `studentT` is proved in this file. Recommend rewording to "(so, with `a` the `1 − α/2` quantile, coverage is `1 − α`; not formalized here)" or adding the lemma.
2. `hv : 0 < rᵀ(XᵀX)⁻¹r` instead of `r ≠ 0`: equivalent under `hX`, fine, but a corollary with `r ≠ 0` would read closer to the textbook.
3. Noncentrality convention: `λ = ‖μ‖²` (JKB/Hayashi). Readers using the `λ/2` (Poisson-mixture parameter) convention would see `E = df + 2·(λ/2)`; the docstring is explicit enough.

## Missing results (natural follow-ups, not defects)

- Coverage `= 1 − α` with an explicit t-quantile; symmetry and atomlessness of `studentT`.
- One-sided t intervals; the exact χ² confidence interval for `σ²` (`[SSR/χ²_{1−α/2}, SSR/χ²_{α/2}]`); the joint F confidence ellipsoid for `Rβ`; test–CI duality (CI = set of `c` not rejected by the t test).
- Variance of the noncentral χ²: `2(df + 2λ)`.
- Measurability of the CI event stated as a standalone lemma (useful downstream).
