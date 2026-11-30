# Independent statement review: `Econometrics/RestrictedLS.lean`

Reviewer: context-isolated adversarial statement reviewer (proofs not evaluated; they are machine-checked).
References: Hayashi (2000) §1.4; Greene, *Econometric Analysis*, ch. 5 (§5.3–5.4); Amemiya (1985) §1.4.
Upstream definitions checked in `NormalLinear.lean`: `olsCoef = (XᵀX)⁻¹Xᵀy`, `resid = y − Xβ̂`, `ssr = eᵀe`,
`yObs = Xβ + σ·ω`, `fStatNL = ((Rβ̂−c)ᵀK⁻¹(Rβ̂−c)/q) / (SSR/(n−k))`, `fisherF q m = law of (C₁/q)/(C₂/m)`,
`map_fStatNL` (exact F(q, n−k) law under H₀, hypotheses hX, σ ≠ 0, hK, Rβ = c).

## Per-declaration verdicts

| Declaration | Verdict | Reasoning |
|---|---|---|
| `sse` | OK | `(y − Xb)ᵀ(y − Xb)`, the textbook objective. `sse X y (olsCoef X y) = ssr X y` definitionally, consistent with upstream. |
| `restrictedCoef` | OK | Exactly `β̂ − (XᵀX)⁻¹Rᵀ[R(XᵀX)⁻¹Rᵀ]⁻¹(Rβ̂ − c)` (Greene ch. 5; Amemiya §1.4; Hayashi §1.4). Sign and order of factors correct. Without hX or hK the Lean `⁻¹ = 0` convention makes it degenerate (e.g. β̃ = β̂), but every theorem that interprets it assumes the needed invertibility. |
| `dot_mulVec_symm` | OK | `uᵀSv = vᵀSu` for symmetric S; correct hypothesis `Sᵀ = S`. Helper. |
| `mulVec_dot_eq` | OK | `(Au)ᵀv = uᵀ(Aᵀv)`; unconditional identity. Helper. |
| `normal_equations` | OK | `Xᵀ(y − Xβ̂) = 0` under `XᵀX` invertible; correct and correctly hypothesised (false without hX in general, since then β̂ = 0). |
| `mulVec_restrictedCoef` | OK | `Rβ̃ = c` under hK only. Is hK alone enough? Yes: the identity `R(XᵀX)⁻¹RᵀK⁻¹ = I` needs only K invertible. If `XᵀX` is singular then `(XᵀX)⁻¹ = 0`, K = 0, and hK forces q = 0, where the claim is trivially true (Fin 0). No misleading content. |
| `sse_eq_ssr_add` | OK | Pythagoras `‖y−Xb‖² = SSR + (b−β̂)ᵀXᵀX(b−β̂)` for all b, under hX. Standard (Greene ch. 5). Quantifier (∀ b) correct. |
| `gram_quad_nonneg` | OK | `dᵀXᵀXd ≥ 0`, unconditional and true. |
| `restricted_gap` | OK | `XᵀX(β̃ − β̂) = −RᵀK⁻¹(Rβ̂ − c)` under hX; correct (does not even need hK, since K⁻¹ appears literally on both sides). |
| `sse_restrictedCoef_le` | OK (minor concern) | `∀ b, Rb = c → sse(β̃) ≤ sse(b)`, with hX, hK. This is exactly "β̃ minimises SSR over {b : Rb = c}"; combined with `mulVec_restrictedCoef` (β̃ is feasible) it characterises SSR_R = min over the restriction set. Hypotheses are the textbook ones (X full column rank, R full row rank ⇔ K invertible given hX). Minor: uniqueness of the minimiser (strict inequality for b ≠ β̃) is not stated; not a defect. |
| `sse_restrictedCoef_sub` | OK | `SSR_R − SSR_U = (Rβ̂−c)ᵀ[R(XᵀX)⁻¹Rᵀ]⁻¹(Rβ̂−c)`, matching Greene ch. 5 / Amemiya §1.4. SSR_R is `sse` at β̃, which the previous two theorems certify as the constrained minimum, so this is the genuine restricted SSR, not a definitional stand-in. |
| `fStatNL_eq_ssr` | OK | `F = ((SSR_R − SSR_U)/q)/(SSR_U/(n−k))` with the same `((n − k : ℕ) : ℝ)` cast as `fStatNL`, so the two sides use identical conventions (truncated n−k, x/0 = 0); the identity holds for every y, including degenerate ones (SSR = 0 or n ≤ k), and is not made trivial by those conventions — it is the substantive quadratic-form identity applied inside the same expression. |
| `map_fStat_ssr` | OK | Law of the SSR-form F under H₀ is `fisherF q (n − k)`; hypotheses identical to upstream `map_fStatNL` (hX, σ ≠ 0, hK, Rβ = c). `σ ≠ 0` (rather than σ > 0) is fine because the Gaussian is symmetric. Natural subtraction: if n ≤ k then n − k = 0, SSR ≡ 0 and the statistic is identically 0, and `fisherF q 0` is the law of `(C₁/q)/(C₂/0) = 0`; the statement remains true but carries no content in that case. This edge behaviour is inherited from `map_fStatNL`, not introduced here; with hX one has n ≥ k, so only n = k is degenerate. Likewise q = 0 is degenerate (statistic 0/0 = 0, `fisherF 0 m` is a point mass at 0). |
| `restricted_witness` | concern (not a defect) | Hypotheses are genuinely satisfiable: n = 3, k = 1, X = column of ones, XᵀX = 3, R = 1, c = 0, K = 1/3; both `IsUnit` conjuncts are proved, β̃ = 0 is correct, and the F conjunct is a genuine instance of `map_fStat_ssr` (β = 0 satisfies H₀, σ = 1, F(1, 2) with non-degenerate df 2 = 3 − 1). Docstring claims (XᵀX = 3, K = 1/3, β̃ = 0, F(1,2)) are all accurate. Concern: because q = k = 1 and R = I, the restriction set {b : Rb = 0} is the single point {0}, so the minimisation conjunct is trivially true for any feasible point and the restricted-estimator formula is not exercised beyond "β̃ = c". It shows hypotheses are consistent but does not witness a nontrivial constrained minimisation (q < k). A k = 2, q = 1 example (e.g. intercept + slope, test slope = 0) would be a stronger witness. |

## Defects

None found. No vacuous or contradictory hypotheses, no wrong quantifiers, all formulas match Hayashi §1.4 / Greene ch. 5 / Amemiya §1.4, and Lean conventions (x/0 = 0, singular inverse = 0, truncated ℕ subtraction) do not make any statement mean something other than claimed under its hypotheses.

## Caveats

1. Degenerate edge cases (inherited from `NormalLinear`): n = k makes SSR ≡ 0 and F ≡ 0 with `fisherF q 0` a point mass; q = 0 makes F ≡ 0. The statements are true but contentless there. Not stated as excluded (e.g. `k < n`, `0 < q`), which matches the upstream `map_fStatNL`.
2. `restricted_witness` uses q = k (restriction set is a point); see concern above.
3. SSR_R is represented as `sse` at the closed-form β̃, not as an `sInf`/`IsMinOn` over the affine set; the pair `mulVec_restrictedCoef` + `sse_restrictedCoef_le` delivers the same content.
4. The generic helper name `normal_equations` lives in `Econ.NormalLinear`; harmless but could collide with similarly named lemmas elsewhere.

## Missing results (not required, but natural)

- Uniqueness of the restricted minimiser (strict inequality for b ≠ β̃ under hX).
- Explicit `SSR_U ≤ SSR_R` (follows from `sse_restrictedCoef_le`/`sse_eq_ssr_add`, or from K⁻¹ positive definite).
- Lagrange-multiplier form λ = K⁻¹(Rβ̂ − c) and the restricted first-order conditions.
- Restricted residuals form `e* = e − X(β̃ − β̂)` and `e*ᵀe* = eᵀe + (β̃−β̂)ᵀXᵀX(β̃−β̂)` stated for β̃ directly.
- R² form of F (for the all-slopes-zero test with an intercept) (Greene ch. 5).
- Sampling properties of β̃ (unbiased under H₀, Var(β̃) ≤ Var(β̂)).
