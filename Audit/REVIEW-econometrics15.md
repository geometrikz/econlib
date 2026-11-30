# Audit: econometrics batch 15 (normal linear model: β̂ law, E[s²], F = t², t² ~ F(1,m))

Files: EconLean/Econometrics/NormalLinearMoments.lean (new). Blueprint: new section appended to
chapters/econometrics11.tex (no content.tex change).

## Machine checks (Lean 4.36.0)
- `lake build EconLean`: success, no warnings (autoImplicit=false).
- `#print axioms`: 10/10 declarations use only [propext, Classical.choice, Quot.sound].
- leanchecker on NormalLinearMoments: exit 0.
- nanoda (59,401 declarations incl. dependencies): no typechecker errors.
- `leanblueprint pdf`: success, no undefined or duplicate references.

## Adversarial statement review (context-isolated agent)
Full text: independent-econometrics15-statement_review.md. No defects. β̂ − β ~ N(0, σ²(XᵀX)⁻¹), E[s²] = σ²
(k < n needed), F = t², and t(m)² ~ F(1,m) (derived from the exact t and F theorems in a genuine intercept-only
model with m + 1 rows) match the canon; the witness is genuine.

Responses:
- Docstring of `fStatNL_rowMat_eq_sq` corrected (rᵀ(XᵀX)⁻¹r ≥ 0 also holds trivially when XᵀX is singular).
- Kept: `σ ≠ 0` in `integral_ssr_div` is superfluous but harmless.
- Missing results logged: E[β̂] = β and Var(β̂) as integrals, β̂ ~ N(β, ·) without centring, Var(s²) = 2σ⁴/(n−k),
  exact t confidence intervals.
