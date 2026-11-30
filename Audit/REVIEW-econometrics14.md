# Audit: econometrics batch 14 (normal linear model: exact χ², t and F)

Files: EconLean/Econometrics/NormalLinear.lean (new). Blueprint: chapters/econometrics11.tex (new),
`\input` after econometrics10 in content.tex.

## Machine checks (Lean 4.36.0)
- `lake build EconLean`: success, no warnings (autoImplicit=false).
- `#print axioms`: 36/36 declarations use only [propext, Classical.choice, Quot.sound].
- leanchecker on NormalLinear: exit 0.
- nanoda (57,315 declarations incl. dependencies): no typechecker errors.
- `leanblueprint pdf`: success, no undefined or duplicate references.

## Adversarial statement review (context-isolated agent)
Full text: independent-econometrics14-statement_review.md. No mathematical defects. SSR/σ² ∼ χ²(n−k),
β̂ ⫫ SSR, exact t(n−k) and F(q, n−k) match Hayashi §1.4 / Greene ch. 5; full rank implies k ≤ n (proved), so
`n - k` never truncates; the one-sample witness (n = 3, intercept only) has positive degrees of freedom.

Responses:
- D1 (docs): module header named nonexistent lemmas (`ols_sub_eq`, `resid_eq`, `map_tStat_eq_studentT`); fixed to
  `olsCoef_yObs`, `resid_yObs`, `map_tStatNL`.
- Degenerate n = k / q = 0 cases (point masses at 0) now documented in the header.
- Kept as caveats: fixed design (Hayashi conditions on X); σ > 0 for t vs σ ≠ 0 elsewhere; t and F not yet linked
  to densities/CDFs.
- Missing results logged: β̂ ∼ N(β, σ²(XᵀX)⁻¹), E[s²] = σ², F = t² for q = 1, restricted-vs-unrestricted SSR form
  of F, noncentral t/F, confidence intervals.
