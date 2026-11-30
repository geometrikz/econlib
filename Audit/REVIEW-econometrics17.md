# Audit: econometrics batch 17 (exact t intervals, noncentral χ² mean)

Files: EconLean/Econometrics/NormalLinearCI.lean (new). Blueprint: new section appended to chapters/econometrics11.tex.

## Machine checks (Lean 4.36.0)
- `lake build EconLean`: success, no warnings (autoImplicit=false).
- `#print axioms`: 6/6 declarations use only [propext, Classical.choice, Quot.sound].
- leanchecker on NormalLinearCI: exit 0.
- nanoda (59,319 declarations incl. dependencies): no typechecker errors.
- `leanblueprint pdf`: success, no undefined or duplicate references.

## Adversarial statement review (context-isolated agent)
Full text: independent-econometrics17-statement_review.md. No defects. Coverage
P(rᵀβ ∈ [rᵀβ̂ ± a·se]) = P(|t(n−k)| ≤ a) for every a (stronger than the textbook), SSR > 0 a.s., and
E[χ²(μ)] = df + ‖μ‖² match Hayashi §1.4 / Greene §5.2 / JKB ch. 29; witness genuine.

Responses:
- Docstring no longer claims the 1 − α quantile step (quantiles of t are not constructed); noncentrality convention
  λ = ‖μ‖² stated explicitly.
- Missing results logged: exact 1 − α via quantiles (needs continuity/symmetry of t), one-sided intervals, χ²
  interval for σ², F confidence ellipsoid, test–interval duality, noncentral χ² variance 2(df + 2λ).
