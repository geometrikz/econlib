# Batch 28 review: positive-definite heteroskedastic HC0 witness (HC0HeteroPD.lean)

- Build: `lake build EconLean` warning-free, no `sorry`.
- `#print axioms`: 4/4 declarations use only [propext, Classical.choice, Quot.sound].
- leanchecker EconLean.Econometrics.Asymptotics.HC0HeteroPD: exit 0.
- nanoda: 39596 declarations, no typechecker errors (only the usual "Unable to print axioms").
- Blueprint PDF builds, 0 undefined references; new section sec:hc0-hetero-pd in econometrics2.tex.
- Adversarial statement review (independent-econometrics28-statement_review.md): no defects; all numbers recomputed by hand.
  Nits fixed in docstring/blueprint: variances vs standard errors, slope variance coincides (balanced z), PosDef and classical limit marked informal.
