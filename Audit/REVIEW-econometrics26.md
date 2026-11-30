# Batch 26 review: Cramér–Rao for the Gaussian variance with known mean (CramerRaoVariance.lean)

- Build: `lake build EconLean` warning-free, no `sorry`.
- `#print axioms`: 14/14 declarations use only [propext, Classical.choice, Quot.sound].
- leanchecker EconLean.Econometrics.CramerRaoVariance: exit 0.
- nanoda: 52483 declarations, no typechecker errors (only the usual "Unable to print axioms").
- Blueprint PDF builds, 0 undefined references; new section sec:cramer-rao-variance in econometrics11.tex.
- Adversarial statement review (independent-econometrics26-statement_review.md): no defects.
  Nits (witness only at μ=0, v=1; global unbiasedness; informal Fisher information; varLR junk value at w=0) documented in docstrings.
