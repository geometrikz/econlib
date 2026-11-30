# Batch 18 review: EconLean/Econometrics/NormalLinearVariance.lean

New results: E[Z⁴]=3, Var(Z²)=2, Var(χ²(r))=2r, Var(s²)=2σ⁴/(n−k), exact χ² interval for σ²
(P(SSR/b ≤ σ² ≤ SSR/a) = χ²(n−k)[a,b]), symmetry of t(m), equal t tails, witness `variance_witness`.

Checks (2026-11-30):
- `lake build EconLean`: success, no warnings (-DautoImplicit=false per lakefile).
- `#print axioms`: 10/10 public declarations use only [propext, Classical.choice, Quot.sound].
- `leanchecker EconLean.Econometrics.NormalLinearVariance`: exit 0.
- nanoda: 57,203 declarations, no typechecker errors (only the usual "Unable to print axioms").
- Blueprint PDF: builds, no undefined references; section sec:normal-linear-variance in econometrics11.tex.
- Adversarial context-isolated statement review: no defects (see independent-econometrics18-statement_review.md).
  Nit fixed: blueprint statements now repeat the full-rank hypothesis.
