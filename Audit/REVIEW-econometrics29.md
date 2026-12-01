# Batch 29 review: ARMA ψ-weights (PsiWeights.lean)

- Build: `lake build EconLean` warning-free, no `sorry`.
- `#print axioms`: 9/9 declarations use only [propext, Classical.choice, Quot.sound].
- leanchecker EconLean.Econometrics.TimeSeries.PsiWeights: exit 0.
- nanoda: 16372 declarations, no typechecker errors (only the usual "Unable to print axioms").
- Blueprint PDF builds, 0 undefined references; new section sec:psi-weights in econometrics5.tex.
- Adversarial statement review (independent-econometrics29-statement_review.md): no defects.
  Nits fixed: θ-indexing note vs ARMA.lean; stale "ψ-weights not computed" note in ARMA.lean (doc-only edit) now points here;
  citations tightened. ARMA(1,1) closed form proved (psiW_arma11); MA-part summability witness not added.
