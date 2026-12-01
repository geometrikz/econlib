# Batch 31 review: ψ-weights of a general ARMA and the causal representation (PsiARMA.lean)

- Build: `lake build EconLean` warning-free, no `sorry`.
- `#print axioms`: 12/12 declarations use only [propext, Classical.choice, Quot.sound] (re-run after witness strengthening).
- leanchecker EconLean.Econometrics.TimeSeries.PsiARMA: exit 0.
- nanoda: 48821 declarations, no typechecker errors (only the usual "Unable to print axioms").
- Blueprint PDF builds, 0 undefined references; new section sec:psi-arma in econometrics5.tex.
- Adversarial statement review (independent-econometrics31-statement_review.md): no defects; 4 nits.
  Fixed: arma11_witness now also instantiates arma_ma_isARMA_of_roots; conventions (θ₀ not normalised,
  orders are upper bounds, tsum vs finite sum) documented.
