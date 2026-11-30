# Batch 25 review: n-sample Cramér–Rao for the Gaussian mean (CramerRaoSample.lean)

- Build: `lake build EconLean` warning-free, no `sorry`.
- `#print axioms`: 17/17 declarations use only [propext, Classical.choice, Quot.sound].
- leanchecker EconLean.Econometrics.CramerRaoSample: exit 0.
- nanoda: 51088 declarations, no typechecker errors (only the usual "Unable to print axioms").
- Blueprint PDF builds, 0 undefined references; new section sec:cramer-rao-sample in econometrics11.tex.
- Adversarial statement review (independent-econometrics25-statement_review.md): no defects.
  Nits: witness now states L² and unbiasedness explicitly; Casella–Berger citation corrected to Cor. 7.3.10;
  `K > 1` convenience documented; unbiasedness-for-all-t kept (textbook form).
