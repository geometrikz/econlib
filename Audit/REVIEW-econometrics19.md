# Batch 19 review: EconLean/Econometrics/NoncentralChiSq.lean

New: ncChiSq μ = law of ‖W+μ‖² (W std Gaussian on EuclideanSpace); ncChiSq μ = ncChiSq ν when μ⬝μ = ν⬝ν
(reflection + rotation invariance); E Z³ = 0; E(Z+a)⁴ = 3+6a²+a⁴; Var((Z+a)²) = 2+4a²;
Var(ncChiSq μ) = 2|ι| + 4‖μ‖²; witness ncChiSq_witness ((3,4) vs (5,0), variance 104).
Also: docstring of ncChiSq in Asymptotics/LocalPower.lean updated (invariance now formalized).

Checks (2026-11-30): lake build EconLean warning-free; #print axioms 9/9 standard;
leanchecker exit 0; nanoda 53,654 decls no typechecker errors; blueprint PDF clean (0 undefined);
context-isolated adversarial review: no defects (nits fixed: stale docstring, cite ncChiSq_reindex).
