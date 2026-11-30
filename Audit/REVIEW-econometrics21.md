# Batch 21 review: EconLean/Econometrics/Asymptotics/HC0Heteroskedastic.lean

New: heteroskedastic i.i.d. witness for hc0Var_consistent. Cells uniform on Fin 4 (uniformOn univ),
z ∈ {0,1}, η ∈ {±1} independent, x = (1, z), ε = zη, on Measure.infinitePi. Proves all nine hypotheses,
Q = [[1,½],[½,½]], Ω = [[½,½],[½,½]], σ² = ½, Ω ≠ σ²Q, HC0 sandwich → [[0,0],[0,2]] a.s., vs σ²Q⁻¹ = [[1,−1],[−1,2]].
Also: docstring cross-reference added in HC0Consistency.lean (doc-only).

Checks (2026-11-30): lake build EconLean warning-free; #print axioms 14/14 standard; leanchecker exit 0;
nanoda 39,591 decls no typechecker errors; blueprint PDF clean (0 undefined); context-isolated adversarial
review: no defects (all arithmetic verified by hand; intercept's zero robust variance confirmed correct
for this saturated design). Nits addressed: informal-only claims marked; cross-references added.
