# Batch 22 review: EconLean/Econometrics/Asymptotics/OLSAsymptoticNormal.lean

New: fully proved asymptotic normality of scalar (no-intercept) OLS with i.i.d. data, heteroskedasticity
allowed, from Mathlib's strong law + central limit theorem + Slutsky (no LLN/CLT hypotheses):
√n(β̂ₙ − β) →d q⁻¹Y, Y ~ N(0, Var(xε)); limit law N(0, Var(xε)/q²). Witness on infinitePi of cells:
x ∈ {1,2}, ε = xη, q = 5/2, Var(xε) = 17/2, Avar 34/25 vs classical 1.

Checks (2026-11-30): lake build EconLean warning-free; #print axioms 6/6 standard; leanchecker exit 0;
nanoda 57,177 decls no typechecker errors; blueprint PDF clean (0 undefined); context-isolated adversarial
review: no defects. Nits addressed: limit-law docstring generic; hxx noted as implied by hq.
Remaining nits: White (1980) citation slightly loose for i.i.d. normality (kept alongside Hayashi).
