# Batch 20 review: EconLean/Econometrics/Asymptotics/HC0Consistency.lean

New: White's HC0 estimator (olsN, hc0Meat, sampleGram, hc0Var, robustMeat); exact expansion of the meat
in d = β̂ − β (hc0Meat_eq); a.s. consistency Ŝₙ → E[ε²xxᵀ] (hc0Meat_consistent) and
Sₙ⁻¹ŜₙSₙ⁻¹ → Q⁻¹ΩQ⁻¹ (hc0Var_consistent) in the i.i.d. setting of ols_consistent plus finite
E|ε²x_ax_b|, E|εx_ax_bx_c|, E|x_ax_bx_cx_d|; witness hc0_witness on Measure.infinitePi of N(0,1).

Checks (2026-11-30): lake build EconLean warning-free; #print axioms 15/15 standard;
leanchecker exit 0; nanoda 52,387 decls no typechecker errors; blueprint PDF clean (0 undefined);
context-isolated adversarial review: no defects. Nits addressed in docs: i.i.d. scope vs White's inid
setting; witness is homoskedastic with k = 1; witness docstring now claims only sandwich convergence.
Open follow-ups: a heteroskedastic witness (x = (1, z), ε = zη); trim redundant hypotheses
(hεxxx, hxx, hxε follow from hεxx, hxxxx).
