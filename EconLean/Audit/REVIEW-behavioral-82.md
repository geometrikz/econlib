# Review: behavioral round 82 (Bass diffusion)

Module: `EconLean/Behavioral/BassDiffusion.lean` (namespace `Econ.Bass`). Frozen:
`Audit/Statements/BehavioralLXXXII.lean`. Blueprint: `thm:bass-diffusion`.

Check 1 (isolated adversarial reviewer, stripped statements): no major issues. Minor points
fixed: header now says `rate_le`/`rate_peak` are algebra over all real F (F* in [0,1) only
when q ≥ p); added `peak_sales` (F'(t) ≤ F'(t*)) so the sales-peak claim is a theorem;
`bassF_peak_time` relaxed to `p ≤ q`; `den_pos` documented. Not formalized: ODE uniqueness,
F'' inflection characterization (stated in header).

Check 2: frozen file builds; `#print axioms` = propext, Classical.choice, Quot.sound for all
10 decls; leanchecker on module and frozen file clean; leanexport + nanoda: 20215 decls,
no typechecker errors. Full `lake build EconLean` on shared tree: success (9046 jobs).
