# Review: behavioral round 67 (2026-12-01)

Module: `EconLean/Behavioral/FriedkinJohnsenInfluence.lean`; frozen
`Audit/Statements/BehavioralLXVII.lean`.

Results: `fj_fix_unique` (at most one Friedkin–Johnsen equilibrium per initial opinions);
`fj_influence` (one row-stochastic W, depending only on T and a, with W x₀ the unique
equilibrium for every x₀).

Check 1 (context-isolated adversarial reviewer): no MAJOR; quantifier order (W before x₀)
checked, closed-form remark verified. Minor fixed: conclusion now also states that W x₀ is an
equilibrium (theorem stands alone).

Check 2: frozen file builds; `#print axioms` only propext, Classical.choice, Quot.sound;
leanchecker clean on both modules; leanexport + nanoda: 15875 declarations, no type errors.
Full `lake build EconLean` on the shared tree: completed (8758 jobs), no errors; one warning
from another thread's Audit/Statements/Batch47.lean (unused section variable), not from this round.
Blueprint: thm:friedkin-johnsen-influence in chapters/behavioral.tex; clean build.
