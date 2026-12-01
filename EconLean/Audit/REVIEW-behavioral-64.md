# Review: behavioral round 64 (2026-12-01)

Module: `EconLean/Networks/BestShotExistence.lean`; frozen `Audit/Statements/BehavioralLXIV.lean`.

Result: `exists_equilibrium` (best-shot network game with incomplete information: a symmetric
equilibrium exists for every cost c and neighbour-degree distribution w ≥ 0, Σ w = 1), with
helpers hUp/hLo, `hUp_eventually_le`, `hLo_le_hUp_eventually`.

Check 1 (context-isolated adversarial reviewer): no MAJOR; checked edge cases c ≤ 0, c ≥ 1 and
non-triviality for 0 < c < 1. Minors fixed: renamed the lower-bound lemma; header says what w
is in GGJVY. Import Mathlib.Basic.Real.Basic (in BestShotDegree) is the non-deprecated path.

Check 2: frozen file builds; `#print axioms` only propext, Classical.choice, Quot.sound;
leanchecker clean on both modules; leanexport + nanoda: 10654 declarations, no type errors.
Full `lake build EconLean` on the shared tree: completed (8728 jobs), no errors or warnings.
Blueprint: thm:ggjvy-best-shot-exists in chapters/behavioral.tex; pdf + web build clean.
