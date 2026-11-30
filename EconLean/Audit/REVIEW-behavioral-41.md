# Review: behavioral round 41 (AOT: large shocks equalize ring and complete networks)

File: `EconLean/Networks/ContagionRingLarge.lean` (namespace `Econ.Contagion`, builds on
`Contagion.lean` and `ContagionLarge.lean`).
Frozen statements: `EconLean/Audit/Statements/BehavioralXLI.lean` (3 theorems).
Blueprint: `thm:aot-large-equalize` in behavioral.tex, after `thm:aot-phase-transition`.

## Step 1: adversarial statement review (context-isolated agent)
No MAJOR findings: the unique ring clearing vector after a large shock (bank k pays k·c₀)
re-derived by hand, including uniqueness; hypotheses needed and satisfiable (c₀ = 1,
y = n + 2, ε = n + 3); the cast-heavy hypotheses of `large_shock_equalizes` match the header's
m = n + 3 banks; the large-shock part asserts existence, so it is not vacuous. MINOR findings,
addressed:
1. The moderate-shock part now states that banks 0 and 1 both default in the ring.
2. It now includes the greatest-clearing-vector claims (the full conclusion of
   `ring_more_fragile`).
3. Header notes that fragility is measured by the number of defaults only.

## Step 2: mechanical checks
- Full `lake build EconLean` on the shared tree: success (8332 jobs), no warnings.
- `#print axioms` on 3 library + 3 frozen theorems: only propext, Classical.choice, Quot.sound.
- leanchecker: ContagionRingLarge and BehavioralXLI pass.
- leanexport + nanoda: 10059 declarations, no typechecker errors.
