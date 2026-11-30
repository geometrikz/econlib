# Review: behavioral round 40 (AOT phase transition in the complete network)

File: `EconLean/Networks/ContagionLarge.lean` (namespace `Econ.Contagion`, builds on
`Networks/Contagion.lean`).
Frozen statements: `EconLean/Audit/Statements/BehavioralXL.lean` (3 theorems).
Blueprint: `thm:aot-phase-transition` in behavioral.tex, right after `thm:aot-ring-complete`.

## Step 1: adversarial statement review (context-isolated agent)
No MAJOR findings: the unique clearing vector after a large shock (bank 0 pays 0, others pay
(n+1)c₀) re-derived by hand; both hypotheses ε > (n+2)c₀ and (n+1)c₀ < y are sharp (at
ε = (n+2)c₀ uniqueness fails; with y ≤ (n+1)c₀ others pay in full); hypotheses jointly
satisfiable (n = 0, c₀ = 1, y = 2, ε = 1.5, ε' = 3). MINOR findings, addressed:
1. Redundant hypothesis `ε − c₀ ≤ y` removed from `complete_phase_transition`.
2. Added the conjunct that `largeVec` clears after the large shock (so the all-default claim
   is not vacuous).
3. Header now says explicitly that only the within-network jump is formalized; AOT's
   cross-network large-shock comparisons are not.
4. Header states the discontinuity: total payments fall from (n+2)y − (n+1)c₀ to (n+1)²c₀.

## Step 2: mechanical checks
- Full `lake build EconLean` on the shared tree: success (8310 jobs), no warnings.
- `#print axioms` on 3 library + 3 frozen theorems: only propext, Classical.choice, Quot.sound.
- leanchecker: ContagionLarge and BehavioralXL pass.
- leanexport + nanoda: 9526 declarations, no typechecker errors.
