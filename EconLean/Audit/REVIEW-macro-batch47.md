# Review: macro batch 47 (Ricardian equivalence in the intertemporal Keynesian cross)

Module: `EconLean/Macro/IKCRicardian.lean` (builds on `Macro/IKC.lean`).
Frozen statements: `EconLean/Audit/Statements/MacroBatch47.lean` (`frozen_ikcric47_*`).

## Adversarial statement review (context-isolated agent, 2026-12-01)

Round 1: no MAJOR. Verified by hand: raM orientation matches IKC's convention;
PV condition; TANK formula matches Bilbiie/GLV at a fixed real rate; kernel of
I − M is the constants so `tank_iff` is a full characterization; sign and
magnitude of the non-Ricardian tax multiplier; the example.
MINOR, all fixed:
1. μ unrestricted. Headline `tank_not_ricardian` now assumes 0 < μ < 1; algebraic results documented as holding for μ ≠ 1.
2. q arbitrary. raM documented as the flat-consumption rule, permanent income iff q_t ∝ β^t with β(1+r)=1.
3. Example only showed existence. Restated as uniqueness under the dY₂ = 0 selection.
4. Equal incidence across TANK types disclosed.
NOTEs fixed: "date where policy is inactive" wording; selection described as convergence to steady state (not boundedness); μ vs λ naming noted; cross-reference dropped; same-dG/equal-PV wording.

Round 2: no MAJOR or MINOR. Three cosmetic docstring notes applied.

## Machine checks
- Compiles warning-free; `lake build EconLean.Audit.Statements.MacroBatch47` OK.
- `#print axioms`: 21 declarations, all `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for the module and MacroBatch47.
- nanoda: 10,188 declarations, no typechecker errors (usual 1 pretty-printer error).
