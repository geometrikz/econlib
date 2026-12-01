# Review: macro batch 48 (multi-period tax smoothing with risk-free debt)

Module: `EconLean/Macro/Fiscal/AMSSTree.lean` (extends the one-step `Macro/Fiscal/AMSS.lean`).
Frozen statements: `EconLean/Audit/Statements/MacroBatch48.lean` (`frozen_amsst48_*`).

## Adversarial statement review (context-isolated agent, 2026-12-01)

Round 1: no MAJOR. Verified: event-tree encoding and i.i.d. probabilities; budget timing (risk-free issue at 1/R owed in every child, none at T, b₀ at root); objective; global optimality over all policies (values on lists longer than T irrelevant); Euler necessity (only differentiability, π>0, β>0) and sufficiency (supporting-line convexity); martingale, expected-tax and deterministic corollaries; both examples by hand.
MINOR, all fixed:
1. example_stochastic said "borrowing 1/2"; the government lends. Fixed.
2. Date-1 subsidy (−1/2) now labelled, penalized symmetrically by quadratic cost.
3. Added `expected_tax_of_optimal` (corollary of optimality, not just of the martingale).
4. Global differentiability of C disclosed.
NOTEs addressed in Deviations/title: Barro's model / AMSS exogenous-rate benchmark (no Ramsey multiplier, endogenous price or debt limits); state-independent transitions; no transversality; β<1 not needed; no general existence theorem (examples exhibit optima).

Round 2: no MAJOR; one MINOR wording ("not Markov" → state-independent transitions) fixed.

## Machine checks
- Compiles warning-free; `lake build EconLean.Audit.Statements.MacroBatch48` OK.
- `#print axioms`: 27 declarations; 26 `[propext, Classical.choice, Quot.sound]`, 1 `[propext, Quot.sound]`.
- `leanchecker`: exit 0 for the module and MacroBatch48.
- nanoda: 18,737 declarations, no typechecker errors (usual 1 pretty-printer error).
