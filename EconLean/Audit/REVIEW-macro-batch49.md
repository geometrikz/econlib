# Review: macro batch 49 (law of large numbers for finite Markov chains)

Module: `EconLean/Macro/DP/MarkovLLN.lean` (builds on `Macro/DP/Irreducible.lean`).
Frozen statements: `EconLean/Audit/Statements/MacroBatch49.lean` (`frozen_mlln49_*`).

## Adversarial statement review (context-isolated agent, 2026-12-01)

Round 1: no MAJOR. Verified: `pathProb` is exactly μ(x₀)∏Q(xᵢ,xᵢ₊₁) (index conventions checked) and consistent across n; `ex_last` is the one-step Markov property; marginal μQⁿ; maximum principle and Poisson solvability hypotheses (irreducibility only, no aperiodicity); telescoping decomposition; `lln_L2` quantifier order (C uniform in μ, n) and sharp O(1/n) rate valid for periodic chains; event encoding in `lln_prob`; states/constants in applications.
MINOR, all fixed:
1. Added `lln_prob_uniform` (Chebyshev bound uniform in μ); `lln_prob` derived from it.
2. Edge case s = 0 noted in `employment_lln`.
3. Job-finding rate renamed φ (clash with averaged function f).
NOTEs fixed: docstrings no longer suggest almost-sure convergence; Norris cited "cf." as the strong law; added `poisson_unique`; deterministic bound for the flip chain mentioned.

Round 2: no MAJOR; MINOR ("never converges" → "need not converge" for the flip chain) fixed; shadowed local φ renamed ψ.

## Machine checks
- Compiles warning-free; `lake build EconLean.Audit.Statements.MacroBatch49` OK.
- `#print axioms`: 29 declarations, all `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for the module and MacroBatch49.
- nanoda: 24,725 declarations, no typechecker errors (usual 1 pretty-printer error).
