# Review: macro batch 41 (Cobb–Douglas from Pareto ideas)

Date: 2026-11-30. Module: `Macro/Growth/ParetoIdeas.lean`; frozen statements
in `Audit/Statements/MacroBatch41.lean`.

## Step 1: context-isolated adversarial review

Two rounds. The referee re-derived the single-idea tail
`K^α L^β y^{−(α+β)}` for `y ≥ max(K, L)`, the `N`-idea formula, and the
Fréchet limit at `y_N = (N K^α L^β)^{1/(α+β)} z`; checked that `IsPareto`
is satisfiable only for `α > 0` and that, with independence, it forces
`μ univ = 1`; and confirmed the independence structure (i.i.d. pairs,
independent coordinates) is Jones's.

Round 1 (revise) fixed:
- major: the Fréchet limit was a real sequence; added `globalPF` (best of
  `N` ideas) and `best_idea_frechet`, a limit of probabilities.
- major: `frontier` was presented as the production function; renamed
  `frechetScale` and documented as the scale of `globalPF`.
- major: CRS was algebra on a definition; added pathwise `globalPF_crs`.
- minor: exponents not claimed as factor shares; local production
  function, direction of technical change and the mean (θ > 1) disclosed.

Round 2 (accept). Nits handled in docstrings (CDF on `z > 0`, the 0 floor).
Not done (minor): a formal joint witness of i.i.d. Pareto pairs
(disclosed in the module docstring).

## Step 2: mechanical checks

- `lake build`: clean, no warnings, no `sorry`.
- `#print axioms`: 15/15 use only `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for the module and MacroBatch41.
- nanoda: 43,197 declarations, no typechecker errors (usual 1 pretty-printer error).
