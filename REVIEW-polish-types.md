# Review: batch 21 (PolishTypes, Polish generalisation of IntegrableAllocation / AumannRelations / AumannInteriorExistence, AumannPolishWitness)

Context-isolated adversarial review (Aumann 1964/1966, Hildenbrand 1974 ch. 2, HHK 1974, MWG 3/17): no statement bugs.
- exists_equilibriumDistribution_of_polish: genuine equilibrium distribution (marginal exactly ν, a.e. demand, integrable, mean clearing, p ≫ 0). Hypotheses standard and consistent.
- exists_typeStage / typeTrunc: marginal honestly stated as ν.map (typeTrunc C t₀).
- CompactSpace → SecondCountableTopology + CompleteSpace (+ MetricSpace, BorelSpace): natural for the Ulam-tightness route; completeness not superfluous (non-complete separable metric spaces carry non-tight Borel probabilities). Using MetricSpace rather than PolishSpace is cosmetic.
- Concern (documented): Hildenbrand's closed-convergence space of continuous monotone preferences is already compact, so economically the Polish version widens admissible parametrizations, not the set of preferences. The witness cdSq (types -log a ∈ ℝ, unbounded) can be reparametrized over [0,1] via τ = 1/(1+t²). Witness still exercises the new statement (K = ℝ, type law not carried by any bounded set). Added a Scope section in AumannPolishWitness and a sentence in the blueprint.
- Cosmetic (fixed): module docstring said cdSq "not convex in general"; each cdSq t is quasi-concave. Corrected.
- Docstrings of changed theorems ("Polish (complete separable metric)") match statements.

Mechanical: #print axioms standard [propext, Classical.choice, Quot.sound] on 27 names; leanchecker exit 0 on PolishTypes, IntegrableAllocation, AumannRelations, AumannInteriorExistence, AumannFiniteTypes, AumannPolishWitness; nanoda: 49384 declarations, no typechecker errors (only the expected "Unable to print axioms").
