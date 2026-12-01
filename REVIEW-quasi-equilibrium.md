# Review: batch 25 (QuasiEquilibrium)

Context-isolated adversarial review (Hildenbrand 1974 ch. 2, Debreu quasi-equilibrium, HHK 1974, MWG 17): no bugs.
- quasiDemand is Debreu's quasi-equilibrium condition; closed graph for all prices; Walras' law under monotonicity; equals demand at positive wealth.
- exists_quasiEquilibriumDistribution: prices in the simplex (may vanish), quasi-demand a.e., p·x = p·e, ∫x ≤ ∫e, complementary slackness p_i(∫e_i − ∫x_i) = 0 — Hildenbrand's free-disposal quasi-equilibrium; no convexity.
- e ≫ 0 a.s. is the standard sufficient condition for equilibrium; only positive wealth a.e. is used (documented).
- Leontief witness: existence with free disposal, and no equilibrium with p ≫ 0 and exact clearing for any ρ; free-good property fails.
- Concerns (documented in module Scope): distribution level only, no allocation-level free-disposal theorem yet; preferences from a compact metric family of jointly continuous monotone utilities.
- Cosmetic (kept): hagg is implied by e ≫ 0 a.s.; cost p x = cost p e conclusion is redundant given monotonicity; equilibrium price p = (1,0) not pinned down by a lemma.

Mechanical: #print axioms standard on 16 names; leanchecker exit 0; nanoda: no typechecker errors.
