# Review: batch 33 — non-transitive preferences with integrable endowments (GE/OpenGraphIntegrable.lean)

## Adversarial statement review (context-isolated agent)
- Hypotheses consistent; sMax is the faithful Debreu/Hildenbrand quasi-demand; quantifiers fine; e ≫ 0 a.e. corollary a genuine (free-disposal) equilibrium; witness OK.
- MAJOR: without ∫e ≫ 0 the quasi-equilibrium theorems are trivial whenever some good has zero aggregate endowment (p = δ_j, x = e). FIXED: added `exists_quasiEquilibriumAllocation_openGraph_nontrivial` (hypothesis ∫ e ≫ 0; conclusions: positive-wealth agents have positive measure and a.e. such agent is at a genuine demand); Scope docstring now states the triviality precisely.
- Stage lemma wording overstated -> reworded ("free-disposal equilibrium distribution ... recorded as quasi-demand").
- Witness unboundedness was pointwise -> ADDED `unbEndow_ess_unbounded` (every level exceeded on a positive-measure set); docstring cites cycQ_injective/cycle/no_utility.

## Kernel checks
- #print axioms (all main decls): [propext, Classical.choice, Quot.sound].
- leanchecker EconLean.GE.OpenGraphIntegrable: rc 0.
- nanoda: no typechecker errors.
