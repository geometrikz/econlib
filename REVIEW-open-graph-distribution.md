# Review: batch 30 — equilibrium distributions with non-transitive preferences (GE/OpenGraphDistribution.lean)

## Adversarial statement review (context-isolated agent)
Verdict: all statements sound and non-vacuous; main theorem is a genuine free-disposal equilibrium-distribution theorem (marginal ν, a.e. maximality over the full budget set, budgets bind, integrable, ∫x ≤ ∫ω, excess-supply goods free). Witness genuine: continuum of pairwise distinct (in preference) cyclic types, hypotheses hand-checked for all t ∈ [0,1].
Fixes applied (docstrings only):
- Khan–Vohra attribution softened ("in the spirit of"; finite step credited to Shafer–Sonnenschein / Gale–Mas-Colell).
- Scope now explicit: not nested with Khan–Vohra (more type regularity; convexity required whereas the nonatomic theory needs none; they allow ∫ω ≫ 0 and get exact clearing).
- "nonnegative prices" added to the sMax lemma description; stage concentration described as outer; witness says Lebesgue measure and that types differ in preference.
Noted, not changed: openness/convexity on all of ℝ^ι (stronger, harmless); `0 ≤ p` in not_pref_of_mem_sMax unnecessary.

## Kernel checks (13 declarations)
- #print axioms: all [propext, Classical.choice, Quot.sound].
- leanchecker EconLean.GE.OpenGraphDistribution: rc 0.
- nanoda: 41233 declarations, no typechecker errors (usual single "Unable to print axioms").

## Next
Allocation (individualistic) form on a nonatomic population; then dropping convexity via Lyapunov.
