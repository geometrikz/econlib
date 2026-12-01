# Review: batch 31 — equilibrium allocations with non-transitive preferences (GE/OpenGraphAllocation.lean)

## Adversarial statement review (context-isolated agent)
Verdict: statements sound, no vacuous/contradictory hypotheses; conclusion is a genuine individualistic free-disposal equilibrium (integrable, a.e. maximal over the full budget set, budgets bind, ∫x ≤ ∫ω∘c, excess-supply goods free). Witness non-trivial (idType injective on [0,1], Lebesgue nonatomic, cycQ distinct and cyclic).
Fixes applied: Scope and docstring now say "special case of Aumann–Schmeidler / Khan–Vohra, strictly weaker" and list the extra assumptions (convexity, compact type space with jointly open graph, ω ≫ 0 continuous); μ = 0 documented as trivial.

## Kernel checks (3 declarations)
- #print axioms: [propext, Classical.choice, Quot.sound].
- leanchecker EconLean.GE.OpenGraphAllocation: rc 0.
- nanoda: 44750 declarations, no typechecker errors.

## Next
Drop convexity of upper sections (needs Lyapunov convexification of the distribution step: convexified finite economies with open-graph, non-convex preferences).
