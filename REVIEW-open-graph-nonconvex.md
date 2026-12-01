# Review: batch 32 — convexity cannot be dropped (GE/OpenGraphNonconvex.lean)

## Adversarial statement review (context-isolated agent)
- neQ satisfies every hypothesis of exists_equilibriumAllocation_openGraph except convexity; neQ_no_equilibriumAllocation is a correct (stronger: maximality conjunct alone) negation; NeZero guard right.
- Issues and fixes:
  - Missing packaged instance -> ADDED `convexity_needed` (K = Unit, Lebesgue on [0,1] nonatomic, ω = (1,1)).
  - Cross-file contradiction (OpenGraphAllocation Scope said convexity "not needed" in nonatomic economies) -> FIXED: only for ordered preferences; points to this file.
  - Citations: Sonnenschein 1971 now cited for the positive result; Bergstrom 1975 / Walker 1977 for acyclicity; Khan–Vohra's condition described as `x ∉ conv P(x)`; convexity-free continuum claim softened to Aumann 1966 / Hildenbrand 1974 assuming ordered preferences.
  - neQ is symmetric/degenerate: documented; an asymmetric counterexample is NOT formalized (attempted sketches with skew-symmetric "sum + cyclic angle" functions fail to give empty demand uniformly over prices near the simplex boundary while keeping monotonicity). Left open.

## Kernel checks
- #print axioms: [propext, Classical.choice, Quot.sound].
- leanchecker EconLean.GE.OpenGraphNonconvex: rc 0.
- nanoda: no typechecker errors.
