# Review: GE/AumannInterior.lean + AumannCore weakening (batch 20a)

Context-isolated adversarial review (Aumann 1964, Hildenbrand 1974 Ch. 2-3, MWG 3/17-18): no bugs; nothing vacuous or mis-quantified.
- InteriorStronglyMonotone / BoundaryWorse: correct; Cobb–Douglas and CES σ<1 satisfy both (CES σ>1 is not covered by BoundaryWorse).
- InCore.isWalrasianEquilibrium_of_monotone: Hildenbrand's version (e ≫ 0 a.e., monotone prefs, p ≥ 0, p ≠ 0); p ≫ 0 cannot be claimed (Leontief free goods).
- _of_interior / inCore_iff_of_interior: p ≫ 0 canonical; hypotheses consistent.
- AumannCore not_integral_neg / exists_price now take MonotonePref: correct (strong monotonicity was never needed).
- Concern fixed: witness iff could be vacuous -> added explicit equilibrium cobbAlloc at p = (3,4) (cobbContinuum_isWalrasianEquilibrium, cobbContinuum_inCore).
- Minor (kept): `0 < ∑ p` in pos_of_mem_demand_of_interior is superfluous but harmless.

Mechanical: #print axioms standard for all 21 checked names; leanchecker exit 0 (AumannInterior, AumannCore); nanoda: no typechecker errors.
