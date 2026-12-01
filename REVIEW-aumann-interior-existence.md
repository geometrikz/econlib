# Review: batch 20b (FreeGoodDemand, generalised IntegrableEndowment/IntegrableAllocation, AumannInteriorExistence)

Context-isolated adversarial review (Aumann 1966, Hildenbrand 1974 ch. 2, HHK 1974, MWG 3/17): no bugs, nothing vacuous or mis-quantified.
- FreeGoodImproves: consistent with Cobb–Douglas, fails for Leontief (correct); all bridge lemmas OK.
- exists_equilibriumDistribution_of_integrable_of_monotone: HHK distributional equilibrium; MonotonePref (Walras) and FreeGoodImproves (p ≫ 0) both needed.
- Allocation versions OK (nonatomicity needed for purification without convexity).
- Witness cdTilt_logCharC_core non-trivial: not strongly monotone, heterogeneous (cdRel_zero_ne_one), unbounded endowments.
- Concern 1 (fixed): "e ≫ 0 a.e." was unnecessary for core equivalence under InteriorStronglyMonotone + BoundaryWorse. Added
  InCore.isWalrasianEquilibrium_of_interior_agg / inCore_iff_of_interior_agg (only ∫e ≫ 0); relEconomyOn_interior_core now has
  unconditional core equivalence.
- Concern 2 (documented): Rational is asked on all of ℝ^ι though only the orthant matters.
- Cosmetic (kept): _prob and _of_monotone share a conclusion; _prob is a stepping stone.

Mechanical: #print axioms standard (27 names); leanchecker exit 0 on FreeGoodDemand, IntegrableEndowment, IntegrableAllocation,
AumannInterior, AumannInteriorExistence; nanoda: no typechecker errors.
