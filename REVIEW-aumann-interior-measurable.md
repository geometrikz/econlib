# Review: batch 23 (AumannInteriorMeasurable)

Context-isolated adversarial review (Aumann 1964/1966, Hildenbrand 1974 ch. 2, MWG 3/17): no bugs; all four main statements true and correctly stated.
- Class (interior strict monotonicity + interior ≻ boundary) is the standard Cobb–Douglas / CES (σ<1) class; gives MonotonePref and forces p ≫ 0.
- Only ∫e ≫ 0 needed: boundary endowments give positive wealth at p ≫ 0 and interior demand; zero endowment gives demand {0}; no quasi-equilibrium gap.
- Concern (fixed): original witness had e ≫ 0 a.e., so it did not exercise the ∫e ≫ 0-only feature. Added prefEconomy_interior_boundary_witness_core: half the traders own none of good 1 (bdEndow_one_of_gt).
- Coverage (documented): Leontief, linear preferences with boundary endowments, satiable/thick indifference, and zero-price equilibria remain outside; the p ≫ 0 conclusion cannot express zero-price equilibria.
- Cosmetic (kept): hypotheses stated for every trader (a.e. would do) and on all of ℝ^ι.

Aumann 1966 completeness/transitivity: not verifiable from public sources (Econometrica full text paywalled). Schmeidler (1969) "...with incomplete preferences" generalises Aumann's existence result, which indicates Aumann assumed complete preferences; transitivity unconfirmed.

Mechanical: #print axioms standard on 16 names; leanchecker exit 0 on AumannInteriorMeasurable; nanoda: no typechecker errors.
