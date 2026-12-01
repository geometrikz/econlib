# Review: GE/QuasiAllocation.lean (batch 27)

## What the file proves
- `IsQuasiEquilibrium` and `IsFreeDisposalEquilibrium` are the allocation-level notions. Each requires:
  - prices in the simplex;
  - an integrable allocation `x`;
  - almost every bundle in the quasi-demand (resp. the demand) at wealth p·e(a);
  - total consumption at most total endowment (∫x ≤ ∫e);
  - complementary slackness: pᵢ(∫eᵢ − ∫xᵢ) = 0 for every good.
- `exists_quasiEquilibrium_charEconomyOn`: existence on any finite nonatomic population with measurable characteristics, a compact metric family of jointly continuous monotone utilities, integrable endowments and ∫e ≫ 0.
- `exists_freeDisposalEquilibrium_charEconomyOn`: if moreover e ≫ 0 a.e., the bundles are in the demand.
- Leontief population witnesses:
  - `leontief_allocation_exists`: a free-disposal equilibrium exists.
  - `leontief_allocation_no_positive`: there is no Walrasian equilibrium with p ≫ 0.
  - `leontief_allocation_exact`: exact clearing is attainable at p = (1, 0).
- The proof pushes the population forward, uses Hildenbrand's distribution theorem, then disintegrates and represents the kernel on [0, 1]. Because demand is unbounded at zero prices, integrability comes from Tonelli using ∫‖y‖dρ < ∞. Finally, Lyapunov convexity of the selection integrals and a barycenter argument produce the allocation.

## Adversarial review (context-isolated, statements only)
Verdict: **no bugs**. The definitions are faithful:
- the wealth is p·e;
- x ≥ 0 comes from the budget set;
- free-disposal clearing is equivalent to p·∫x = p·∫e;
- no trivial solutions exist.

The hypotheses are sensible: they are not vacuous, since the witness instantiates all of them. They are a special case of Hildenbrand (1974) within the stated scope (a compact utility family).

Concerns and how each was resolved:
1. **The witness shows zero prices are needed, not that free disposal is.** In this economy, p = (1, 0) with x = e is an exact Walrasian equilibrium. *Fixed:* added `leontief_allocation_exact`, and the module header and blueprint now say so explicitly.
2. **Nit:** `hagg` is mostly redundant in the free-disposal theorem given e ≫ 0. Left in place; it only rules out μ = 0. Cosmetic.
3. **Nit:** `hc0` is required for every trader rather than a.e., because the `ContinuumEconomy` structure demands it. Harmless.

The distribution-level file's scope note was updated to point to this file.

## Mechanical checks
- `#print axioms` on all 6 main declarations: `[propext, Classical.choice, Quot.sound]`.
- leanchecker on EconLean.GE.QuasiAllocation: exit 0.
- nanoda on the 5 main theorems: 44888 declarations, no typechecker errors (only the usual "Unable to print axioms" note).
- No sorry, no warnings.
