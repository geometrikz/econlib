# Review: batch 46, Myerson's revenue bound with many bidders (discrete types)

## Files
- `EconLean/Mechanism/OptimalAuction.lean` (new)
- `EconLean/Audit/Statements/Batch46.lean` (frozen statements, `frozen_b46_*`)
- Blueprint entry `thm:optimal-auction-bound` in mechanism.tex

## What is formalized
The setting is symmetric bidders `B` with independent types `j < n`, masses `f j > 0` and values `θ j`. An auction is `Q, P : B → (B → Fin n) → ℝ`.

**Definitions**
- `discInterimQ` and `discInterimP`: the interim conditional expectations.
- `IsBICAuction` and `IsIRAuction`: Bayesian IC and interim IR, stated via the single-agent discrete IC/IR.
- `virtualValue`: the discrete virtual value.

**Main results**
- `auctionRevenue_le_virtualSurplus` (discrete analogue of Myerson's Lemma 3, as an inequality): revenue ≤ E[∑_b Q_b φ(t_b)]. It needs neither monotone θ nor ∑f = 1.
- `auctionRevenue_le_max_virtualValue`: if Q ≥ 0 and ∑_b Q ≤ 1, revenue ≤ E[max(0, max_b φ(t_b))].
- `sum_profProb_filter`: the marginal of the product distribution. It justifies reading the interim quantities as conditional expectations.

**Single-agent building blocks for attainment**
- `envelopeP`
- `envelopeP_isIC`: monotone q and monotone θ ⟹ IC.
- `envelopeP_isIR`
- `envelopeP_revenue`: revenue equals the virtual surplus exactly.

## Check 1: context-isolated adversarial statement review
**Reviewer A: OK.**
- It ran an LP over 300 random instances (2 bidders, 2–3 types, unsorted θ, unnormalized f). The maximum BIC+IR revenue never exceeded the bound; the gap was at most 1e-14.
- Its minor findings were documentation only: normalization, the Lemma 3 identity versus the inequality, symmetric bidders, and the θ-monotonicity wording. All are fixed in the header.

**Reviewer B: minor.**
- It confirmed that the bound is true without regularity; an LP search found no counterexample.
- Its fixes were documentation: the citation now reads "discrete analogue, as an inequality", the unused θ-monotonicity is noted, and the meaning of virtualValue without ∑f = 1 is explained. All applied.
- It also listed missing companion results, all deferred: attainment, the exact multi-bidder identity, asymmetric bidders, ironing and witnesses.

**Follow-up review of the envelope lemmas (reviewer B): OK.** All six statements are true. Indices stay below n, and junk values at n−1 are harmless.

## Check 2: mechanical
- Full `lake build`: 8732 jobs, 0 warnings.
- `#print axioms`: only propext, Classical.choice and Quot.sound.
- `leanchecker EconLean.Mechanism.OptimalAuction`: exit 0.
- nanoda: no typechecker errors.
- `leanblueprint pdf`: builds.

## Next
Attainment. Use the virtual-surplus-maximizing allocation with ex post envelope payments `P_b(t) = θ_{t_b} Q_b(t) − ∑_{i<t_b} Δθ_i Q_b(i, t_{−b})`. With regularity this is DSIC and attains the bound.
