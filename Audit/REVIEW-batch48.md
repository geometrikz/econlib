# Batch 48 review: Myerson's optimal auction with asymmetric bidders

Files:
- `EconLean/Mechanism/OptimalAuctionAsym.lean` (new; namespace `Econ.AsymAuction`).
- Pointer docstrings in `OptimalAuction.lean` and `OptimalAuctionAttain.lean`.
- Frozen statements `EconLean/Audit/Statements/Batch48.lean`, as `Econ.AsymAuction.Audit.frozen_b48_*`. They sit in this namespace so that the asymmetric names take precedence.
- Blueprint `thm:optimal-auction-asym` in `mechanism.tex`.

## Content
Each bidder `b` has its own values `θ b` and type probabilities `f b`, with a common number of types `n`.
- Myerson's bound: revenue ≤ `E[Σ_b Q_b φ_b(t_b)]` ≤ `E[max(0, max_b φ_b)]`.
- Ex post envelope payments give DSIC, ex post IR, BIC and interim IR, with revenue equal to the expected virtual surplus.
- `myersonQ` sells to the bidder with the highest positive own virtual value. Under per-bidder regularity it is own-monotone and optimal (`myerson_optimal_auction`).
- The `_const` lemmas (all `rfl`) identify the symmetric case with batches 46–47. They cover `profProb`, BIC, IR, revenue, `virtualValue`, `maxVirtualValue`, `myersonQ` and `envelopeAuctionP`.
- Witness `myerson_inefficient`:
  - Bidder 0 has values 3 and 5; bidder 1 has values 1 and 2; all types are equally likely.
  - At the profile (low, high) the virtual values are 1 and 2, both positive.
  - The object goes to bidder 1, whose value 2 is below bidder 0's value 3.
  - `asym_hypotheses` shows the witness meets every hypothesis.

## Check 1: two context-isolated adversarial reviews (statements only)
Neither review found an error. Both confirmed that per-bidder indexing, the payment formula, the DSIC quantifiers and the comparison class (Q ≥ 0, Σ Q ≤ 1, BIC, interim IR, P free) are right, and both verified the witness by hand.

Caveats and what was done about them:
- The special case was only partly backed. Fixed: added `maxVirtualValue_const`, `myersonQ_const` and `envelopeAuctionP_const`.
- The witness relied on a negative virtual value (−4). Fixed: the new witness has both virtual values positive, so the weaker bidder is favored, as in Krishna §5.2.
- The witness did not show that *every* optimal mechanism misallocates. Documented as not formalized.
- The header omitted `Q ≥ 0`. Fixed.
- The headers in the symmetric files still said asymmetric bidders were not formalized. Fixed.
- Open caveats:
  - All bidders share the number of types `n`.
  - No ironing.
  - Only direct mechanisms are compared.
  - Names shadow `Econ.*` but are type-disambiguated.

## Check 2: machine checks
- Full `lake build`: 8772 jobs, 0 warnings.
- `#print axioms`: only propext, Classical.choice and Quot.sound, for the theorem, the witness, the bound and the frozen statement.
- `leanchecker`: exit 0 on both modules.
- nanoda: 10730 declarations checked, no typechecker errors (only the usual pretty-printer message).
- `leanblueprint pdf`: builds.
