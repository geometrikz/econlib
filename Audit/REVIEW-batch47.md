# Batch 47 review: Myerson's optimal auction attains the bound

Files: `EconLean/Mechanism/OptimalAuctionAttain.lean` (new), the docstring of
`EconLean/Mechanism/OptimalAuction.lean` (pointer to attainment), and the frozen statements in
`EconLean/Audit/Statements/Batch47.lean` (`frozen_b47_*`). Blueprint: `thm:optimal-auction-attain`
in `mechanism.tex`.

## Content
- Ex post envelope payments `P_b(t) = θ_{t_b} Q_b(t) − Σ_{i<t_b} (θ_{i+1} − θ_i) Q_b(i, t_{−b})`.
- With an own-type-monotone allocation and nondecreasing values, they make the auction
  dominant-strategy IC, hence Bayesian IC. For `Q ≥ 0` the auction is ex post and interim IR.
  Expected revenue equals the expected virtual surplus.
- `myersonQ`: the highest positive virtual value wins, and ties are split equally. Under
  regularity it is own-type monotone, and it attains `Σ_b Q_b φ = max(0, max_b φ)` pointwise.
- `myerson_optimal_auction`: the auction is DSIC, ex post IR, BIC and interim IR, and allocates at
  most one object. Its revenue is `E[max(0, max φ)]`, which is at least that of every BIC,
  interim IR, feasible auction.
- Witnesses: `n = 2`, `θ = 1, 2`, `f = 1/2`. The virtual values are `0, 2`, so the distribution
  is regular. A tie at the high type gives each bidder `1/2`; the low type is never served.

## Check 1: two context-isolated adversarial reviews (statements only, proofs stripped)
Neither review found a correctness error. Both said the comparison class (`Q ≥ 0`,
`Σ Q ≤ 1`, BIC, interim IR, unrestricted `P`) is the right one. Their caveats, and the fixes:
- The headline stated only BIC and interim IR. **Fixed:** DSIC and ex post IR are now conjuncts,
  and `envelopeAuction_expostIR` is new.
- The witness was thin. **Fixed:** added `myerson_witness_tie` and `myerson_witness_reserve`.
- The "§6" citation was uncertain. **Fixed:** it now reads "regular case", with MWG and Krishna
  given as continuous-type versions and Elkind (2007) as the discrete source.
- `E[·]` is meaningful only when `Σf = 1`. **Documented:** both sides of every revenue statement
  scale by the same constant `(Σf)^|B|`.
- The header bullet for DSIC omitted the hypothesis that `θ` is monotone. **Fixed.**
- Open, and out of scope: symmetric bidders only, no ironing, and no revelation principle (the
  comparison is over direct mechanisms).

## Check 2: machine checks
- Full `lake build`: 8758 jobs, 0 warnings, 0 errors.
- `#print axioms`: only propext, Classical.choice and Quot.sound, for the headline theorem, the
  new lemma, the witnesses and the frozen statement.
- `leanchecker`: exit 0 on OptimalAuctionAttain and on Batch47.
- nanoda: 10651 declarations checked, no typechecker errors. The one "Unable to print axioms"
  message is the usual pretty-printer message.
- `leanblueprint pdf` builds.

Also restored: the imports for `Audit/Statements/Batch44`–`Batch46` in the shared `EconLean.lean`
had been lost to a concurrent overwrite. They are re-added (in-place sed) after Batch43.
