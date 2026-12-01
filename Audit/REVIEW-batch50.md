# Batch 50 review: a posted price is optimal without regularity

## Files
- New: `EconLean/Mechanism/OptimalMechanismIrregular.lean`.
- Frozen statements: `EconLean/Audit/Statements/Batch50.lean`, named `frozen_b50_*`.
- Blueprint: `thm:posted-price-irregular` in `mechanism.tex`.

## Content
The setting is one buyer whose value takes finitely many, strictly increasing values. No regularity is assumed.

- `monotone_of_isIC`: IC forces the sale probability `q` to be nondecreasing.
- `sum_mul_eq_sum_layers`: summation by parts writes `∑ q w` as a nonnegative combination of posted-price revenues. The weights are the layers `q m − q (m − 1)`, which sum to at most 1.
- `exists_optimal_postedPrice` (Riley–Zeckhauser): the best posted price is IC and IR, and it is optimal among all IC and IR mechanisms with `q ∈ [0, 1]`.
- Witness: values 1, 2, 3 with probabilities 53/100, 1/50 and 9/20.
  - The virtual weights are 3/50, −41/100 and 27/20.
  - The distribution is irregular, and no single-crossing cutoff exists, so the earlier theorems do not apply.
  - The optimal price is 3, with revenue 27/20.
  - The naive rule of selling to every type with a nonnegative virtual weight (price 1) earns only 1. This is `irr_naive_cutoff_worse`.

## Check 1: two context-isolated adversarial reviews (statements only)
Neither review found an error in the statements. Both checked the old witness by hand.

Fixes made in response:
- **Citation.** "Myerson §6 (with one buyer ironing never needs randomization)" was our own inference. It now reads "cf. Myerson §6 (ironing)". The Börgers section number was uncertain, so the citation is now "ch. 2".
- **Wording.** "Every distribution" now reads "every finite-support distribution".
- **Witness.** The old witness did not show the naive cutoff failing. It was replaced by one where it does.

Open caveats:
- Values must be strictly increasing. The theorem holds with ties after merging tied types, but `monotone_of_isIC` needs strictness, and this is documented.
- `postedPrice_isOptimal_of_best` does not require `m ≤ n`. This is harmless.
- Ironing with many bidders is not formalized.

## Check 2: machine checks
- Full `lake build`: 8934 jobs, 0 warnings.
- `#print axioms`: only standard axioms.
- leanchecker: exit 0 on both modules.
- nanoda: 9939 declarations checked, with no typechecker errors.
- `leanblueprint pdf`: builds.

## Incident
A concurrent overwrite of the shared `EconLean.lean` dropped the `OptimalMechanismIrregular` import. I re-added it. While that import was missing, and while the witness was being edited after review, other threads saw the full build fail. It is fixed, and the integrator has been told.
