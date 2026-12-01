# Batch 49 review: Milgrom–Shannon with infinite choice sets

**Files**
- New: `EconLean/Foundations/MonotoneCSInfinite.lean`.
- Edited: the pointer docstring in `MonotoneCS.lean`.
- Frozen statements: `EconLean/Audit/Statements/Batch49.lean` (`frozen_b49_*`).
- Blueprint: `thm:milgrom-shannon-infinite` in `foundations.tex`.

## Content
The setting is a chain `X` with arbitrary `Set X` choice sets.
- `milgrom_shannon_set`: single crossing holds iff the argmax is nondecreasing in `(t, S)` in the strong set order, over all sets.
- On a nonempty compact `S` with `f(·, t)` upper semicontinuous on `S`, and the order topology on `X`:
  - the argmax is nonempty and compact;
  - it has a greatest and a least element.
- Greatest and least maximizers rise with `(t, S)`. `exists_argmaxSet_mono` states existence and monotonicity together.
- `strongSetLESet_Icc`: intervals that rise at both ends rise in the strong set order.
- Witnesses:
  - `infinite_witness`: the hypotheses are satisfiable.
  - `moving_witness`: for `x * t`, moving from `(−1, [0,1])` to `(1, [0,2])` moves the greatest maximizer from 0 to 2.
  - Upper semicontinuity is needed: `argmaxSet_eq_empty_witness` together with `not_upperSemicontinuousOn_witness`.
  - Compactness is needed: `argmaxSet_Ico_eq_empty_witness`, where `x` on `[0,1)` is continuous but has no maximizer.

## Check 1: two context-isolated adversarial reviews (statements only)
Neither review found an error. Both confirmed:
- the quantifier structure of the iff;
- that empty argmax sets satisfy the order vacuously, which is the standard convention;
- that the topological hypotheses are sufficient;
- the Milgrom–Shannon Thm 4 citation, on a chain.

Fixes made in response:
- The witness for "upper semicontinuity is needed" did not state the failure of upper semicontinuity. Added `not_upperSemicontinuousOn_witness`, and the docstring now says the requirement is only for existence.
- There was no witness that compactness is needed. Added one.
- There was no combined existence-and-monotonicity theorem. Added `exists_argmaxSet_mono`.
- The non-vacuity witness was at a single point. Added `moving_witness` and `strongSetLESet_Icc`.
- Typo fixed: `x t` now reads `x * t`.

Open caveats:
- `OrderTopology` is stronger than needed; `ClosedIci`/`ClosedIic` would suffice.
- The Topkis citation is "cf. §2.8" and covers only the chain case.
- There is no fixed-`S` iff for infinite sets. Its converse already follows from the finite version.

## Check 2: machine checks
- Full `lake build`: 8782 jobs, 0 warnings.
- `#print axioms`: only `propext`, `Classical.choice` and `Quot.sound`.
- `leanchecker`: exit 0 on both modules.
- nanoda: 11350 declarations checked, no typechecker errors.
- `leanblueprint pdf`: builds.
