# Review: macro batch 26 (Rogoff conservative banker, Poole instrument choice)

Date: 2026-11-30. Modules: `Macro/Monetary/Rogoff.lean`, `Macro/Monetary/Poole.lean`;
frozen statements in `Audit/Statements/MacroBatch26.lean`.

## Step 1: context-isolated adversarial review

Two rounds by a context-isolated referee working only from statements and
docstrings. The referee re-derived by hand the banker's best response, the RE
inflation bias `πᵉ = λ_b k`, the expected social loss `L(λ_b)`, `L'`, the root
of `g` in `(0, λ)`, Poole's money-target outcome and variances, and the
criterion `a σ_v² < (a + 2c) σ_u²`. All correct.

Round 1 (accept with minor revisions), fixed:
- major: `banker_best_response` only proved `≤` while the docstring claimed
  uniqueness. Added `banker_best_response_unique` (strict).
- minor: docstring had the bias direction backwards; reworded.
- minor: no end-to-end statement for society's equilibrium loss. Added
  `socialLoss`, `socialEL`, `socialEL_eq`, `optimal_banker`.
- nits: rationale for `λ_b ≥ 0`, citations, endogenous money under an
  interest-rate target, hypothesis names, added `interest_better_iff`.

Round 2 (accept): only nits. Fixed: the `λ_b < 0` remark is now marked
informal and worded precisely; `socialEL` docstring links to
`re_expectations` and `banker_best_response_unique`; Poole hypotheses renamed
`hsv_pos`/`hsu_pos`. Not changed: the best-response theorems spell out the
formula rather than `policy` (definitionally equal).

## Step 2: mechanical checks

- `lake build`: clean, no warnings, no `sorry`.
- `#print axioms`: 30/30 declarations use only `[propext, Classical.choice, Quot.sound]`.
- `leanchecker`: exit 0 for Rogoff, Poole, MacroBatch26.
- nanoda: 18,430 declarations, no typechecker errors (the usual 1 pretty-printer error).
