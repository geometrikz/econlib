# Review: the intertemporal Keynesian cross as a PE/GE system (Bridges/Equilibrium/IKCLink)

Disposition: two context-isolated adversarial rounds; no statement WRONG. Round 1: froze iMPCMap_apply, pvFun_apply, pvFun_ne_zero (so pvFun cannot be redefined to 0); renamed pv_budget_of_isGE to pv_budget_of_isEq; added isUnit_iff_det; docstring scope fixes (upper bounds only; static vs truncated MPCs; order-preserving IsPositive). Round 2: all OK; applied wording nits (q ≠ 0; 'same statement, proved through the abstract theory'; blueprint existence and converse direction).

Reverifiers: #print axioms standard only (13 frozen); leanchecker exit 0; nanoda clean (27686 decls).

## Round 1
# Adversarial review: `Bridges/Equilibrium/IKCLink.lean`

Inputs: `IKCLink.lean` (proofs stripped), `Frozen.lean`, `PartialGeneral.lean`, `IKC-context.lean`.

## Frozen file check
All 9 frozen statements match the module verbatim (I compared them after normalising whitespace).
`open Matrix Econ.PEGE Econ.IKC` resolves the same names as the module's `open Matrix PEGE` inside `Econ.IKC`.

**Gap (MINOR, should fix).** The definitions `iMPCMap` and `pvFun` are not pinned by any frozen statement.
- `iMPCMap` is pinned indirectly by `isEq_iff_isGE`: a wrong operator would make it false.
- `pvFun` is pinned by nothing. If it were redefined as `0`, `pv_invariant` would still hold trivially, and every other frozen statement would still compile.

Fix: freeze `iMPCMap_apply`, `pvFun_apply` and `pvFun_ne_zero` as well.

## Dictionary (b = dG − M dT, A = M)
This is correct and is the standard ARS reading. ARS (2024) write `dY = dG − M dT + M dY`, where `dG − M dT` is the first-round (direct) effect, the output response holding income fixed. `IsEq M dG dT dY` unfolds to `dY = (dG − M dT) + M dY`, which is literally `IsGE (iMPCMap M) (dG − M dT) dY`.

The PV convention also checks out: `(qᵀM)_t = Σ_s q_s M_{st} = q_t` means a unit of income at t is spent fully in present value. Its invariance form, `pvFun q ∘ M = pvFun q`, is the right functional statement.

Caveat already acknowledged upstream: the PE/GE split is not unique. With fixed real rates there is no monetary channel, as in ARS's baseline.

## Verdicts

| Theorem | Verdict | Notes |
|---|---|---|
| `iMPCMap_apply`, `pvFun_apply`, `pvFun_ne_zero` | OK | These are correct, but should be frozen (see above). |
| `isEq_iff_isGE` | OK | True by unfolding, with the right quantifiers. It is a definitional bridge, which is expected. |
| `pv_invariant` | OK (statement) | Correct, and `hq` is satisfiable (e.g. `M = 1`, or column-stochastic `M` with `q = 1`). The statement only means something if `pvFun` is pinned (fix above). |
| `pv_budget_of_isGE` | MINOR | The statement is right (`q·(dG − M dT) = q·dG − q·dT`). **The name is misleading:** the hypothesis is `IsEq`, not `IsGE`. Rename it to `pv_budget_of_isEq`, or take `h : IsGE (iMPCMap M) (dG - M *ᵥ dT) dY`. The statement matches `IKC.pv_budget` exactly, so "from the abstract theory" is a claim about the proof only; the frozen statement cannot certify it. Say so, or make the IsGE-hypothesis version the one that is frozen. |
| `one_le_norm_iMPC` | OK | This is true: `q` is a left eigenvector with eigenvalue 1, so the spectral radius is ≥ 1 and every operator norm is ≥ 1. The norm is the sup-norm operator norm (max absolute row sum), as the docstring states. On an empty `ι` the hypotheses are unsatisfiable, which is a harmless degenerate case. |
| `not_isUnit_iMPC` | OK | True. It is the operator-level counterpart of `IKC.not_isUnit_of_pv`. |
| `isUnit_of_det` | MINOR | True, but only one direction. The converse also holds in finite dimensions and would make the matrix and operator notions provably interchangeable. Suggestion: `IsUnit (1 - M).det ↔ IsUnit (1 - iMPCMap M)`. |
| `not_isUnit_det_of_pv` | OK | Identical to `IKC.not_isUnit_of_pv`. The same caveat about "from the abstract theory" being proof-level applies. |
| `existsUnique_of_det` | OK | Identical to `IKC.existsUnique_eq`. The same proof-level caveat applies. |
| `isPositive_iMPC` | MINOR | The statement is correct: nonnegative entries make the operator order-preserving on the pointwise order of `ι → ℝ`, and all the required order and topology instances exist on Pi types. Two issues. (1) **The name clashes conceptually** with Mathlib's `ContinuousLinearMap.IsPositive` and `LinearMap.IsPositive`, which mean self-adjoint and positive semidefinite. That is a different notion, though it is not ambiguous here because the sup-norm `ι → ℝ` is not an inner-product space. This is a framework-level issue; consider renaming `PEGE.IsPositive` to `IsOrderPreserving` or `IsMonotoneOp`. (2) The docstring's "for use with `le_of_isGE` when ‖M‖ < 1" should add that, by `one_le_norm_iMPC`, this never happens for PV-consistent `M`. It applies only to truncated or static MPCs with max row sum < 1. A converse (iff) would be cheap to add. |

## Docstring overclaims (module header), MINOR
1. **"the contraction results of `PartialGeneral` (Neumann series, bounds, amplification) do not apply".** `norm_pe_le_of_isGE` is a bound with no contraction hypothesis, so it still applies. Change "bounds" to "the upper bounds `norm_le_of_isGE` and `norm_sub_le_of_isGE`".
2. **"when `det (1 - M)` is a unit (e.g. truncated or static MPCs)".** Static MPCs `μ ≠ 1` are guaranteed to give a unit (`IKC.static_isUnit`). Truncated matrices only *typically* do. Rewrite as "e.g. static MPCs `μ ≠ 1` (`IKC.static_isUnit`); truncated iMPC matrices typically".
3. **"a GE response exists only if `q ⬝ᵥ dG = q ⬝ᵥ dT`".** This is correct as a necessary condition. Optionally note that it is also sufficient when eigenvalue 1 has geometric multiplicity 1, because the range of `1 − M` is then `ker q`. This is not formalised, so do not imply it.
4. The Frozen header cites `Audit/REVIEW-ikc-link.md`. Make sure this report is filed there, or update the reference.

## Summary
There is no WRONG statement. The hypotheses are satisfiable and not vacuous, and the quantifiers are right. The dictionary `b = dG − M dT`, `A = M` is the canonical ARS PE/GE reading.

Fixes, by priority:
- **(a)** Freeze `pvFun_apply`, `iMPCMap_apply` and `pvFun_ne_zero`. Without them, `pv_invariant` is protected against nothing.
- **(b)** Rename `pv_budget_of_isGE` (its hypothesis is `IsEq`).
- **(c)** Tighten the three docstring phrases above.
- **(d)** Optional: strengthen `isUnit_of_det` to an iff, and rename `PEGE.IsPositive`.

## Round 2
# Adversarial review, round 2: `Bridges/Equilibrium/IKCLink.lean`

Inputs: `out2/IKCLink.lean`, `out2/Frozen.lean`, `out2/blueprint.tex`, plus the context files and `REVIEW-round1.md`.

## Frozen file check
All 13 module theorems are frozen. Each one matches the module verbatim after whitespace normalisation (checked by script). No module theorem is left unfrozen.

The `omit [DecidableEq ι]` on `pvFun_apply` is mirrored in the frozen file. `iMPCMap` and `pvFun` are now pinned by `iMPCMap_apply` and `pvFun_apply`. As a result, `pv_invariant` and `pv_budget_of_isEq` are no longer protected against nothing.

## Verdicts

| Theorem | Verdict | Notes |
|---|---|---|
| `iMPCMap_apply` | OK | It pins the operator to `M *ᵥ ·`. |
| `pvFun_apply` | OK | It pins the functional to `q ⬝ᵥ ·`. |
| `pvFun_ne_zero` | OK | This is the needed bridge to the abstract `φ ≠ 0`. |
| `isEq_iff_isGE` | OK | `b = dG − M dT`, `A = M` is the canonical ARS reading. |
| `pv_invariant` | OK | `(qᵀM)_t = Σ_s q_s M_{st} = q_t`. This is the correct functional form. |
| `pv_budget_of_isEq` | OK | The name now matches the `IsEq` hypothesis. The header honestly says "same statement, proved through the abstract theory". |
| `one_le_norm_iMPC` | OK | The norm is the sup-norm operator norm. The hypotheses are satisfiable, e.g. `M = 1`, `q = 1`. |
| `not_isUnit_iMPC` | OK | |
| `isUnit_of_det` | OK | It is now a corollary of `isUnit_iff_det`, so it is redundant but harmless. |
| `isUnit_iff_det` | OK | It is true in finite dimensions and makes the operator and matrix notions interchangeable. |
| `not_isUnit_det_of_pv` | OK | Its statement is identical to `IKC.not_isUnit_of_pv`. "From the abstract theory" describes the proof only (see N2). |
| `existsUnique_of_det` | OK | Its statement is identical to `IKC.existsUnique_eq`. The same proof-level caveat applies. |
| `isPositive_iMPC` | OK | Nonnegative entries make the map preserve `0 ≤ ·` on `ι → ℝ`, with the pointwise order. "Positive operator" is the standard ordered-vector-space term. |

There is no WRONG statement. No hypothesis is vacuous: the only degenerate case, `ι` empty with `q ≠ 0`, is unsatisfiable and harmless. The quantifiers are correct.

## Status of round-1 findings

| # | Finding | Status |
|---|---|---|
| (a) | Freeze `pvFun_apply`, `iMPCMap_apply`, `pvFun_ne_zero` | **Resolved.** |
| (b) | Rename `pv_budget_of_isGE` | **Resolved.** It is now `pv_budget_of_isEq` in the module, Frozen and the blueprint. |
| (c1) | Header "bounds" overclaim | **Resolved.** It now says "the upper bounds", and notes that `norm_pe_le_of_isGE` needs no contraction. |
| (c2) | Static vs truncated wording | **Resolved.** It now reads "static MPCs `μ ≠ 1`, `IKC.static_isUnit`; truncated iMPC matrices typically". |
| (c3) | Necessary vs sufficient PV condition | **Resolved.** The text says "exists only if" (a necessary condition) and does not imply sufficiency. |
| (c4) | Frozen header cites `Audit/REVIEW-ikc-link.md` | **Open, and cannot be verified from here.** Make sure this report (and round 1) are filed at that path. |
| (d1) | Strengthen `isUnit_of_det` to an iff | **Resolved** by adding `isUnit_iff_det`. |
| (d2) | Rename `PEGE.IsPositive` | **Declined (acceptable).** The header now describes it as an "order-preserving (`PEGE.IsPositive`)" feedback operator, which is accurate for a linear map. The header also adds the `‖M‖ < 1` caveat via `one_le_norm_iMPC`, as requested. |

## New issues (all MINOR or NIT, no blocker)

- **N1 (NIT).** The header note "`‖M‖ < 1` never holds for a PV-consistent `M`" implicitly assumes `q ≠ 0`. With `q = 0` the PV condition is trivial. Suggested fix: "for a PV-consistent `M` (`qᵀM = qᵀ`, `q ≠ 0`)".
- **N2 (MINOR, carried over).** The docstrings "**`IKC.not_isUnit_of_pv` from the abstract theory**" and "**`IKC.existsUnique_eq` from the abstract theory**" make a proof-level claim that the frozen statements cannot certify. The header already flags this for `pv_budget_of_isEq` ("same statement, proved through…"). For consistency, add the same phrase to these two items.
- **N3 (MINOR, blueprint).** "when $\det(I-M)$ is a unit the equilibrium is unique" should say "exists and is unique", because the statement is `∃!`.
- **N4 (MINOR, blueprint proof sketch).** The sketch covers only the direction det-unit ⇒ operator-unit, via `(I−M)^{-1}`. It does not cover the converse needed for `isUnit_iff_det` and for the "equivalently" in the statement. Add one line for it, e.g. "conversely, an operator inverse of `1 − M` gives a linear inverse, hence `det ≠ 0` (finite dimensions)".
- **N5 (NIT).** `isUnit_of_det` is now subsumed by `isUnit_iff_det`. Keeping it frozen is fine. Alternatively, drop it or mark it as a convenience corollary.

## Summary
All round-1 findings are resolved except (c4), the filing location, which needs an external check, and (d2), which was declined acceptably. The remaining items are wording only (N1–N4). The statements are sound and ready to freeze.
