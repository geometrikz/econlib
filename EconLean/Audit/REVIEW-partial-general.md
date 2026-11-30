# Review: partial versus general equilibrium (Bridges/Equilibrium/PartialGeneral)

Disposition: three context-isolated adversarial rounds; no statement ever WRONG.
- Round 1: main finding was scope: the full IKC iMPC matrix (PV constraint) has norm >= 1, so contraction results do not apply. Fixed by adding one_le_norm_of_invariant, existsUnique_isGE_of_isUnit, isGE_self_of_map_eq_zero, renaming the PE lower bound to norm_pe_le_of_isGE, and rewriting docstrings (PE split is a modelling choice; missing-intercept data are within-period differences; Wolf/N-S claims softened; homogeneity and no-spillover assumptions stated). Optional common shock in response declined.
- Round 2: all round-1 findings resolved; fixed Wolf citation (AER), A b = 0 wording, truncated-iMPC wording; added map_pe_eq_zero_of_invariant (government PV budget).
- Round 3: all resolved; applied the remaining minor suggestions (rename to map_pe_eq_zero_of_invariant, add not_isUnit_one_sub_of_invariant so the blueprint's leanok claim is formal, 0 <= mu < 1).

Reverifiers: #print axioms standard only (17 frozen); leanchecker exit 0; nanoda clean (20161 decls).

## Round 1
# Adversarial review: `Bridges/Equilibrium/PartialGeneral.lean` (B4, PE vs GE)

Scope: statements and docstrings only (proofs stripped). Inputs: `out/PartialGeneral.lean`, `out/Frozen.lean`, `out/IKC-context.lean`.

**Frozen match.** All 12 frozen statements match the module's signatures verbatim, up to line breaks (checked by eye: binders, hypotheses, instance context and conclusions agree). `isGE_iff`, `isGE_unique`, `isGE_tsum`, `crossSection_diff` and the helpers are not frozen, which is fine.

**Overall verdict.** Every statement is mathematically sound and correctly hypothesized, and none is vacuous. The real problems are scoping and docstring problems. (a) The headline example of the feedback `A`, the iMPC matrix of ARS's IKC, can **never** satisfy `‖A‖ < 1` once the PV constraint holds, and the module never says so. (b) The missing-intercept theorem gets its force from defining "the same data" as *within-period differences*, i.e. data after time fixed effects. The docstring overclaims what that shows.

---

## Per-theorem verdicts

| Theorem | Verdict | Note |
|---|---|---|
| `IsGE` (def) | MINOR | The `u = b + A u` abstraction is faithful. "PE effect" needs a precise gloss (see Q1). |
| `isGE_iff` | OK | Algebra. |
| `isGE_eq_self_iff` (frozen) | MINOR | Near-tautological: it is stated in terms of the endogenous `u`. Add a primitive version (below). |
| `norm_le_of_isGE` (frozen) | OK | Correct. Vacuous for the PV-consistent IKC (Q2). |
| `norm_le_of_isGE'` (frozen) | MINOR | Correct (triangle inequality). The name is misleading: it bounds `‖b‖`, the PE effect, i.e. it is a lower bound on `‖u‖`. Consider `norm_pe_le_of_isGE`. |
| `norm_sub_le_of_isGE` (frozen) | MINOR | Correct. The module docstring says PE is good "**exactly** to the extent that the feedback is small". That is false as an iff: `isGE_eq_self_iff` gives PE = GE whenever `A u = 0`, even with `‖A‖` huge. Say "whenever"/"sufficient". |
| `isGE_unique` | OK | Correctly needs no completeness. |
| `isGE_tsum`, `existsUnique_isGE` (frozen), `isGE_iff_eq_tsum` (frozen) | MINOR | Correct, with the right `CompleteSpace`. The hypothesis `‖A‖<1` excludes the cited application (Q2). |
| `smul_isGE` (frozen) | OK | Holds for every `μ ≠ 1`, including `μ > 1`. Only `IsGE` is claimed, so this is fine. The docstring's "static MPC" suggests `μ ∈ [0,1)`; you could note that the Neumann/rounds reading needs `|μ|<1`. |
| `IsPositive`, `IsPositive.pow`, `summable_pow_apply` | OK | |
| `le_of_isGE` (frozen) | OK (doc MINOR) | The hypotheses are needed and enough. `‖A‖<1` really is needed: with `A = 2`, `b = 1`, the unique solution is `u = -1 < b`. A closed cone (`OrderClosedTopology`) is needed for `∑ Aⁿ b ≥ 0`. The instance stack is satisfiable non-trivially (`ι → ℝ` with the sup norm and the Pi order). Doc issue: the "nonnegative iMPCs" example is exactly the case that `‖A‖<1` rules out (Q2). |
| `isGE_mono` (frozen) | OK | Same remarks. |
| `isPositive_smul` | OK | |
| `mean`, `cov`, `slope`, `response` | OK | Population moments. `slope` with intercept = cov/var. |
| `mean_add_const`, `mean_const_mul`, `mean_response` (frozen) | OK | `Nonempty J` is used correctly. |
| `crossSection_diff` | OK | |
| `crossSection_slope` (frozen) | OK | `hz : cov z z ≠ 0` is the right rank condition. |
| `crossSection_not_identified` (frozen) | MINOR (doc borders on WRONG) | The statement is correct and the quantifiers are right (∀ T ∃ γ'). `hZ` is needed, and with `Z = 0` the claim fails. The second conjunct follows from the first. The real issue: "the same cross-sectional data" means the same *differences*. Unit **levels** `x_j` are observed in a single cross-section, and in this model their mean *is* `T`. So the theorem shows non-identification only after the common level is discarded. The docstring must say why (Q4). |

---

## Answers to the specific questions

### (1) Is `u = b + A u` faithful, and is `b` the "PE effect"?
Yes, as a linear abstraction. Under one condition (stated below), `b` is the PE effect: it is the response with the aggregates on the right-hand side held at steady state (`u = 0` inside `A u`).
- In ARS's IKC: `dY = dG + M(dY − dT)` gives `b = dG − M dT` (the first-round/direct demand impulse) and `A = M`. This matches `IKC.isEq_iff`.
- The decomposition matches Kaplan–Moll–Violante's "direct vs indirect" split for a monetary shock (direct = `b`, indirect = `A u`).

Caveats to put in the `IsGE` docstring:
- **Normalization dependence.** The split `(b, A)` is not unique. In SSJ (ABRS 2021) the GE system is `H_U dU + H_Z dZ = 0`. Writing it as `u = b + A u` takes a choice `H_U = −(I − A)` (or a preconditioned version). So "the PE effect" means "relative to the chosen set of aggregates `u` held fixed", and a different choice of `u` gives a different PE effect. Also, the phrase "Jacobian of the aggregate block with respect to its own outputs" holds only under that normalization.
- "This is the linear core of the sequence-space approach" overclaims a little. SSJ solves `H_U⁻¹` directly (it computes Jacobians with the fake-news algorithm and solves with LU), not by contraction. Suggested wording: "the linear fixed-point structure underlying…".

### (2) Is `‖A‖ < 1` reasonable, and is it honestly scoped? **No, the scoping is not honest. This is the main fix.**
`‖A‖<1` is a fine *sufficient* condition in the abstract. But the module's own leading example (iMPCs, ARS 2024) can never meet it under the PV constraint:
- **Finite dimensions.** `qᵀM = qᵀ` with `q ≠ 0` makes 1 an eigenvalue of `M`. So the spectral radius is at least 1, and so is `‖M‖` in every operator norm. That is the same fact behind `IKC.not_isUnit_of_pv`.
- **Infinite horizon.** If `q ∈ ℓ¹` (summable discount weights) and `q ∘ M = q` on `ℓ^∞`, then `1 ∈ σ(M*) = σ(M)`, so again `‖M‖ ≥ 1`. In the natural weighted-`ℓ¹` norm `Σ q_t|v_t|` with `M ≥ 0`, `‖M‖ = 1` exactly.
- Hence `existsUnique_isGE`, `isGE_iff_eq_tsum`, the norm bounds and `le_of_isGE`/`isGE_mono` are all vacuous for the PV-consistent IKC.

The "Deviations" paragraph points to `IKC.existsUnique_eq` (invertibility of `1 − M`) as the alternative. That reference does not rescue the IKC: the context file itself proves that the PV condition makes `1 − M` singular. ARS get uniqueness by selecting the bounded solution with a PV-balanced fiscal path, not by contraction or invertibility.

Fixes:
1. Rewrite the setting sentence: "e.g. a *truncated or myopic* iMPC matrix, a static MPC `μ < 1`, or a composite feedback that includes policy responses. **Not** the PV-consistent iMPC matrix of ARS, for which `‖M‖ ≥ 1` (see `one_le_norm_of_invariant`)."
2. Add a short theorem that makes the scope formal (provable from the same Neumann machinery):
   ```lean
   theorem one_le_norm_of_invariant {A : E →L[ℝ] E} (φ : E →L[ℝ] ℝ) (hφ : φ ≠ 0)
       (hinv : φ.comp A = φ) : 1 ≤ ‖A‖
   ```
   Proof idea: if `‖A‖<1` then `Aⁿ v → 0`, so `φ v = φ (Aⁿ v) → 0` for all `v`. Instantiate it with `φ = q ⬝ᵥ ·` to link to `IKC.pv_budget` and `IKC.not_isUnit_of_pv`.
3. Optionally generalize existence/uniqueness to `IsUnit (1 - A)` in the Banach algebra `E →L[ℝ] E`. That covers invertible truncations. You could also note that the Neumann/rounds interpretation needs spectral radius `< 1`, i.e. `‖A‖<1` in *some* equivalent norm, so the result as stated depends on the chosen norm.
4. In the amplification bullet, drop "e.g. nonnegative iMPCs", or add "(truncated, without the PV constraint)". In finite dimensions, Perron–Frobenius gives `(I−A)⁻¹ ≥ 0 ⇔ ρ(A) < 1` for `A ≥ 0`. That is the natural condition, and you could mention it.

### (3) Is the order/amplification result correctly hypothesized?
Yes.
- `IsPositive A`, `‖A‖<1`, `0 ≤ b` and a closed positive cone give `u = Σ Aⁿ b ≥ b`.
- Monotonicity follows from linearity plus uniqueness.
- No hypothesis is redundant: dropping `‖A‖<1` gives a counterexample (above).

The only problem is the example (Q2). Also note in the docstring that standard GE dampening channels (e.g. a Taylor rule or crowding out) give a non-positive `A`, so the result does not apply to them. "Strategic complementarity" is the right label.

### (4) Missing intercept: Wolf 2023 and Nakamura–Steinsson 2018
The algebra captures the core: a common term is differenced out, and the slope identifies only `ε`. Three points need fixing.
- **Where the non-identification comes from.** In a single cross-section the levels `x_j` are observed, and `mean x = T`. The theorem gets non-identification by declaring only differences (equivalently, regressions with time fixed effects) to be "the data". The economic reason, which Wolf and N–S both give, is that the common term `γZ` cannot be separated from *other aggregate shocks and time effects*, so applied work absorbs it with time fixed effects. Say this explicitly: "cross-sectional data, i.e. data after removing a common time effect, which is confounded with other aggregate shocks…". Better still, add an unobserved common shock `η` to `response`: `x_j = ε z_j + γZ + η`. Then non-identification holds even for levels, and the theorem stops depending on a definitional choice.
- **Overclaim in "do not pin down macro effects without a model of the GE term".** This is inaccurate as a summary of Wolf. His contribution is that the intercept *can* be recovered from **aggregate time-series evidence on other shocks** (demand equivalence: under conditions, e.g. a stimulus-check-type demand shock is equivalent to a government-spending path with the same PE consumption impulse, whose aggregate effect is estimable). N–S 2018 argue that cross-sectional ("relative") estimates are still valuable *as moments that discipline models*, not that they say nothing about aggregates. Suggested wording: "…do not by themselves identify the aggregate effect. One needs either a model of the GE term or additional aggregate evidence (Wolf's demand equivalence uses aggregate responses to other shocks)."
- **Homogeneity assumptions to state under Deviations:**
  - homogeneous `ε`;
  - a GE term **common to all units**, with no exposure-correlated GE or spillovers (a SUTVA-type assumption);
  - in N–S's regional-multiplier setting, monetary policy and federal taxes are the differenced-out common terms, and the relative multiplier also differs from the aggregate one through open-economy leakage. Without the common-term assumption even `crossSection_slope` fails: the slope is contaminated.
- **Unstated link between the sections.** The module docstring presents the cross-section block as the formal version of the PE/GE split, but nothing connects `γZ` to `u − b = A u`. Either add a sentence ("`ε z_j` is unit `j`'s PE effect, `γZ` its share of the GE feedback `A u`, assumed common across units") or a small bridging lemma.

### (5) Other
- **Citation accuracy.**
  - ABRS 2021 has the full title "Using the Sequence-Space Jacobian to Solve and Estimate Heterogeneous-Agent Models" (*Econometrica* 89(5)). The module truncates it. Give the full title and the journal.
  - Wolf 2023 is *AER* 113(8), title correct.
  - ARS 2024 is *JPE*, title correct.
  - N–S 2018 is *JEP* 32(3), title correct. A reader may confuse it with N–S 2018 *QJE* (high-frequency identification), so add the journal.
  - For the regional-multiplier claim, N–S 2014 (*AER*, "Fiscal Stimulus in a Monetary Union") is the more direct reference. Chodorow-Reich (2019) is optional.
- **`isGE_eq_self_iff`.** The condition `A u = 0` is on the endogenous object. Add the primitive version: `A b = 0 → IsGE A b b`, and, under uniqueness, `u = b ↔ A b = 0`. That is the economically meaningful "no feedback on the PE impulse" condition.
- **Module docstring bullet order.** The bullet lists the names `norm_le_of_isGE, norm_sub_le_of_isGE, norm_le_of_isGE'` but then gives the bounds in a different order. Align them.
- **`smul_isGE`/`isPositive_smul`.** The text says "example satisfying the hypotheses" but should add "(for `0 ≤ μ < 1`, in a nontrivial `E`, where `‖μ • 1‖ = |μ|`)".

## Required fixes (summary)
1. **Q2 (most important):** state that the PV-consistent iMPC matrix has `‖M‖ ≥ 1` in every operator norm, and that the contraction results do not cover ARS's IKC. Add `one_le_norm_of_invariant`. Fix the misleading "Deviations" pointer and the "nonnegative iMPCs" example.
2. **Q4:** say that "same data" means same within-period differences (time-FE-absorbed). Preferably add an unobserved common shock. Replace "without a model of the GE term" with "without a model of the GE term or additional aggregate evidence (Wolf's demand equivalence)". List the homogeneity/common-GE assumptions.
3. Change "exactly to the extent" to "whenever". Rename `norm_le_of_isGE'`. Add the primitive `A b = 0` version of `isGE_eq_self_iff`. Use full citations.

None of these fixes changes a frozen statement except the optional strengthenings: generalizing to `IsUnit (1 - A)`, and the common shock `η`, which would change `response`.

## Round 2
# Adversarial review, round 2: `Bridges/Equilibrium/PartialGeneral.lean` (B4, PE vs GE)

Inputs: `out2/PartialGeneral.lean` (proofs stripped), `out2/Frozen.lean`, `out2/blueprint-pe-ge.tex`, `out2/IKC-context.lean` (context only), `REVIEW-round1.md`.

**Frozen match.** All 15 frozen statements match the module verbatim, up to line breaks. I checked binders, hypotheses, instance context and conclusions, including that `[CompleteSpace E]` is in scope for `one_le_norm_of_invariant`, `existsUnique_isGE` and `isGE_iff_eq_tsum`, and that the order instances are in scope for `le_of_isGE` and `isGE_mono`. The unfrozen items (`isGE_iff`, `isGE_unique`, `isGE_tsum`, `crossSection_diff`, the helpers) are fine.

**Overall verdict.** Round 1's main problems are fixed. The IKC scoping is now honest and formalized, the missing-intercept docstrings say what "the data" are, and the overclaim about Wolf is gone. No statement is wrong, vacuous or unsatisfiable. One new **citation error** must be fixed: Wolf 2023 is cited as *AEJ: Macro*, but it is *AER*. The rest are small docstring refinements.

---

## Per-theorem verdicts

| Theorem | Verdict | Note |
|---|---|---|
| `IsGE` (def) | OK | The module docstring now explains that the `b`/`A` split depends on normalization. |
| `isGE_iff` | OK | |
| `isGE_eq_self_iff` (frozen) | OK | Now paired with the primitive version. |
| `isGE_self_of_map_eq_zero` (frozen, new) | OK (doc MINOR) | Correct. It only says that `b` is *a* GE response. The prose "PE equals GE … in particular when `A b = 0`" (module docstring and blueprint) identifies it with *the* response `u` only when the response is unique. Counterexample without uniqueness: `A = 1`, `b = 0`, `u ≠ 0` satisfy `IsGE`, `A b = 0` and `u ≠ b`. Add "(when the GE response is unique, e.g. `‖A‖<1` or `IsUnit (1 - A)`)". |
| `existsUnique_isGE_of_isUnit` (frozen, new) | OK | Correctly needs no completeness, since `IsUnit` in `E →L[ℝ] E` supplies the inverse. It is non-vacuous (`A = 0`), and covers invertible truncations with `ρ(A) < 1` but `‖A‖ ≥ 1`. |
| `norm_le_of_isGE` (frozen) | OK | |
| `norm_pe_le_of_isGE` (frozen, renamed) | OK | The new name and docstring are accurate. |
| `norm_sub_le_of_isGE` (frozen) | OK | The docstring now says "whenever" and points out the exact-with-large-feedback case. |
| `isGE_unique` | OK | |
| `isGE_tsum`, `existsUnique_isGE` (frozen), `isGE_iff_eq_tsum` (frozen) | OK | The scope is now stated honestly (see `one_le_norm_of_invariant`). |
| `one_le_norm_of_invariant` (frozen, new) | OK (MINOR) | Correct and non-vacuous (`E = ℝ`, `A = 1`, `φ = id`). `φ.comp A = φ` is exactly the IKC condition `qᵀM = qᵀ` with `φ = q ⬝ᵥ ·`. **`[CompleteSpace E]` is not needed**: if `‖A‖<1` then `‖Aⁿ v‖ → 0`, and `φ v = φ (Aⁿ v) → 0`, in any normed space. The blueprint's proof goes through existence of the Neumann sum and so uses completeness. This is harmless but less general. It is optional now that it is frozen. |
| `smul_isGE` (frozen) | OK | `0 ≤ μ < 1` is given as the case where the hypotheses hold. `‖μ • 1‖ ≤ |μ|` always, so `‖A‖<1` holds even for a trivial `E`. |
| `IsPositive`, `IsPositive.pow`, `summable_pow_apply`, `isPositive_smul` | OK | |
| `le_of_isGE` (frozen), `isGE_mono` (frozen) | OK | The "nonnegative iMPCs" example is gone and the docstring now says "strategic complementarity". |
| `mean`, `cov`, `slope`, `response` | OK | `response` docstring now states the common elasticity, the common GE term and no spillovers. |
| `mean_add_const`, `mean_const_mul`, `crossSection_diff`, `crossSection_slope` (frozen), `mean_response` (frozen) | OK | |
| `crossSection_not_identified` (frozen) | OK | The docstring now says that the observed data are the within-period differences (after time fixed effects) and that the common level is confounded with other aggregate shocks. With that framing, the decision not to add a common shock `η` is acceptable: the claim is stated honestly as conditional on that definition of the data. The quantifiers are still right (∀ T ∃ γ′), and `hZ` is needed. |

---

## Status of the round-1 findings

| # | Round-1 finding | Status |
|---|---|---|
| Q2a | The PV-consistent iMPC matrix has `‖M‖ ≥ 1`. The contraction results do not cover ARS's IKC, and the module did not say so. | **Resolved.** There is a dedicated bullet, a theorem (`one_le_norm_of_invariant`) and a blueprint entry, with a cross-reference to `IKC.not_isUnit_of_pv`. |
| Q2b | Add `one_le_norm_of_invariant`. | **Resolved**, frozen. It is not instantiated formally with `φ = q ⬝ᵥ ·` (there is no `Matrix` bridge), which is optional; see N3. |
| Q2c | The "Deviations" pointer to `IKC.existsUnique_eq` was misleading. | **Resolved.** It is removed. Deviations now says that SSJ solves `(1 − A) u = b` directly and that `‖A‖<1` is only sufficient. |
| Q2d | Optional generalization to `IsUnit (1 - A)`. | **Resolved** (`existsUnique_isGE_of_isUnit`). |
| Q2e | The "nonnegative iMPCs" example in the amplification bullet. | **Resolved.** Removed. Round 1 also suggested noting that dampening channels (Taylor rule, crowding out) give a non-positive `A`. That note is not added; optional. |
| Q1 | Normalization dependence of the PE effect, and the overclaim "linear core of the sequence-space approach". | **Resolved.** |
| Q4a | "Same data" means same within-period differences. Optionally add a common shock `η`. | **Resolved by documentation** (the author's deliberate choice). The module docstring, the `crossSection_not_identified` docstring and the blueprint all say "data after time fixed effects". Acceptable. |
| Q4b | Overclaim of Wolf ("without a model of the GE term"). | **Resolved.** The text is now "a model of the GE term or additional aggregate evidence (as in Wolf's demand-equivalence approach)". |
| Q4c | State the homogeneity and common-GE (no-spillover) assumptions. | **Resolved** in the module docstring, the `response` docstring and the blueprint. N–S's open-economy leakage (the relative multiplier differs from the aggregate one) is not mentioned; optional. |
| Q4d | Link `γZ` to `A u`. | **Resolved** informally ("the analogue of `A u` above"). There is no bridging lemma, which is acceptable. |
| Q5 | "Exactly to the extent" should be "whenever". | **Resolved.** |
| Q5 | Rename `norm_le_of_isGE'`. | **Resolved** (`norm_pe_le_of_isGE`). |
| Q5 | Primitive `A b = 0` version. | **Resolved** (`isGE_self_of_map_eq_zero`). The suggested iff under uniqueness (`u = b ↔ A b = 0`) is not added, so the prose needs a uniqueness caveat (N2). |
| Q5 | Order of the bullets. | **Resolved.** |
| Q5 | Full citations. | **Mostly resolved.** ABRS has its full title and *Econometrica*, ARS has *JPE*, and N–S has 2014 *AER* and 2018 *JEP*. **Wolf's journal is now wrong** (N1). |
| Q5 | Hypotheses of the `smul` example. | **Resolved** ("when `0 ≤ μ < 1`"). |

---

## New issues

- **N1 (must fix, citation).** The module docstring cites "Wolf (2023, AEJ: Macro)". Wolf, "The Missing Intercept: A Demand Equivalence Approach", was published in the **American Economic Review** 113(8), 2023. Round 1 had this right. Also add the title, as the IKC context file does.
- **N2 (MINOR, doc).** "PE equals GE … in particular when `A b = 0`" (module docstring, blueprint Theorem `thm:pe_ge`) should be qualified with "when the GE response is unique". Without uniqueness, `isGE_self_of_map_eq_zero` only shows that `b` is *a* GE response. Alternatively, add `isGE_eq_self_iff_map_pe (hA : ‖A‖ < 1) (h : IsGE A b u) : u = b ↔ A b = 0`, or the same with `IsUnit (1 - A)`.
- **N3 (MINOR, scope wording).** "They apply to truncated or static MPC matrices" holds for static `μ ∈ [0,1)`. For a truncated iMPC matrix, truncation typically gives `ρ(M) < 1` but not `‖M‖ < 1` in the sup norm: the row sums of an iMPC matrix can exceed 1, because PV constrains the discounted *column* sums. So the Neumann, norm-bound and order results apply only after a renorming. In finite dimensions every norm is equivalent, so the closed order is unaffected. The `IsUnit` result applies directly. Suggested wording: "they apply to static MPCs `μ < 1`; truncated matrices are covered by `existsUnique_isGE_of_isUnit`, and by the contraction results in a norm adapted to `A` (`ρ(A) < 1`)". The blueprint's `thm:pe_ge_invariant` has the same wording.
- **N4 (MINOR, optional).** It would complete the story to note in Banach generality that invariance also rules out the `IsUnit` branch. `φ ∘ (1 − A) = 0` with `φ ≠ 0` means `1 − A` is not surjective, so `¬ IsUnit (1 - A)`, and a GE response exists only if `φ b = 0`, the Banach analogue of `IKC.pv_budget`. As it stands, the module points to `IKC.not_isUnit_of_pv` only for the finite-dimensional matrix case. A one-line lemma `not_isUnit_one_sub_of_invariant` would make the whole module consistent with ARS, who select the bounded solution rather than relying on invertibility.
- **N5 (trivial).** `one_le_norm_of_invariant` carries an unnecessary `[CompleteSpace E]` (see the table). This is not a correctness issue.

No unsatisfiable or vacuous hypotheses, wrong quantifiers or misleading names remain.

## Round 3
# Adversarial review, round 3 (short): `PartialGeneral.lean`, B4 PE vs GE

Inputs: `out3/PartialGeneral.lean`, `out3/Frozen.lean`, `out3/blueprint-pe-ge.tex`, `REVIEW-round2.md`.

**Frozen match.** All 16 frozen statements, including the new `ge_exists_only_if_invariant`, match the module verbatim up to whitespace. I checked this mechanically. The instance context is unchanged: `ge_exists_only_if_invariant` sits before `[CompleteSpace E]`, so it holds in any normed space, which is correct.

**Overall verdict.** N1, N2 and N3 are resolved. N4 is correct and non-vacuous. Two small points remain. First, the name of the N4 theorem does not say what it concludes. Second, the corollary "so `1 - A` is not invertible" appears in the prose and is marked `\leanok` in the blueprint, but it is not formalized and silently needs `φ ≠ 0`. No statement is wrong, and there are no vacuous hypotheses or wrong quantifiers.

## Verdicts per changed item

| Item | Verdict | Note |
|---|---|---|
| N1: Wolf citation | **OK** | The module now says "Wolf (2023, AER)" and the blueprint says "Wolf 2023, AER". This is correct: *AER* 113(8). Optional: add the title ("The Missing Intercept: A Demand Equivalence Approach"), as the other references have. |
| N2: `A b = 0` wording | **OK** | Both the module and the blueprint now say "`b` is *a* GE response (the unique one when `1 - A` is invertible)". This matches `isGE_self_of_map_eq_zero` together with `existsUnique_isGE_of_isUnit`, and `‖A‖<1` falls under the same case. |
| N3: truncated iMPC wording | **OK (trivial nit)** | "Truncated iMPC matrices typically have `1 - M` invertible … but need not have `‖M‖ < 1` in the sup norm" is accurate and suitably hedged. Truncation loses PV mass in the late columns, so `qᵀM ≤ qᵀ` with strict inequality there. That makes `1 - M` invertible but ill-conditioned. Nit: the module says "Static MPCs `μ < 1` satisfy the contraction results", but `μ ≤ -1` gives `‖μ•1‖ ≥ 1`. Write `0 ≤ μ < 1`, as the blueprint and the `smul_isGE` bullet already do. |
| N4: `ge_exists_only_if_invariant` (frozen, new) | **OK (name/prose MINOR)** | See below. |

## N4 in detail

**Statement:** `φ.comp A = φ → IsGE A b u → φ b = 0`.

- **Correctness and economics: OK.**
  - The proof is `φ u = φ b + φ (A u) = φ b + φ u`.
  - In the IKC with `φ = qᵀ·`, `A = M` and `b = dG − M dT`, we get `qᵀb = qᵀdG − qᵀdT`. So `φ b = 0` is exactly the government's PV budget constraint (ARS 2024). The interpretation in the docstring is right.
  - On `ℓ^∞`, `φ = ∑ q_t ·` with summable `q` (for example `q_t = (1+r)^{-t}`) is a continuous linear functional, so the Banach framing is legitimate.
- **No vacuity, quantifiers OK.**
  - `φ ≠ 0` is omitted. That is fine, because with `φ = 0` the conclusion is trivially true, not vacuous.
  - Instance: `E = ℝ`, `A = 1`, `φ = id`, `b = 0`, any `u`. All hypotheses hold and the conclusion has content.
  - The hypothesis is existential in `u` (any GE response), which is the right direction for an "only if" result.
- **MINOR, name.** `ge_exists_only_if_invariant` reads as "a GE response exists only if [something] is invariant". In fact invariance is the *hypothesis* and `φ b = 0` is the conclusion. A clearer name would be `map_pe_eq_zero_of_invariant` or `ge_exists_only_if_map_eq_zero`. The theorem is frozen, so renaming it means updating `Frozen.lean` as well. This is optional but recommended.
- **MINOR, unformalized corollary marked `\leanok`.** The module bullet and `thm:pe_ge_invariant` both say "…so `1 - A` is not invertible either". Two problems:
  - The step needs `φ ≠ 0`. Pick `b` with `φ b ≠ 0`; then no GE response exists, so `1 - A` is not surjective.
  - No Lean statement covers it. The blueprint's `\leanok` therefore overclaims slightly.

  Fix: either add `not_isUnit_one_sub_of_invariant (hφ : φ ≠ 0) (h : φ.comp A = φ) : ¬ IsUnit (1 - A)`, which is a two-line proof from this theorem and `existsUnique_isGE_of_isUnit`, or reword the prose to "(so, when `φ ≠ 0`, `1 - A` is not invertible)" and drop it from the `\leanok` claim.
- **Optional context.** Under invariance and `φ b = 0`, the GE response is still unique in ARS. They get uniqueness by restricting to the appropriate (bounded or PV-consistent) solution space, not from invertibility. The module says nothing about uniqueness in this case, which is fine because it does not claim anything there.

## Unchanged items

These items were checked in round 2 and are still OK: `IsGE`, the norm bounds, the Neumann results, `one_le_norm_of_invariant` (`[CompleteSpace E]` is still unnecessary, N5, harmless), the order results and the cross-section block. No regressions were introduced.
