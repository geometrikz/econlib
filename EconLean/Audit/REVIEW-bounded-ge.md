# Review: bounded rationality and GE feedback (Bridges/Behavioral/BoundedGE)

Disposition: three context-isolated adversarial rounds; no statement WRONG. Round 1: renamed cogGE to attnGE (uniform attenuation in the spirit of Gabaix/Angeletos–Lian, not Gabaix's horizon form); level-k numbering offset and expectational-feedback reading stated; bias result called an accounting identity; bias_amplified now concludes `IsGE A c (u' - u) ∧ c ≤ u' - u`; froze isGE_sub. Round 2 (pass with nits): the invariant-functional lemma only reflects non-existence of GE when φ b ≠ 0, so it was renamed levelK_invariant and a new witness levelK_not_tendsto_of_isGE (feedback 2, impulse 1: GE −1 exists, u_k = 2^{k+1} − 1 diverges) was added and frozen; froze isGE_smul, norm_smul_lt; wording fixes. Round 3 (pass with nits): witness arithmetic and frozen match (18/18) confirmed; applied docstring nits (non-E-stable sign flip, GSW analogy, substitutes covered when ‖A‖ < 1, b is the impulse). Names isGE_of_mean_zero_bias and bias_amplified kept; docstrings state the exact content.

Reverifiers: #print axioms standard only (18 frozen); leanchecker exit 0; nanoda clean (20279 decls). Blueprint sec:bounded_ge builds, 0 undefined references, 20 \lean names checked.

## Round 1
# Adversarial review: `Bridges/Behavioral/BoundedGE.lean` (bridge B6)

Inputs: `out/BoundedGE.lean`, `out/Frozen.lean`, `out/PartialGeneral.lean` (proofs stripped).

## Frozen-file check

All 13 `frozen_bge_*` statements match the module verbatim: binders, hypotheses, conclusions and `omit ... in` lines. I checked this mechanically and then by eye where the regex tripped on docstrings. The file does not freeze `isGE_sub`, `isGE_smul` or `norm_smul_lt`. These are helpers, which is acceptable, but `isGE_sub` carries the "same multiplier" claim in the header (see `bias_amplified`), so consider freezing it.

## Verdicts

| Theorem | Verdict | Note |
|---|---|---|
| `isGE_add`, `isGE_sub`, `isGE_smul` | OK | Linearity; non-vacuous. |
| `isGE_of_mean_zero_bias` | MINOR | True but nearly tautological; the docstring overclaims ("idiosyncratic"). |
| `levelK` (def), `levelK_succ`, `levelK_eq_sum` | MINOR | Correct; the level index is off by one from FW/GSW, and "level-0 outcome = PE impulse" is a reduced form. |
| `norm_sub_levelK_le` | OK | Holds without `CompleteSpace` (u − u_k = A^{k+1} u), as stated. Fine. |
| `tendsto_levelK` | MINOR (citation) | Correct, but attributing convergence to GSW inverts GSW's headline. |
| `levelK_mono` | OK | Needs only positivity and b ≥ 0; no contraction needed. Correct. |
| `levelK_le_ge` | OK | Non-vacuous (E = ℝ, A = μ·1, 0 ≤ μ < 1). |
| `cogGE` (def), `norm_smul_lt`, `isGE_cogGE`, `cogGE_zero`, `cogGE_one` | MINOR (naming/citation) | Uniform θA is not Gabaix's horizon-compounded discounting of expectations. |
| `cogGE_mono` | OK (statement) / MINOR (doc) | Correct and hypotheses satisfiable. |
| `bias_amplified` | MINOR | Statement proves only `c ≤ u' − u`; the docstring's "same multiplier" is not in it. |

No theorem is WRONG. No hypotheses are vacuous or unsatisfiable, and the quantifiers are right. The real problems are in the docstrings and citations.

## Findings and fixes

### 1. Level-k: indexing and the "PE impulse" claim (MINOR)
* In Farhi–Werning (2019) and García-Schmidt–Woodford (2019), level-0 is a *belief* about the path of aggregates (the steady state). **Level-1** agents best-respond to it, and their outcome is the PE impulse. Here `levelK A b 0 = b`, so `levelK A b k` is FW's level-(k+1). Fix: say "`levelK A b k` is the outcome of level-(k+1) thinking in FW's indexing (level-0 beliefs = steady state)", or rename the docstring wording "level-0 outcome".
* FW and GSW iterate only on *expectations of future* aggregates. Current-period markets clear in temporary equilibrium, so the true recursion is `u_k = b + A_c u_k + A_f u_{k-1}`. This maps to the module's form only with `b' = (1−A_c)⁻¹ b` and `A' = (1−A_c)⁻¹ A_f`. In that case the "level-0 outcome" `b'` already contains contemporaneous GE, and it is not the PE impulse of `PartialGeneral`. Fix: add one sentence to Scope saying that `A` here must be read as the expectational (forward) feedback, with any within-period equilibrium folded into `b` and `A`.

### 2. Convergence attributed to GSW (MINOR, citation overclaim)
* GSW's headline is that, under a long-lasting interest-rate peg, reflective (level-k) equilibrium does **not** converge to the rational-expectations (neo-Fisherian) solution. They use level-k as a *selection* device precisely when RE is indeterminate or the feedback is not contractive. Under `‖A‖ < 1` the RE response is unique, so `tendsto_levelK` covers only the benign case.
* `PartialGeneral` itself shows (`one_le_norm_of_invariant`, `not_isUnit_one_sub_of_invariant`) that the full iMPC matrix of the incomplete-markets model, which is FW's own setting, has `‖M‖ ≥ 1`. So `norm_sub_levelK_le`, `tendsto_levelK`, `levelK_le_ge` and `cogGE_*` do **not** apply to the canonical FW application as stated.
* Fix: in the header and the `tendsto_levelK` doc, write "in the contractive case (`‖A‖ < 1`, sufficient; spectral radius < 1 is the sharp condition) level-k converges to the unique RE response. GSW's non-convergence result for long-lasting pegs, and FW's iMPC case with `‖M‖ ≥ 1`, lie outside these hypotheses." Optionally add a counterexample lemma: if `φ ∘ A = φ` and `φ b ≠ 0`, then `φ (levelK A b k) = (k+1) φ b`, which diverges. This is easy to prove and formalizes the limit.

### 3. "Cognitive discounting" naming (MINOR, overclaim)
* In Gabaix (2020), agents discount *expected future deviations* from steady state, `E^BR[x_{t+h}] = m^h E[x_{t+h}]`. This compounds with the horizon and leaves current-period variables undistorted. `cogGE` scales the *whole* feedback operator uniformly by θ, contemporaneous entries included. So `θ = 0` gives the pure PE impulse, while in Gabaix `m = 0` still leaves current-period GE.
* The uniform θA reduced form is closer to the "attenuation of GE feedback" in Angeletos–Lian (2018 AER, forward guidance without common knowledge; 2023 Handbook chapter), or to a static Gabaix sparsity model.
* Fix: change the docstring to "uniform attenuation of the GE feedback (θ A), a static reduced form in the spirit of Gabaix (2020) and Angeletos–Lian; Gabaix's horizon-dependent discounting `m^h` is the special case only when A is the one-step-forward operator of a recursive model." Optionally rename `cogGE` to `attenGE` or keep the name with that caveat. Also say "agents respond to aggregates as if the feedback were θA", not "perceive". A fixed point of a *perceived* system is not in general the realized outcome; it is here only because the behavioral equilibrium is defined as that fixed point.
* `cogGE` is a `tsum` and is junk (0 when not summable) outside `‖θA‖ < 1`. All theorems guard this correctly, but say so in the def docstring.
* `cogGE_one` has no docstring of its own (its text sits on `cogGE_zero`). This is cosmetic.

### 4. `isGE_of_mean_zero_bias` (MINOR, trivially true in a misleading way)
* The conclusion follows from `∑ w_i • (b + e_i) = b`, which is pure algebra. The aggregate impulse is *assumed* to be the weighted sum of individual impulses, and the feedback `A` is common to all agents. The hypothesis is exact cross-sectional cancellation, not "idiosyncratic" in the stochastic sense (independent, mean zero in expectation).
* What matters economically is excluded: (i) biases in *beliefs about aggregates* or about `A`. These do not wash out (Angeletos–Lian: dispersed information and higher-order beliefs attenuate GE). (ii) Heterogeneous feedback, for example MPC heterogeneity, where biases correlated with exposure move aggregates even when they average to zero.
* Fix: rename the docstring to "**Biases that cancel in the cross-section leave the aggregate impulse, hence the GE response, unchanged**". State the assumptions (additive biases in the PE impulse only, homogeneous feedback, linear aggregation) and note that this is an accounting identity, not a law-of-large-numbers result. Do **not** cite Becker (1962) here. Becker's "irrational behavior" result gets downward-sloping market demand from the budget set (opportunity-set effects under random choice), not from cancellation of mean-zero biases.

### 5. `bias_amplified` (MINOR)
* The statement gives only `c ≤ u' − u`, which is weak amplification. With `A = 0` it is an equality, so "amplified" means "not dampened". The docstring and header claim "moves it by the GE response to `c` … by the same multiplier as fundamentals", but the theorem does not state that.
* Fix: strengthen the statement to a conjunction, `IsGE A c (u' − u) ∧ c ≤ u' − u`, or add a separate frozen lemma `IsGE A c (u' − u)` (this is `isGE_sub` applied to `hu'` and `hu`). Also freeze `isGE_sub`.

### 6. Scope and other notes
* "Dampens GE amplification, never reverses it" (`levelK_le_ge`) is correctly qualified to complementarities, `b ≥ 0` and contraction. Keep the Scope note on strategic substitutes, where level-k oscillates.
* `IsPositive A` is aggregate-level complementarity (positive feedback operator), not strategic complementarity among individual agents. Say "positive feedback (aggregate complementarity)".
* An optional bridge would unify the two reduced forms: `levelK` is the truncation of the Neumann series and `cogGE` is its geometric reweighting (Angeletos–Lian's observation). One lemma `cogGE A θ b = ∑ θⁿ Aⁿ b` would make the comparison explicit.

## Summary
The statements are mathematically sound and non-vacuous, and they match the frozen file verbatim. There are four main fixes:
1. Level-k indexing and the temporary-equilibrium caveat.
2. Stop citing GSW for convergence; flag that the FW iMPC case violates `‖A‖ < 1`.
3. Re-describe `cogGE` as uniform attenuation rather than Gabaix's horizon-compounded discounting.
4. Weaken the "idiosyncratic biases wash out" rhetoric, and add the "same multiplier" equality to `bias_amplified`.

## Round 2
# Adversarial review, round 2: `Bridges/Behavioral/BoundedGE.lean` (bridge B6)

Inputs: `out2/BoundedGE.lean`, `out2/Frozen.lean`, `out2/PartialGeneral.lean` (proofs stripped).
I checked the statements against `PartialGeneral` (`IsGE A b u := u = b + A u`; `IsPositive A := ∀ v, 0 ≤ v → 0 ≤ A v`; `map_pe_eq_zero_of_invariant`).

## Verdict: PASS WITH NITS

Every statement is mathematically sound. None is vacuous: all are satisfiable on `E = ℝ`, `A = μ•1`, `0 ≤ μ < 1`. Quantifiers and typeclass `omit`s are correct.
One should-fix concerns the economic framing of the new `levelK_divergence`: the header uses it as evidence of non-convergence, and it cannot carry that claim. Another concerns frozen coverage. Neither is blocking.

## Frozen-file check

I compared the files mechanically after stripping comments and normalizing whitespace, then checked the `omit ... in` lines by eye. All 15 `frozen_bge_*` statements match the module exactly: binders, hypotheses, conclusions and `omit` lines. `isGE_sub` is now frozen, as round 1 asked.
Two public theorems are **not frozen**: `isGE_smul` and `norm_smul_lt` (see finding 2).

## Round-1 points: status

| R1 | Point | Status |
|---|---|---|
| 1 | Level-k indexing; temporary-equilibrium caveat (`b` not literally PE) | Resolved in the header and the `levelK` doc. One leftover is in finding 6. |
| 2 | GSW convergence citation; FW iMPC has `‖A‖ ≥ 1`; divergence lemma | Citation fixed. The divergence lemma was added, but the header misreads it (finding 1). |
| 3 | `cogGE` → uniform attenuation; junk `tsum`; "perceive"; `cogGE_one` doc | Mostly resolved: renamed `attnGE`, caveat and junk value documented. Leftover wording in finding 4. |
| 4 | `mean_zero_bias` = accounting identity; no Becker | Resolved in the docstring and header; Becker is gone. Only the name remains (finding 5). |
| 5 | `bias_amplified` "same multiplier" | Resolved: the conclusion is now `IsGE A c (u' - u) ∧ c ≤ u' - u`. |
| 6 | "Aggregate complementarity" wording; unifying lemma | Not done. These were optional, so they are nits (finding 6). |

## Findings

1. **should-fix: `levelK_divergence` does not show that level-k fails to converge to an existing GE response.**
   The header says convergence "is not automatic" because under `φ ∘ A = φ`, `φ (u_k) = (k+1) φ b` "grows without bound unless `φ b = 0`". But by `PartialGeneral.map_pe_eq_zero_of_invariant`, a GE response exists only if `φ b = 0`.
   - When `φ b ≠ 0`, the divergence happens because there is no rational-expectations (RE) response at all, so nothing exists to converge to.
   - When a GE response exists (`φ b = 0`, the fiscally backed case FW actually study), the lemma gives `φ (u_k) = 0` and says nothing about convergence.

   So the lemma does not separate "a contraction is needed" from "a solution is needed". The name "divergence" also oversells an identity that holds for `φ = 0`.
   Fix:
   - (a) Add one sentence to the docstring and header: "when `φ b ≠ 0` no GE response exists (`map_pe_eq_zero_of_invariant`); when it exists, this lemma is silent".
   - (b) Add a genuine witness that a GE response exists while level-k diverges, then freeze it. On `E = ℝ` with `A = μ • 1`, `μ ≤ -1` or `μ > 1`, and `b ≠ 0`: `smul_isGE` gives the unique GE response `b/(1-μ)`, while `¬ Tendsto (levelK A b) atTop (𝓝 u)` (`|levelK| ≥ ...` or non-Cauchy).
   - (c) Optionally rename the lemma to `map_levelK_of_invariant`.

2. **should-fix: frozen coverage is incomplete.**
   - `isGE_smul` is public and the header advertises it ("responses are linear in the impulse"), but it is not frozen.
   - `norm_smul_lt` is public and not frozen.

   Fix: add `frozen_bge_isGE_smul`. Either freeze `norm_smul_lt` as well, or make it `private` or move it to an internal namespace so that "every public theorem frozen" holds.

3. **nit: "likewise" in the GSW sentence (header, ll. 23-24) conflates two mechanisms.**
   GSW's non-convergence under long pegs comes from a feedback that is not contractive at the zero-lower-bound peg, where the perfect-foresight solution is not the limit of belief revision. It has nothing to do with an invariant budget functional.
   Fix: write "García-Schmidt and Woodford (2019) find, by a different mechanism, that under long interest-rate pegs belief revision need not converge to the perfect-foresight solution." Ideally, cite the witness from finding 1(b).

4. **nit: leftover "cognitive discounting" and "perceived" wording.**
   - The `attnGE_mono` docstring says "the response under cognitive discounting".
   - The `isGE_attnGE` docstring says "The discounted response is the GE response under the perceived feedback".

   Both contradict the rename and the round-1 request.
   Fix: write "the response under attenuated feedback" and "agents respond as if the feedback were `θ A`". Also give `attnGE_one` its own docstring: it still shares one with `attnGE_zero`, and that docstring describes both.

5. **nit: the name `isGE_of_mean_zero_bias` still suggests a law-of-large-numbers result.**
   Also, the weights `w` are not required to be nonnegative, so "weighted mean" is loose. This is harmless algebraically.
   Fix: rename to `isGE_of_offsetting_bias`, or add `(hw0 : ∀ i, 0 ≤ w i)` if a population-share reading is intended. Update the frozen copy to match.

6. **nit: header caveat versus result wording, and "complementarities".**
   - The header says `b` is "not literally the PE impulse" under the folding reading. Yet `levelK_le_ge` and the header (l. 27) still say "between the PE impulse and the GE response". Fix: write "between the first-round outcome `b` (the PE impulse in the purely static reading) and the GE response".
   - `IsPositive A` is aggregate positive feedback, not strategic complementarity among agents. Fix: write "positive feedback (aggregate complementarity)" once in the Scope paragraph.

7. **nit: `bias_amplified` is weak amplification.**
   `c ≤ u' - u` is equality when `A = 0`, so "amplified" means "not dampened". The docstring is now honest ("at least `c`"), but the bolded title still says "amplified".
   Fix: retitle it "Common biases are not dampened", or add a strict version under `0 < A c`-type hypotheses (requires a strict order, so optional).

8. **nit: docstrings are missing on `isGE_sub`, `isGE_smul`, `levelK_succ`, `norm_smul_lt`.**
   Fix: add one-liners.

9. **nit: the `isGE_attnGE` hypotheses are narrower than the economics needs.**
   They require `‖A‖ < 1 ∧ θ ∈ [0,1]`, not `‖θ • A‖ < 1`. This is fine for the attenuation reading, but it excludes over-reaction (`θ > 1`, as in some diagnostic-expectations variants) even where the series converges.
   Fix (optional): add a general version with `(h : ‖θ • A‖ < 1)` and keep the current one as a corollary.

## Spot checks (no issue found)

- `levelK_eq_sum` is the correct `range (k+1)` partial Neumann sum.
- `norm_sub_levelK_le` is the correct tail bound `‖A‖^{k+1}‖b‖/(1-‖A‖)`. It holds without `CompleteSpace` because a solution `u` is assumed.
- `levelK_mono` needs no contraction. This is correct, since `u_{k+1} - u_k = A^{k+1} b ≥ 0`.
- `levelK_le_ge` and `bias_amplified` correctly keep `CompleteSpace` and `OrderClosedTopology` for the limit argument.
- `attnGE_zero` correctly needs no completeness, since all terms after the first are 0. `attnGE_one` correctly uses the uniqueness of `IsGE` under contraction.
- `attnGE_mono` needs `PosSMulMono`, which is added. It holds on `ℝ`.
- In `levelK_divergence`, `(k + 1) * φ b` elaborates in `ℝ` with `↑k`. It is correct as an identity.
- Citations are correct: García-Schmidt–Woodford (2019, AER 109(1)); Farhi–Werning (2019, AER 109(11)); Gabaix (2020, AER 110(8)); Angeletos–Lian (2018, AER 108(9)).
- Unverifiable: the Frozen header says the statements were copied "after the context-isolated adversarial review (record in `Audit/REVIEW-bounded-ge.md`)". Make sure that record exists and reflects this round before merging.

## Round 3
# Adversarial review, round 3: `Bridges/Behavioral/BoundedGE.lean` (bridge B6)

Inputs: `out3/BoundedGE.lean`, `out3/Frozen.lean`, `out3/PartialGeneral.lean` (statements only).

## Verdict: PASS WITH NITS

All 18 public statements are mathematically sound and satisfiable (`E = ℝ`, `A = μ • id`, `0 ≤ μ < 1`). Hypotheses are neither vacuous nor contradictory, and quantifiers are correct. Every round-2 should-fix is resolved. What remains is wording and optional strengthening.

## Witness theorem `levelK_not_tendsto_of_isGE`: arithmetic checked, true
- GE part: `IsGE (2•id) 1 (-1)` unfolds to `-1 = 1 + 2·(-1) = -1`. True.
- Level-k part: `u_0 = 1` and `u_{k+1} = 1 + 2 u_k` give `1, 3, 7, 15, …`, i.e. `u_k = 2^{k+1} - 1` (induction: `1 + 2(2^{k+1} - 1) = 2^{k+2} - 1`). This is unbounded, so no `L : ℝ` is a limit.
- The statement quantifies `∀ L`, so it is a genuine non-convergence claim, not just "does not converge to -1".
- This settles round-2 finding 1(b): a GE response exists (`1 - A = -1` is invertible) and level-k still diverges.

## Frozen check
- I compared the statements mechanically (comments stripped, whitespace normalized) and checked the `omit … in` lines by eye. All 18 public theorems have a `frozen_bge_*` copy with identical binders, hypotheses and conclusions. None is missing and none is extra.
- `norm_smul_lt` sits in the module's `Order` section with all four order/completeness instances omitted. Its frozen copy sits in the `Linear` section. The two instance contexts are the same, so this is equivalent.
- No public theorem is unfrozen.

## Round-2 findings: status
| R2 | Status |
|---|---|
| 1 divergence lemma misframed | Resolved. Renamed `levelK_invariant`; the docstring and header now say the growth reflects non-existence (`map_pe_eq_zero_of_invariant`); a witness was added. |
| 2 `isGE_smul`, `norm_smul_lt` unfrozen | Resolved. Both are frozen. |
| 3 GSW "likewise" | Resolved. Now "a dynamic version of the first phenomenon, not formalized" (see nit 2). |
| 4 "cognitive discounting"/"perceived" | Resolved. `attnGE_one` now has its own docstring. |
| 5 `mean_zero_bias` name / signed weights | Partly resolved. The docstring now says no sign restriction is needed; the name is unchanged (nit 5). |
| 6 "PE impulse" wording; "aggregate positive feedback" | Resolved (`levelK_le_ge` now says "between `b` and the GE response"). |
| 7 `bias_amplified` weak amplification | Docstring retitled "pass through the GE multiplier", but the identifier is still `bias_amplified` (nit 4). |
| 8 missing docstrings | Resolved. |
| 9 `isGE_attnGE` excludes θ > 1 | Not done. It was optional and remains a nit (6). |

## Findings

1. **should-fix (economic framing of the witness): the sign reversal goes unremarked.** With `A = 2`, the GE response `-1` has the opposite sign to the impulse `+1`. That is the textbook non-E-stable equilibrium (Samuelson correspondence principle; Evans–Honkapohja). It is also the substance of the GSW paradox: perfect foresight predicts the "wrong-sign" (neo-Fisherian) response, and reflection does not reach it. The docstring only says "has no limit", so a reader may take `-1` as a well-behaved GE multiplier.
   Fix:
   - Add one sentence to the docstring and the header: "with `‖A‖ > 1` the RE response can have the opposite sign to the impulse and is not E-stable, which is the GSW paradox in miniature".
   - Optionally add a sign-preserving companion with `A = -1`, `b = 1`: the GE response is `1/2`, while `u_k` alternates `1, 0, 1, 0`. This shows non-convergence can occur even when the RE response has the intuitive sign.

2. **nit: "dynamic version of the first phenomenon" (header, ll. 28-29) overstates the link.** GSW use continuous belief revision in a forward-looking NK model, not discrete level-k on a static `A`. Their non-convergence for long pegs comes from explosive roots of the expectational feedback. That is analogous to the witness, but it is not a dynamic version of it.
   Fix: write "an analogous phenomenon in a dynamic model (the expectational feedback is not contractive under long pegs), not formalized here".

3. **nit: the Scope sentence on strategic substitutes is inaccurate.** "Strategic-substitutes cases (where level-k outcomes oscillate) are not covered" is wrong for the linear case. Negative feedback with `‖A‖ < 1` is covered by `norm_sub_levelK_le` and `tendsto_levelK`, where the outcomes oscillate but converge. Only the order results need positive feedback.
   Fix: write "the order results (`levelK_mono`, `levelK_le_ge`, `attnGE_mono`, `bias_amplified`) need positive feedback; with substitutes, level-k outcomes oscillate (and converge when `‖A‖ < 1`); nonlinear cases are not covered".

4. **nit: the identifier `bias_amplified` still says "amplified".** `c ≤ u' - u` holds with equality when `A = 0`, so the conclusion means only "not dampened". The docstring title is now honest; the name is not. Fix: rename to `bias_passthrough` or `bias_not_dampened`, and update the frozen copy.

5. **nit: `isGE_of_mean_zero_bias` keeps its name (carry-over from R2-5).** The name is acceptable with the new docstring, but `isGE_of_offsetting_bias` describes the content better: weights may be signed, so the expression is not a mean. Fix: rename, and rename the frozen copy, or leave as is with a one-word note "(weighted, signed)".

6. **nit (optional, carry-over from R2-9): `isGE_attnGE` excludes over-reaction.** Its hypotheses are `‖A‖ < 1 ∧ θ ∈ [0,1]`, not `‖θ • A‖ < 1`, so it excludes `θ > 1` (diagnostic or over-extrapolative expectations) even where the series converges. Fix: add `isGE_attnGE'` with `(h : ‖θ • A‖ < 1)`, and keep the current theorem as a corollary via `norm_smul_lt`.

7. **nit: the witness is a single example.** A parametric version would show the phenomenon is generic, not a knife-edge: `∀ μ, (μ ≤ -1 ∨ 1 < μ) → b ≠ 0 → IsGE (μ•id) b (b/(1-μ)) ∧ ∀ L, ¬Tendsto (levelK (μ•id) b) atTop (𝓝 L)`. It would build on `PartialGeneral.smul_isGE`. Fix (optional): add it and freeze it, keeping the `A = 2` instance as a corollary.

8. **nit: the header's "PE effect (θ = 0)" (l. 40, and the `attnGE_zero` docstring) clashes with the folding caveat (ll. 15-16).** The caveat says `b` is not literally the PE impulse in the dynamic reading. Fix: write "the first-round outcome `b` (the PE effect in the static reading)", as was already done for `levelK_le_ge`.

9. **nit (process): the audit record cannot be verified.** The Frozen header cites `Audit/REVIEW-bounded-ge.md` as the review record. Before merging, make sure it exists and includes this round's verdict.

## Spot checks (no issue)
- `levelK_invariant`: `φ u_{k+1} = φ b + φ (A u_k) = φ b + φ u_k`, so the closed form `(↑k + 1) * φ b` (in `ℝ`) is correct.
- `norm_sub_levelK_le` follows from `u - u_k = A^{k+1} u` and `‖u‖ ≤ ‖b‖/(1-‖A‖)`; it correctly needs no completeness.
- `levelK_le_ge`: `u - u_k = A^{k+1} u ≥ 0` because `u ≥ b ≥ 0`; the hypotheses are sufficient and used.
- `attnGE_mono`: `∑ θⁿ Aⁿ b` has nonnegative terms that are monotone in `θ ≥ 0`, so `PosSMulMono` is the right extra assumption.
- `isGE_of_mean_zero_bias`: `∑ wᵢ(b + eᵢ) = (∑ wᵢ) b + ∑ wᵢ eᵢ = b`, which is correct.
- `bias_amplified` combines `isGE_sub` and `le_of_isGE`; both `hA` and `hpos` are needed.
- Citations are correct: GSW (2019, AER 109(1)); Farhi–Werning (2019, AER 109(11)); Gabaix (2020, AER 110(8)), where the `mʰ` horizon discounting is described correctly; Angeletos–Lian (2018, AER 108(9)). The level-`(k+1)` indexing matches the convention that level-0 beliefs are the steady state.
