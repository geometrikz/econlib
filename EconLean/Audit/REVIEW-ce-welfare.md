# Review: consumption-equivalent welfare across fields (Bridges/Welfare/ConsumptionEquivalent)

Disposition: three context-isolated adversarial rounds; no statement WRONG. Round 1 (pass with nits): reworded the frame-dependent claim (no CE bounds are proved without a utility) and labelled the P* link as the standard special case of Bernheim–Rangel; added isCE_logUtility and isCE_crraUtility for the actual utility sums; required positive consumption in crraUtility_scale (0^k junk); added strictMonoOn_crra (k·w0 > 0); scope notes (finite horizon, Alvarez–Jermann total cost only). Round 2 (pass with nits): isCE_comp_iff now assumes injectivity only on the relevant utility values (Set.InjOn), so log of positive utilities is covered; corrected the EV sentence to a sufficient condition. Round 3 (pass with nits): all 17 theorems and both definition pins match the frozen file; header wording on "ordinal" fixed.

Reverifiers: #print axioms standard only (19 frozen); leanchecker exit 0; nanoda clean (17572 decls). Blueprint sec:ce_welfare builds, 0 undefined references, 19 \lean names checked. Full build 8542 jobs, warning-free.

## Round 1
# Referee report: `Bridges/Welfare/ConsumptionEquivalent.lean` (bridge B10)

**Verdict: PASS WITH NITS.** Every statement is true, non-vacuous and correctly quantified.
No junk value makes a theorem trivial or wrong. The CE definition is the standard Lucas (1987)
object. The remaining problems are header claims that no theorem backs, missing glue lemmas,
and one junk-value gap in the CRRA lemma. `Frozen.lean` matches the module statement for
statement.

## What checks out
- **`IsCE w v l := -1 < l ∧ w l = v`**, with `w l` = U((1+l)·c^sq) and `v` = U(alternative).
  This is Lucas's λ: U((1+λ)c^fluct) = U(c^smooth). It is also Alvarez–Jermann's (2004) *total*
  cost, U((1+λ)C) = U(EC). The status quo is scaled to reach the alternative's utility, so
  "equivalent (not compensating) variation" is the right label (MWG 3.I: u(status quo + EV) = u¹).
- `isCE_unique`, `exists_isCE` (a > -1 and a ≤ b keep [a,b] inside the domain), `isCE_nonneg_iff`
  and `isCE_pos_iff` (0 ∈ Ioi(-1)) are correct. `isCE_comp_iff` is correct: it needs only that `f`
  is injective.
- `pareto_iff_ce` is correct, including when ι is empty (both sides are false).
- `welfare_criteria_disagree` is satisfiable and says what the header claims. A witness is
  w_i = id, v = (1, -1/2), F_0 = t/4, F_1 = id: utility sum 1/2 > 0, transformed sum -1/4 < 0,
  CE sum 1/2 > 0, not Pareto. In the F-representation, the CE sum and the utilitarian sum have
  opposite signs, which supports "different criteria".
- `logUtility_scale` is correct (log_mul needs c_t ≠ 0 and 1+l ≠ 0, both supplied). So are
  `strictMonoOn_log` and `isCE_log`: exp(·) > 0 gives λ > -1, and hw at l = 0 gives w 0 = w0.
- `isCE_crra` is correct. `0 < v / w0` rules out w0 = 0 (since v/0 = 0 in Lean) and makes
  (v/w0)^{1/k} > 0. This gives λ > -1 and ((v/w0)^{1/k})^k · w0 = v.
- `pstar_iff_ce` and `pstar_status_quo_iff` follow from `pstar_iff_of_utility` plus strict
  monotonicity on Ioi(-1) (both μ and l lie there). `Rich` together with `hC` is consistent
  (take G = Finset X), so the statements are not vacuous.
- **Frozen.lean**: all 14 theorem statements match the module token for token (checked by script).
  Both definitions are pinned by `Iff.rfl`. No statement is missing or weakened.

## Findings

1. **should-fix: the header's "Bernheim–Rangel bounds" claim has no theorem behind it.** The
   Scope paragraph says that with frame-dependent choices "only the Bernheim–Rangel bounds
   survive (`frame_ambiguity`)". But `frame_ambiguity` is a statement about P* on two points. It
   says nothing about CE bounds, and this module proves nothing about CE in a behavioral
   (frame-dependent) setting. BR 2009 §V does define interval-valued compensating-variation
   measures. Fix: either prove a bounds theorem or reword the sentence. A bounds theorem would
   say that if `s` is P*-monotone and choices are frame-dependent, there exist λ⁻ ≤ λ⁺ with
   μ < λ⁻ → y P* s μ and μ > λ⁺ → s μ P* y, and that a frame reversal makes λ⁻ < λ⁺ possible.
   The reworded sentence could be: "for frame-dependent data this file proves nothing;
   `frame_ambiguity` shows P* is incomplete there."

2. **should-fix: the "behavioral ↔ macro" bridge is stated only in the degenerate case.**
   `pstar_iff_ce` assumes `hC`: choice is frame-independent u-maximization. Under that
   assumption, P* is the standard strict preference (`pstar_iff_of_utility`), so the theorem is
   standard revealed-preference welfare with a different name. Fix: rename the header bullet to
   "the standard (frame-independent) special case of Bernheim–Rangel", or add finding 1's
   theorem so that some behavioral content is actually linked.

3. **should-fix: the log and CRRA lemmas are never joined into a CE theorem for the utility
   function itself.** `logUtility_scale` and `isCE_log` share no hypothesis, and neither do
   `crraUtility_scale` and `isCE_crra`. The user has to instantiate `w l := ∑ β t * log ((1+l) * c t)`
   by hand and check B = ∑ β > 0. Fix: add two lemmas.
   - `isCE_logUtility (hβ : 0 < ∑ t, β t) (hc : ∀ t, 0 < c t) : IsCE (fun l => ∑ t, β t * log ((1+l) * c t)) v (exp ((v - ∑ t, β t * log (c t)) / ∑ t, β t) - 1)`
   - the analogous `isCE_crraUtility`.

4. **should-fix: CRRA junk value at zero consumption.** `crraUtility_scale` assumes only
   `0 ≤ c t`. For k = 1-γ < 0 (γ > 1, the empirically relevant case), Lean sets 0^k = 0, so a
   zero-consumption period contributes 0 instead of -∞. The identity still holds, but it certifies
   a junk "utility". Fix: assume `0 < c t` (as the log lemma does) or require `0 < k`.

5. **should-fix: no monotonicity lemma for CRRA.** `strictMonoOn_log` has no CRRA counterpart,
   so `isCE_pos_iff` and `pstar_iff_ce` cannot be applied to power utility. Monotonicity needs
   k · w0 > 0. (With w0 > 0 and k < 0, `w` is decreasing; `isCE_crra` still holds, but the sign
   results flip.) Fix: add `strictMonoOn_crra (h : 0 < k * w0) (hw : …) : StrictMonoOn w (Ioi (-1))`.

6. **nit: the Lucas and Alvarez–Jermann citations overstate the coverage.** Lucas (1987) uses an
   infinite horizon with expected utility, E ∑ β^t u(c_t). Here the sums run over `Fin T`: that
   is a finite horizon, or finite states with probabilities folded into β. Nothing here formalizes
   Alvarez–Jermann's signature object, the *marginal* cost λ'(0) with
   U((1+λ(α))C) = U((1-α)C + αEC). Fix: say "finite horizon / finite states" in the header and
   cite Alvarez–Jermann only for the total-cost definition.

7. **nit: the EV label needs one more sentence.** MWG's EV is a money measure at status-quo
   prices. The proportional quantity scaling λ equals EV / wealth only under homothetic
   preferences and fixed prices. Fix: write "a proportional, quantity-based analogue of EV
   (status-quo-based); the compensating counterpart scales the alternative". Optionally define
   `IsCV w' u0 l := -1 < l ∧ w' l = u0` to make the contrast explicit.

8. **nit: `isCE_comp_iff` asks for more than it needs.** It requires `StrictMono f` on all of ℝ,
   so it cannot be used with f = log, which is junk on ℝ≤0 (for example, to relate CRRA to log).
   Fix: assume `Function.Injective f`, or `StrictMonoOn f (range w ∪ {v})`.

9. **nit: the counterexample docstring has details the statement does not pin.** The docstring of
   `welfare_criteria_disagree` gives specific values ("CE gains 1 and -1/2", "t ↦ t/4"), but the
   statement is purely existential. The conjunct `∀ i, IsCE (F i ∘ w i) …` is already implied by
   `isCE_comp_iff`. Fix: either state "the CE gains are exactly (1, -1/2)" in the theorem, or drop
   the numbers from the docstring.

10. **nit: `pareto_iff_ce` silently assumes every agent's CE exists** (`h : ∀ i, IsCE …`). With
    bounded CRRA utility (γ > 1), some alternatives have no CE, and then the theorem says nothing.
    Fix: mention this in the docstring, or add a version that assumes continuity, strict
    monotonicity and unboundedness, and derives `h` from `exists_isCE`.

11. **nit: the context file may not compile.** `ChoiceWelfare-context.lean` imports
    `Mathlib.Basic.Real.Basic`, which is presumably `Mathlib.Data.Real.Basic`, and uses
    `Set.mem_ofPred_eq`, which is presumably `Set.mem_setOf_eq`. If this is the real dependency,
    it may fail to build. Fix: check against the library's source and correct both if needed.

12. **nit: `Frozen.lean` points to a review record that is not in the bundle.** Its header cites
    `Audit/REVIEW-ce-welfare.md`, which the bundle does not contain. It also says the file "stops
    compiling if a library statement is ever weakened", which is true only when hypotheses are
    strengthened or conclusions changed. Fix: point the header at this report, and say "changed"
    instead of "weakened".

## Round 2
# Referee report, round 2: `Bridges/Welfare/ConsumptionEquivalent.lean` (bridge B10)

**Verdict: PASS WITH NITS.** All 17 theorems are true, non-vacuous and correctly quantified. None
is made trivial by a junk value. The four new theorems are mathematically right. Round-1 findings
1–7 and 10 are resolved. One round-1 fix (8) does not do what it was meant to do, and two nits
remain. Nothing blocks.

## New theorems: checked
- `strictMonoOn_crra`: **k·w0 > 0 is the right condition.** For 1+l > 0, (1+l)^k strictly
  increases in l if k > 0 and strictly decreases if k < 0. So (1+l)^k·w0 strictly increases iff
  sign(k) = sign(w0) ≠ 0, which is k·w0 > 0. Under CRRA, a_t = β_t/(1-γ) with β_t > 0, so
  w0 = ∑ a_t c_t^k has the sign of k and the hypothesis holds automatically, as the docstring says.
  k = 0 is correctly excluded.
- `crraUtility_scale` / `isCE_crraUtility`: **the formula is right.** ((1+l)c)^k = (1+l)^k c^k
  for positive bases (`mul_rpow`), so w l = (1+l)^k·S with S = ∑ a_t c_t^k. `hv : 0 < v/S` forces
  S ≠ 0 (in Lean v/0 = 0) and gives (v/S)^{1/k} > 0, so λ > -1 and ((v/S)^{1/k})^k·S = v.
  With CRRA γ > 1 (S < 0), it covers exactly the attainable v < 0. Positive consumption now
  removes the 0^k = 0 junk value (round-1 #4 resolved).
- `isCE_logUtility`: right. At l > -1 the sum equals W0 + B·log(1+l) (`logUtility_scale`), and
  B·log(exp((v-W0)/B)) = v - W0. Arbitrary signs of β_t are harmless. For both families the `hw`
  hypothesis of `strictMonoOn_log` / `strictMonoOn_crra` is exactly the `*_scale` lemma, so the
  sign results (`isCE_pos_iff`, `pareto_iff_ce`, `pstar_iff_ce`) now apply to log and power
  utility (round-1 #3 and #5 resolved).
- `isCE_comp_iff` with `Function.Injective f` is true: f(w l) = f v ↔ w l = v.
- Unchanged theorems: same verdict as round 1 (`isCE_unique`, `exists_isCE`, the sign lemmas,
  `pareto_iff_ce`, `pstar_*`). The witness w_i(l) = l, v = (1, -1/2), F_0 = t/4, F_1 = id still
  satisfies `welfare_criteria_disagree`.
- **Frozen.lean**: a script compared all 17 theorem statements with the module after normalizing
  whitespace. They are identical and none is missing. Both definitions are pinned by `Iff.rfl`.
  Each frozen proof applies the library theorem directly, so any change to a hypothesis or
  conclusion breaks it.

## Round-1 findings: status
1 resolved (Scope now says no CE bounds are proved for frame-dependent data). 2 resolved
("standard special case" in the header and in the docstring of `pstar_iff_ce`). 3, 4, 5 resolved.
6 resolved (finite horizon stated; the Alvarez–Jermann marginal cost is disclaimed). 7 resolved,
with wording nit 3 below. 8 **not effectively resolved** (finding 1). 9 partly resolved: the
numbers are now marked "for example" (acceptable). 10 resolved (the existence caveat is in the
header). 11 not applicable (the dependency builds). 12 partly resolved (finding 2).

## Findings

1. **should-fix: `isCE_comp_iff` still does not cover `log`, which was the point of round-1 #8.**
   `Real.log` is not injective on ℝ: log(-1) = log 1 = 0 = log 0. So the move from global
   `StrictMono` to global `Injective` gains nothing for the motivating case (and round-1's own
   suggestion was wrong on this point). The header also calls injective invariance "ordinal".
   A decreasing f leaves λ unchanged, but f∘w then represents the *reversed* preference, so
   `isCE_pos_iff` no longer applies to it. Fix: localize the hypothesis to the values that
   matter, e.g.
   `theorem isCE_comp_iff {f : ℝ → ℝ} (hf : Set.InjOn f (insert v (w '' Ioi (-1)))) : IsCE (f ∘ w) (f v) l ↔ IsCE w v l`
   (it is still a two-line proof, since `IsCE` already gives -1 < l). Then f = log works whenever
   the utilities are positive. Change the header to "unchanged by any transformation injective on
   the relevant utility values (in particular any strictly increasing one)", and keep "ordinal"
   for the increasing case. Update Frozen.lean in the same commit.

2. **nit: Frozen.lean still cites a review record that is not in the bundle.** Its header points
   to `Audit/REVIEW-ce-welfare.md`. Fix: make sure that file exists in the library and holds this
   report and the round-1 report, or cite the actual path. ("weakened" → "changed" is done.)

3. **nit: the EV sentence in Scope claims more than it can.** "coincides with money-metric EV
   only under homothetic preferences" states a necessary condition, and it compares a fraction
   with a money amount. The correct statement is sufficient only: λ·m0 = EV(p0, ·) when
   preferences are homothetic and the status-quo bundle is optimal at status-quo prices p0 and
   wealth m0 (then e(p0, u((1+λ)x0)) = (1+λ)m0). Fix: "λ times status-quo wealth equals EV when
   preferences are homothetic and the status quo is an optimal bundle at status-quo prices".

4. **nit: a redundant conjunct and a docstring mismatch in `welfare_criteria_disagree`.**
   `∀ i, IsCE (F i ∘ w i) (F i (v i)) (l i)` follows from the third conjunct by `isCE_comp_iff`,
   so it adds no content. The docstring says only agent 0 is transformed, but the statement lets
   both F i vary. Either is fine. Optionally add `F 1 = id` to match the prose, or drop "of agent 0".

## Round 3
# Referee report, round 3: `Bridges/Welfare/ConsumptionEquivalent.lean` (bridge B10)

**Verdict: PASS WITH NITS.** All 17 theorems are true, non-vacuous and correctly quantified, and
none is made trivial by a junk value. The round-2 should-fix (finding 1) is resolved, as are
round-2 nits 3 and 4. Three cosmetic nits remain. Nothing blocks.

## Checks
- **`isCE_comp_iff` (new hypothesis `Set.InjOn f (insert v (w '' Ioi (-1)))`)**: true.
  (→) is immediate. (←) `IsCE` gives -1 < l, so w l ∈ w '' Ioi (-1) and v is in the set too;
  InjOn turns f (w l) = f v into w l = v. The hypothesis does not depend on l, so the statement
  holds for every l. The set contains both points it needs and no more than the canonical
  "injective on the attainable utilities plus the target". It now covers f = log whenever v > 0
  and w > 0 on λ > -1, which global `Injective` could not (log(-1) = log 1). Not vacuous:
  f = id satisfies it.
- **EV sentence in Scope**: now correct and sufficient-only. Under homothetic preferences the
  upper contour sets satisfy {x ≽ t·x0} = t·{x ≽ x0}, so e(p0, u((1+λ)x0)) = (1+λ)·e(p0, u(x0)),
  and e(p0, u(x0)) = p0·x0 when x0 is optimal at p0. So EV(p0) = λ·p0·x0. "Status-quo
  expenditure" (rather than wealth) avoids needing local nonsatiation. Round-2 nit 3 is resolved.
- **`welfare_criteria_disagree`**: the docstring now says the transformed-CE conjunct is an
  instance of `isCE_comp_iff`, and it describes the witness (F 1 = id). The witness
  w_i(l) = l, v = l = (1, -1/2), F_0 = t/4, F_1 = id gives a utility-sum gain of 1/2 > 0, a
  transformed sum of 1/4 - 1/2 < 0, a CE sum of 1/2 > 0, and no Pareto improvement. Round-2 nit 4
  is resolved (see nit 2 below).
- **Unchanged theorems** (diffed against out2: only the header, `isCE_comp_iff` and its docstring,
  and the `welfare_criteria_disagree` docstring changed). The round-2 verdicts stand for
  `isCE_unique`, `exists_isCE`, the sign lemmas, `pareto_iff_ce`, the log and CRRA lemmas, and
  `pstar_*`. `pstar_iff_ce` checked again against `pstar_iff_of_utility` in the context file:
  P* y (s μ) ↔ u(s μ) < u(s l) ↔ μ < l by strict monotonicity on Ioi (-1). Correct.
- **Frozen.lean**: a script compared every theorem statement after stripping comments and
  normalizing whitespace. All 17 public theorems match the module exactly, none is missing, and
  `frozen_cew_isCE_comp_iff` carries the new InjOn hypothesis. Both definitions are pinned by
  `Iff.rfl`, and the pinned bodies match `IsCE` and `ParetoImproves`. Each frozen proof applies
  the library theorem directly.

## Round-2 findings: status
1 resolved. 2 **open** (nit 1 below). 3 resolved. 4 resolved in the docstring only (nit 2).

## Findings
1. **nit (carried over from round 2, #2): the review record that Frozen.lean cites cannot be checked.**
   Its header still points to `Audit/REVIEW-ce-welfare.md`, and that file is not in the bundle.
   Fix: commit the three round reports at that path, or cite where they actually are.
2. **nit: the docstring describes more than the statement proves.** The docstring of
   `welfare_criteria_disagree` says the witness leaves "agent 1's left unchanged" and uses
   `t ↦ t/4`. The statement only requires each F i to be strictly monotone, which is weaker. The
   theorem is still true and meaningful. Fix (optional): add the conjunct `F 1 = id`, so the
   statement says that a transform of one agent's utility alone flips the sign. Or say "for
   example" around the witness, as is already done for the CE values.
3. **nit: the header uses "ordinal" too broadly.** Header line 21 says "the CE is ordinal:
   unchanged by any transformation ... injective". A transformation that is injective but
   decreasing leaves λ unchanged, yet it reverses the preference, so "ordinal" (invariant to
   transformations that preserve the preference) fits only the increasing case. The theorem
   docstring already makes this distinction. Fix: "the CE is invariant under any transformation
   injective on the relevant values, and ordinal in particular (invariant under strictly
   increasing ones)".

No vacuous or contradictory hypotheses, wrong quantifiers, junk-value artifacts or
material overclaims found.
