# Review: Ramsey versus Mirrlees (Bridges/PublicFinance/RamseyMirrlees)

Disposition: three context-isolated adversarial rounds. Round 1 FAILED (no statement false, but the strict-gap theorem was weaker than claimed and the Ramsey/Mirrlees comparison tautological). Fixes: mirrlees_gt_ramsey made uniform (one schedule-implemented feasible allocation beats every feasible no-lump-sum Ramsey allocation by g²/2); linear_lumpSum shows the gap comes from banning lump-sum taxes; taxation_principle_schedule (IC + strictly increasing utility + punishment ⇒ schedule-implementable) and isIC_of_schedule; ramsey_value_le compares suprema; ramsey_welfare_eq gives the Harberger excess burden. Round 2 (pass with nits): added punishment_of_schedule (necessity), ramsey_implemented, ramsey_feasible_iff, ramsey_exists (feasible iff g ≤ 1/4), documented vacuity for g > 1/4, renamed ramsey_mem_mirrlees, citations. Round 3 (pass with nits): all 19 theorems and 6 definitions match the frozen file; docstring nits applied (Ramsey-style/Sheshinski attribution, informal finite-type corollary marked).

Reverifiers: #print axioms standard only (20 frozen); leanchecker exit 0; nanoda clean (8190 decls). Blueprint sec:ramsey_mirrlees builds, 0 undefined references, 25 \lean names checked. Full build 8588 jobs, warning-free.

## Round 1
# Referee report: RamseyMirrlees.lean (bridge B7) and Frozen.lean

**Verdict: FAIL** (one blocking finding, on a frozen headline statement; everything else is should-fix or nit).
No statement is false. The problem is that the headline strict-gap theorem is weaker than its docstring and header say,
and the freeze would lock in the weak form.

## What checks out
- `ImplementedBy` / `IsIC` are the standard forms: weak inequalities, a single-valued allocation, ties broken for the planner. No IR constraint, which is right for compulsory taxation.
- `menuOf T = {c ≤ y − T y}` has free disposal. `linearMenu_eq` is right: y − (τy − L) = (1−τ)y + L.
- The example is not vacuous. `ImplementedBy util (linearMenu τ 0)` holds for every τ, because (1−τ)y − y²/2 is strictly concave with maximiser y = 1−τ. The unique outcome is ((1−τ)², 1−τ), so `ramsey_allocation` is right (both the existence and the uniqueness direction).
- Feasibility under that outcome is g ≤ τ(1−τ). So the feasible Ramsey set is nonempty exactly when g ≤ 1/4, and with g > 0 it forces τ ∈ (0,1). The hypotheses are satisfiable, for example g = 1/8 and τ = 1/2.
- Excess burden: U_Ramsey = (1−τ)²/2 = 1/2 − R − τ²/2, where R = τ(1−τ) is the revenue actually raised. Labour supply is y = 1−τ, so dy/dτ = −1 and the Harberger triangle is ½·τ·Δy = τ²/2. So the τ²/2 figure is right. `ramsey_welfare_le` holds because g ≤ R.
- `lumpSum_implemented`: with T ≡ g the outcome is y = 1, c = 1−g, U = 1/2−g. This is correct for every g.
- Frozen.lean covers all 9 public theorems verbatim (I diffed them against the module and against `src/`). `frozen_rm_defs` pins all 6 definitions (IsIC, ImplementedBy, menuOf, linearMenu, util, Feasible) by `Iff.rfl`/`rfl`.

## Findings

1. **[blocking] `mirrlees_gt_ramsey` does not mention a Mirrlees mechanism, and its quantifier order is pointwise.**
   With Θ = Unit, `IsIC (fun _ => util) b` holds for every b. So the conclusion only says "some feasible b beats a", which means "the Ramsey allocation is not first-best". The docstring says the witness is implementable by a tax schedule, but the statement does not. Also, b is chosen after τ and a. That is weaker than "the Mirrlees optimum strictly exceeds the Ramsey optimum": a pointwise strict gap is compatible with the two suprema being equal.
   *Fix:* state it uniformly, with the schedule-implementability inside the statement, and refreeze:
   `∃ T b, ImplementedBy (fun _ => util) (menuOf T) b ∧ Feasible g (b ()) ∧ ∀ τ a, ImplementedBy … (linearMenu τ 0) a → Feasible g (a ()) → util (a ()) ≤ util (b ()) − g^2/2`.
   The g²/2 bound follows because τ > 0 and 1−τ ≤ 1 give τ ≥ τ(1−τ) ≥ g, so τ²/2 ≥ g²/2. This gives a uniform strict gap between the optima. Keep the IsIC conjunct if you like, but schedule-implementability is the claim that matters.

2. **[should-fix] The header says the strict gap is against "every feasible Ramsey allocation", but the example uses a different Ramsey set from the abstract section.**
   The abstract Ramsey set is `∃ τ L` and allows a lump-sum L of either sign. The example fixes L = 0. With L allowed, `linearMenu 0 (−g)` implements the first best (1−g, 1), so in this economy the Ramsey and Mirrlees optima coincide. The whole gap comes from banning L < 0.
   *Fix:* add a lemma that `linearMenu 0 (−g)` implements `(1−g,1)`. Rename or redocument the example as "Ramsey without lump-sum taxes (L = 0)". Say in the header that the restriction is the classical ad hoc exclusion of lump-sum taxes, which Mirrlees (1971) justifies by heterogeneity and private information. With one type nothing justifies it, which is why the gap is "purely instrumental". That phrase is accurate only with this caveat.

3. **[should-fix] Header overclaim: "the Mirrlees planner, choosing among all menus, chooses among exactly the IC allocations."**
   `taxation_principle` is proved for arbitrary `M : Set X`, where M = range a works and the result is trivial. The Mirrlees planner chooses `menuOf T`. These menus are downward-closed in c, with a single real-valued T per y, and the module only proves `{∃ T, ImplementedBy (menuOf T)} ⊆ IC`. The reverse inclusion fails without assumptions on U. Example: Θ = Unit, U(c,y) = −c, a = (0,0). Then a is IC, but every `menuOf T` contains (c,0) for arbitrarily negative c, so nothing implements a. The classical taxation principle (Hammond 1979; Rochet 1985; Guesnerie 1995) is the schedule version. It needs U increasing in c, and it needs a punishing T(y) off the range, for instance U → −∞ as c → −∞, plus the condition that IC with monotone U forces equal c at equal y.
   *Fix:* either prove `IsIC U a → ∃ T, ImplementedBy U (menuOf T) a` under those hypotheses, or weaken the header to "abstract menus" and say the schedule version is only an inclusion here.

4. **[should-fix] `mirrlees_ge_ramsey` is a tautology dressed up as an optimum comparison.**
   Its witness is a' = a, and W a ≤ W a holds by reflexivity. The theorem amounts to `isIC_of_linear` plus `a ∈ F`, and the hypotheses on W and F do no work. It also concludes only IsIC, not schedule-implementability.
   *Fix:* either drop it or restate it as an inequality between optima, e.g. `sSup (W '' (Ramsey ∩ F)) ≤ sSup (W '' (Mirrlees ∩ F))` for BddAbove sets, with Mirrlees := `{a | ∃ T, ImplementedBy U (menuOf T) a}`. At minimum, conclude `∃ T, ImplementedBy U (menuOf T) a'` and document the theorem honestly as a set inclusion.

5. **[nit] `ramsey_welfare_le` uses ≤ where an equality is available.**
   With R = τ(1−τ), util = 1/2 − R − τ²/2 exactly. That equality is the excess-burden statement: a lump-sum tax raising the same R would give 1/2 − R. The ≤ in terms of g mixes the excess burden with revenue that is raised and then thrown away (free disposal in `Feasible`). *Fix:* add the equality version and call that the Harberger triangle.

6. **[nit] Nothing requires income to be non-negative.**
   For τ > 1 the "Ramsey allocation" has y = 1−τ < 0 and c > 0. The feasible g > 0 cases have τ ∈ (0,1), so no result is affected. *Fix:* mention this in the scope paragraph, or restrict to y ≥ 0.

7. **[nit] Citations.**
   Ramsey (1927) and Mirrlees (1971) appear by name only, with no years. Rochet (1985) is not cited for the taxation principle; it should sit next to Hammond (1979) and Guesnerie (1995). "Zero capital taxes under Ramsey (Chamley–Judd)" should note the Straub–Werning (2020) qualification. The "positive savings wedge under Mirrlees" claim is the Golosov–Kocherlakota–Tsyvinski (2003) inverse-Euler result, so cite it alongside Kocherlakota (2010).

8. **[nit] Frozen.lean.** It is complete and faithful today. Once findings 1–4 change the statements, refreeze them. Also add a pin for any new Ramsey/Mirrlees set definitions, if you introduce named sets for finding 4.

## Round 2
# Referee report, round 2: RamseyMirrlees.lean (bridge B7) and Frozen.lean

**Verdict: PASS WITH NITS.** Every public statement is true and means what its name says. The round-1 blocking finding is resolved.
What remains is one header overclaim, a missing non-vacuity witness in the example, and some small cleanups. All of these are
documentation fixes or new lemmas, and none needs a frozen statement to change.

## Round-1 findings
1. **Uniform gap (was blocking): resolved.** `mirrlees_gt_ramsey` now has the form ∃ T b, then `ImplementedBy (menuOf T) b`, then
   Feasible, then ∀ τ a with util a + g²/2 ≤ util b. The witness T ≡ g, b = (1−g, 1) works. A feasible Ramsey allocation with g > 0 forces
   τ(1−τ) ≥ g > 0, so τ ∈ (0,1) and τ ≥ τ(1−τ) ≥ g. Then util a = 1/2 − τ(1−τ) − τ²/2 ≤ 1/2 − g − g²/2. The bound g²/2 is honest
   ("at least"). The true gap is τ*²/2, where τ* = (1−√(1−4g))/2 is the smaller root.
2. **Lump-sum caveat: resolved.** `linear_lumpSum` is correct: with τ = 0 and L = −g the optimum is y = 1 and c = 1−g. The header and the scope paragraph
   now say the gap comes entirely from banning lump-sum taxes, and that a single type has no information problem.
3. **Schedule taxation principle: mostly resolved, but see new finding 1.** `isIC_of_schedule` and `taxation_principle_schedule`
   were added. I checked the construction in src: T(y) = y − cons(y), using the type's consumption on the range and the punishing
   consumption off it. It is correct.
4. **`mirrlees_ge_ramsey`: partly resolved.** It now concludes schedule-implementability, and the real comparison of optima is
   `ramsey_value_le`. The theorem itself still restates `hF`. See nit 4.
5. **Excess-burden equality: resolved.** `ramsey_welfare_eq` gives 1/2 − R − τ²/2 with R = τ(1−τ), which is the revenue raised at y = 1−τ.
   The Harberger triangle ½·τ·Δy = τ²/2 is correct for dy/dτ = −1.
6. **Negative incomes: resolved.** The scope paragraph now documents them.
7. **Citations: mostly resolved.** Ramsey 1927, Mirrlees 1971, Hammond 1979, Rochet 1985, Guesnerie 1995, GKT 2003 and Straub–Werning 2020
   are all present. See nit 5.
8. **Frozen: resolved.** I checked mechanically that all 15 public theorems in the module have `frozen_rm_*` copies whose statements are
   identical after normalizing whitespace. The module's statements are also identical to those in the proved `src/` version, which contains no sorry or axiom.
   `frozen_rm_defs` pins all 6 definitions (IsIC, ImplementedBy, menuOf, linearMenu, util, Feasible) by `Iff.rfl`/`rfl`.

## Hypothesis audit
- **`hpun` in `taxation_principle_schedule` is reasonable, satisfiable and in fact necessary.**
  - Necessary: if `menuOf T` implements a, then cb := y − T y satisfies U θ (cb, y) ≤ U θ (a θ) for every θ, because (cb, y) is in the menu.
  - Sufficient: under `hmono` + IC, the theorem shows hpun is sufficient. So the theorem is an exact characterization. This is the formal counterpart of the
    classical requirement that the planner can punish any income outside the range: either T may take the value +∞, or U → −∞ as c → −∞ (Hammond 1979; Guesnerie 1995, ch. 2).
  - Satisfiable: it holds in the example (util is unbounded below in c, and Θ = Unit). It holds in general when Θ is finite and each
    U θ (·, y) is unbounded below.
  - Must be uniform: a single cb for all θ is needed, because T(y) is one number per y.
- **`hmono`** (StrictMono in c) is the standard more-is-better assumption. Strictness is used only to force equal consumption at equal income
  (`cons_eq_of_income_eq`, which is correct).
- **`hne`/`hB` in `ramsey_value_le` are appropriate and needed** because of Mathlib's junk value sSup ∅ = 0.
  - Without hne, an empty Ramsey set gives LHS = 0, which can exceed a negative RHS.
  - Without hB, an unbounded Mirrlees image has sSup = 0.
  - Both hold in the example with F = {a | Feasible g (a ())}. Mirrlees welfare is at most y − g − y²/2 ≤ 1/2 − g. A feasible Ramsey allocation exists via L = −g
    for any g, or via L = 0 when g ≤ 1/4.
- **IC and `ImplementedBy`** use weak inequalities, ties go to the planner, and there is no participation constraint. That is right for compulsory taxation.
  `menuOf` has free disposal, so Feasible means "c + g ≤ y" and wasted revenue is allowed. This is harmless.

## Findings

1. **[should-fix] Header overclaim, lines 26–27: "So the Mirrlees planner, choosing among tax schedules, chooses among exactly the IC
   allocations."**
   - This is false without `hpun`, and `hpun` is a condition on the allocation, not on preferences.
   - Counterexample: Θ = Unit, U(c, y) = arctan c + y, a = (0, 0). The allocation a is IC (trivially), and U is strictly increasing in c. But every `menuOf T` contains some
     (c, 1), and U(c, 1) > 1 − π/2 > 0 = U(a). So no schedule implements a.
   - *Fix:* say "exactly the IC allocations that admit punishments (`hpun`, which is also necessary)".
   - Better: add a corollary with a primitive hypothesis, for example `[Finite Θ]` and `∀ θ y, ¬ BddBelow (range fun c => U θ (c, y))`
     ⇒ (IC ↔ ∃ T, ImplementedBy U (menuOf T) a). Also state the necessity direction, (∃ T, ImplementedBy …) → hpun, so the iff is
     visible in the library.
2. **[should-fix] The example never proves that a Ramsey allocation exists.**
   - `ramsey_allocation` proves only the uniqueness direction: (h → a () = …).
   - `ramsey_welfare_eq`, `ramsey_welfare_le` and the ∀-part of `mirrlees_gt_ramsey` all quantify over allocations that `linearMenu τ 0` implements. The
     library never exhibits one, so as certified these results could all be vacuous. (Round 1 stated "both directions", but the statement never had the existence direction.)
   - Separately, for g > 1/4 there is no feasible no-lump-sum Ramsey allocation, because the Laffer peak of τ(1−τ) is 1/4. In that range
     `mirrlees_gt_ramsey` holds vacuously, yet the docstring presents it as a strict gap for every g > 0.
   - *Fix:* add `ramsey_implemented (τ) : ImplementedBy (fun _ => util) (linearMenu τ 0) (fun _ => ((1-τ)^2, 1-τ))`.
     Also add `ramsey_feasible_iff : Feasible g ((1-τ)^2, 1-τ) ↔ g ≤ τ*(1-τ)`.
     Then either add `g ≤ 1/4` plus a nonemptiness conjunct (∃ τ a, implemented ∧ feasible) to the gap theorem, or document that it is vacuous for g > 1/4.
     Freeze the new lemmas.
3. **[nit] The docstring of `ramsey_welfare_le` says "raising revenue g".** The hypothesis only says revenue is at least g; the rest is disposed. Reword it.
4. **[nit] `mirrlees_ge_ramsey` is still a membership restatement.** Its first conjunct `a ∈ F` repeats `hF`, and the name promises a welfare
   inequality. *Fix:* rename it, for example `ramsey_feasible_mem_mirrlees`, or drop it in favour of `ramsey_subset_mirrlees` and `ramsey_value_le`.
   Renaming means refreezing.
5. **[nit] Citations.** Lucas–Stokey, Chamley–Judd and Harberger appear without years: Lucas–Stokey 1983, Chamley 1986, Judd 1985, Harberger 1964.
   The `InverseEuler` reference could also cite Kocherlakota 2010 (book), as suggested in round 1.
6. **[nit] Optional: the example could state the Mirrlees optimum.** b is the first best. Adding `∀ x, Feasible g x → util x ≤ 1/2 − g` would make
   `mirrlees_gt_ramsey` read directly as "Mirrlees optimum − Ramsey optimum ≥ g²/2". It is implicit today.
7. **[nit] Frozen.lean header** points to `Audit/REVIEW-ramsey-mirrlees.md`. Make sure this round's report is what gets copied there.

## Round 3
# Referee report, round 3: RamseyMirrlees.lean (bridge B7) and Frozen.lean

**Verdict: PASS WITH NITS.** Every public statement is true, non-vacuous where it matters, and says what its name and docstring say.
Both round-2 should-fix findings are resolved. What remains are optional strengthenings and housekeeping. No frozen statement needs to change.

## Round-2 findings
1. **Header overclaim (should-fix): resolved.** Lines 26–31 now say "IC allocations that satisfy the punishment condition".
   `punishment_of_schedule` is correct: take cb = y − T y, so (cb, y) ∈ menuOf T, and optimality gives the bound for every θ, with no hmono needed.
   Under hmono, `taxation_principle_schedule` and `punishment_of_schedule` together give the exact characterization.
   It is not packaged as one iff, and the finite-types example is not formalized (see nit 1).
2. **Missing existence and vacuity (should-fix): resolved.** I checked each new lemma by hand.
   - `ramsey_implemented`: on c ≤ (1−τ)y, utility (1−τ)y − y²/2 is maximized at y = 1−τ. This holds for every τ, since incomes may be negative.
   - `ramsey_feasible_iff`: (1−τ)² + g ≤ 1−τ ⇔ g ≤ τ(1−τ).
   - `ramsey_exists`: max τ(1−τ) = 1/4. Both directions follow from the previous lemma together with `ramsey_allocation`.
   - The vacuity for g > 1/4 is documented in the header (line 51) and in the docstring of `mirrlees_gt_ramsey`.
3. **"raising revenue g" (nit): resolved.** It now reads "at least `g`".
4. **`mirrlees_ge_ramsey` name (nit): resolved** by the rename to `ramsey_mem_mirrlees`. It is still a restatement (see nit 3).
5. **Citations (nit): resolved.** Lucas–Stokey 1983, Chamley 1986, Judd 1985 and Harberger 1964 are added. Kocherlakota 2010 is still absent, which is optional.
6. **Mirrlees optimum (optional nit): not done.** It is acceptable: the existence of b already implies that the Mirrlees optimum strictly exceeds the Ramsey supremum.
7. **Frozen header path (nit): open.** See nit 4.

## Re-verification
- **Frozen:** I compared statements mechanically after normalizing whitespace.
  - All 19 public theorems in the module have `frozen_rm_*` copies with identical statements.
  - The module's statements are also identical to those in the proved `src/RamseyMirrlees.lean`, which contains 0 sorry and no axiom, admit or native_decide.
  - `frozen_rm_defs` pins all 6 definitions by `Iff.rfl`/`rfl`.
  - The header block is identical between out3 and src.
- **Example arithmetic:**
  - (1−τ)²/2 = 1/2 − τ(1−τ) − τ²/2. ✓
  - Feasibility gives τ(1−τ) ≥ g, so utility ≤ 1/2 − g − τ²/2. ✓
  - With g > 0, τ ∈ (0,1) and τ ≥ g, so the gap is ≥ g²/2 relative to b = (1−g, 1). ✓
- **Hypotheses:**
  - hpun is necessary and satisfiable (round 2).
  - hne and hB in `ramsey_value_le` are needed against sSup junk values.
  - hg : 0 < g is the right premise for strictness.
  - I found no contradictory or vacuous hypothesis sets beyond the documented g > 1/4 case.

## Findings (all nits)
1. **[nit] The header's finite-types remark is unformalized.** Line 30–31 reads "e.g. all IC allocations when utility is unbounded below in
   consumption and there are finitely many types".
   - The claim is true mathematically: for each y, take the minimum over θ of a cb_θ with U θ (cb_θ, y) ≤ U θ (a θ), then use monotonicity.
   - But it is only prose. *Fix:* add `ic_iff_schedule [Finite Θ] (hmono) (hunb : ∀ θ y, ¬ BddBelow (Set.range fun c => U θ (c, y))) :
     IsIC U a ↔ ∃ T, ImplementedBy U (menuOf T) a` and freeze it. Otherwise mark the remark "(not formalized)".
2. **[nit] `mirrlees_gt_ramsey` does not carry its own non-vacuity.** Non-vacuity follows only by combining with `ramsey_exists`.
   *Fix (optional):* add a variant with `g ≤ 1/4` that also concludes ∃ τ a, implemented ∧ feasible.
   Alternatively, state the sharp gap τ*²/2 with τ* = (1−√(1−4g))/2. The current "at least g²/2" wording is honest.
3. **[nit] `ramsey_mem_mirrlees` restates `hF`.** Its first conjunct is the hypothesis, and the other two are `ramsey_subset_mirrlees` applied pointwise.
   It is harmless now that the name is accurate. Consider deleting it on the next refreeze.
4. **[nit] Frozen.lean header path.** The header cites `Audit/REVIEW-ramsey-mirrlees.md`. Copy this report (and rounds 1–2) there so the citation resolves.
5. **[nit] Ramsey 1927 gloss.** Line 4 says "linear taxes, typically with lump-sum taxes ruled out". Ramsey (1927) studied proportional
   commodity taxes. The linear-income-tax version with a ban on lump-sum taxes is closer to Diamond–Mirrlees 1971 and Sheshinski 1972 (with
   a lump-sum grant). *Fix:* cite one of these for the linear-income-tax framing, or say "Ramsey-style (linear) taxation".
