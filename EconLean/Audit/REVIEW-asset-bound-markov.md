# Review: the endogenous asset bound with Markov income (Macro/HA/AssetBoundMarkov), batch B15

Disposition: two context-isolated adversarial rounds; no formal statement WRONG and no must-fix in either round. Round 1 (pass with should-fix): the main argument (minimize c − (R−1)a over {a ≥ A, g ≥ a}; tomorrow's consumption is at least c₀ − ȳ, or at least c₀ when c₀ ≤ C*) re-derived by hand, with no cross-income-state comparison; the persistent-income instance is genuinely non-i.i.d. and its constants check. Should-fixes applied: dropping A ≥ ȳ/R is now described as removing a redundant hypothesis (hEC forces C* ≥ ȳ); Markov bounded-wealth literature cited (Huggett 1993, Rabault 2002, Açıkgöz 2018, Ma–Stachurski–Toda 2020) and novelty limited to the proof device; non-tightness of A = 15 noted. Round 2 (PASS): all round-1 items fixed; nits applied (novelty wording names the minimization device; Ljungqvist–Sargent chs. 17–18). Not done: persistence-dependent tighter bounds.

Reverifiers: #print axioms standard only (8 frozen statements, all [propext, Classical.choice, Quot.sound]); leanchecker exit 0; nanoda clean (37551 decls). Blueprint sec:asset_bound_markov builds, 0 undefined references, all 8 \lean names checked.

## Round 1

**Verdict: PASS with should-fix.** No must-fix items. The new main argument is correct and uses no comparison across income states. Every hypothesis is satisfiable, and the persistent instance really is non-i.i.d. with valid constants. The frozen statements match the source. Two docstring points need fixing: the claim that the side condition `A ≥ ȳ/R` is "no longer needed" overstates a gain, and the header should cite the Markov literature.

## Re-derivations

**Setup.** `T = {s ∈ [0,k̄]×Z : a ≥ A, g(s) ≥ a}` is closed in a compact space because `g` is continuous and `Z` is finite and discrete, so `T` is compact. `φ(s) = c(s) − (R−1)a` is continuous. If `T` is nonempty, `φ` attains its minimum `d₀` at some `s₀ = (a₀, z₀)`. Write `c₀ = c(s₀)`.

**Bound on `d₀`.** On `T`, `c = Ra + y − g ≤ Ra + ȳ − a = (R−1)a + ȳ`, so `d₀ ≤ ȳ`. ✓

**Tomorrow.** Take `a₁ = g(s₀) ≥ a₀ ≥ A`, which lies in `[0,k̄]` automatically, and any income state `z'`.
- If `g(a₁,z') ≥ a₁`, then `(a₁,z') ∈ T`. Minimality gives `c' ≥ d₀ + (R−1)a₁ ≥ d₀ + (R−1)a₀ = c₀`, using `R > 1`. ✓
- If `g(a₁,z') < a₁`, then `c' = Ra₁ + y' − g > (R−1)a₁ ≥ (R−1)a₀ = c₀ − d₀`. This uses `y' ≥ 0`. ✓
- So `c' ≥ min(c₀, c₀ − d₀) ≥ c₀ − ȳ`. The case `d₀ < 0` uses `ȳ ≥ 0`, which follows from `0 ≤ inc ≤ ȳ` because `Z` is nonempty (`s` exists). ✓

**Case `c₀ > C*`.** `EulerGap(ȳ, c₀)` with `ε = g(s₀)` gives some `d ∈ (0, g(s₀)]` with `Rd ≤ c₀ − ȳ =: p`. The positivity `g(s₀) ≥ a₀ ≥ A > 0` holds. Since `p ≤ c'(z')` for every `z'`, `euler_ineq` gives `u(c₀+d) − u(c₀) ≤ β[u(p) − u(p−Rd)]`, which contradicts the strict gap. ✓

**Case `c₀ ≤ C*`.** `c₀ ≤ C* ≤ (R−1)A ≤ (R−1)a₀`, so `d₀ ≤ 0`, and both branches give `c' ≥ c₀`. `cons_pos` gives `c₀ > 0` because `g(s₀) ≥ A > 0`. Then `EulerGap(0, c₀)` with `p = c₀` contradicts `euler_ineq`. ✓

**`euler_ineq` holds with Markov transitions.** Its statement has no i.i.d. hypothesis. The deviation is: save `d` less today, and tomorrow keep `g(a₁,z')` in each `z'`. This lowers consumption in state `z'` to `c'(z') − Rd ≥ 0`. `value_sub_le` is applied within the same income state (`t'.2 = t.2`). Concavity gives `u(c') − u(c'−Rd) ≤ u(p) − u(p−Rd)` because `c' ≥ p`. Averaging with any stochastic row `Q(z₀,·)` keeps the bound. ✓

**No comparison across income states.** The only monotonicity used is in `policy_le_max_markov`. For `a < A ≤ k̄` it uses `g(a,z) ≤ g(A,z) < A` within the same `z`, so the `hQ` premise of `policy_mono` holds trivially. If `A > k̄`, the claim is trivial. `policy_lt_kbar_markov` follows. The measure result goes through `measure_gt_eq_zero_of_bound`, which takes a general `Q`. ✓

**The instance's constants.** `ȳ = 1`, `βR = 11/20`, `(βR)² = 121/400`, so `ȳ/(1−(βR)²) = 400/279 ≈ 1.434 < 3/2 = C*`.
- `sqrt_eulerGap` applies for `c > 3/2`, and its derivative form `βR√c < √(c−y)` is equivalent to `y < (1−(βR)²)c`. ✓
- With gap 0 it holds for every `c > 0`. ✓
- `(R−1)A = 15/10 = 3/2 = C*`. ✓
- `A = 15 < k̄ = 20`. ✓
- `sqrt_inada` gives `hI`.
- Not i.i.d.: `Q 0 0 = 9/10 ≠ 1/10 = Q 1 0`. ✓ The rows are distinct and the chain is irreducible, so persistence is genuine.

**Frozen.lean.** I compared all 7 statements with whitespace normalized. Six match the source exactly. `household_cap_slack_markov` differs only by the explicit `(E : AiyagariEconomy Z)` binder, which comes from a section variable in the source. The `frozen_abm_defs` pins match the definition of `persistentHousehold`, including `Q`.

## Must-fix

None.

## Should-fix

1. **"without the side condition `A ≥ ȳ/R`" (lines 10–11) overstates a gain.** The side condition was already implied by the other hypotheses in the i.i.d. file.
   - `EulerGap u β R ȳ c` requires `0 < Rd ≤ c − ȳ`, so it fails for every `c ≤ ȳ`. Hence `hEC` forces `C* ≥ ȳ`. Otherwise `c = ȳ > C*` would be a counterexample, and `hEC` would be unsatisfiable.
   - Then `hAC` gives `A ≥ C*/(R−1) ≥ ȳ/(R−1) > ȳ/R`.
   - Dropping `hAy` therefore makes the statement cleaner, not stronger. Suggested fix: reword to "the redundant hypothesis `A ≥ ȳ/R` (implied by `hEC` and `hAC`) is dropped". Optionally add a remark to `AssetBound.lean`'s `policy_lt_self` docstring as well.
2. **The literature context for Markov income is missing.** Upper bounds on assets with Markov income are known, among others from:
   - Huggett (1993), two-state Markov;
   - Rabault (2002, JEDC), "When do borrowing constraints bind?", general Markov;
   - Açıkgöz (2018);
   - Ma, Stachurski and Toda (2020, JET), via asymptotic MPCs and stability.

   The header cites only i.i.d. sources. As written, it could be read as claiming the *result* is new. The "is ours" sentence is properly limited to the proof technique, and I know of no published source for the exact device of minimizing `c − (R−1)a`. Suggested fix: cite these papers and say "we are not aware of a reference for this derivative-free argument" rather than "is ours".
3. **Minor wording.** "same constants" (line 10) is accurate for the instance, but the bound `A ≥ C*/(R−1)` is not tight. `C* = 400/279` would allow `A ≈ 14.34`. The scope note already says tighter bounds are not studied, which is fine.

## Checked and found fine

- **Hypotheses.**
  - `hR : 1 < R` is needed: the bound `C*/(R−1)` and the step `(R−1)a₁ ≥ (R−1)a₀` both use it.
  - `hA0` is needed: with `ȳ = C* = 0` and `A = 0`, the conclusion `g(0,z) < 0` would be false.
  - `hI` gives `c₀ > 0`, without which `EulerGap(0,0)` is degenerate. It is harmless for `√c`, and the docstring correctly says log and CRRA with `σ ≥ 1` are excluded.
  - `hgc` (continuity of the policy) follows anyway from uniqueness via Berge, so it is harmless.
  - All hypotheses are jointly satisfiable, as the persistent instance shows.
- **Docstrings.** The "Proof idea (new)" text matches my re-derivation step by step, including `d₀ ≤ ȳ` and the strict inequality in the second branch. The scope notes are correct: zero borrowing limit, `u(0)` finite with `u'(0+) = ∞`, `R > 1`, "slack" meaning only that the cap never binds, and `C*` independent of persistence.
- **Aiyagari version.** `R = 1 + r > 1` from `hr`, and `ȳ = w(r)·ē` uses `e ≥ 0` (a structure field) together with `he`. The binder `∀ [MeasurableSpace Z] [BorelSpace Z]` is the same as in the i.i.d. version.
- **Junk values.** I found none: there is no division in the new statements, the coercions `(g s : ℝ)` and `A ≤ s.1` are correct, `![0,1] z` is total on `Fin 2`, and `EulerGap` cannot be satisfied vacuously because it requires `d > 0`.
- **Instance theorem.** It asserts existence of an invariant probability measure (true on a compact state space with a Feller kernel) and support on `[0,15]` for every invariant measure. Both statements are meaningful.
- **Relation to the i.i.d. file.** The Markov theorems subsume the i.i.d. ones, so there is no inconsistency between the files.

## Round 2

**Verdict: PASS.** Both round-1 should-fix items are fixed and there are no must-fix items. The main argument re-derives correctly, the hypotheses are needed or harmless and can all hold together, the constants of the persistent instance check out, and the frozen statements match the source. Two optional wording nits remain.

## Round-1 items

| # | Round-1 item | Status |
|---|---|---|
| 1 | "without `A ≥ ȳ/R`" overstated a gain | **Fixed.** Lines 14–16 now say the condition was redundant (`hEC` ⇒ `C* ≥ ȳ` ⇒ `A ≥ C*/(R−1) > ȳ/R`), "so this is a cleaner statement, not a stronger one". I re-checked this: `EulerGap(ȳ,c)` needs `0 < Rd ≤ c − ȳ`, so it fails for `c ≤ ȳ`; therefore `C* ≥ ȳ`. If `ȳ = 0`, then `ȳ/R = 0 < A`. The `>` holds in both cases. The optional remark in `AssetBound.lean` was not added, which is fine because it was optional. |
| 2 | Missing Markov literature | **Fixed.** Lines 5–7 cite Huggett (1993), Rabault (2002, JEDC), Açıkgöz (2018) and Ma–Stachurski–Toda (2020). They say only the proof is new, and line 48 says "We are not aware of a reference for minimizing `c − (R−1)a` … in this derivative-free form". |
| 3 | "same constants" / `A` not tight | **Fixed.** The scope note (lines 55–57) now says the example's `A = 15` is not tight and that persistence-dependent bounds are not studied. |

## Re-derivations

**Setup.**
- Let `T = {s ∈ [0,k̄]×Z : a ≥ A, g(s) ≥ a}`. It is closed because `g` is continuous and `Z` is finite and discrete, so it is compact. `φ = c − (R−1)a` is continuous.
- Suppose `T ≠ ∅`. Let `s₀ = (a₀,z₀)` minimize `φ` over `T`, with minimum `d₀` and consumption `c₀`.
- On `T`, `c = Ra + y − g ≤ (R−1)a + ȳ`, so `d₀ ≤ ȳ`.

**Tomorrow.** Let `a₁ = g(s₀) ≥ a₀ ≥ A`. Then `a₁ ∈ [0,k̄]` automatically. Fix any `z'`.
- If `g(a₁,z') ≥ a₁`, the state `(a₁,z')` is in `T`. Minimality gives `c' ≥ d₀ + (R−1)a₁ ≥ d₀ + (R−1)a₀ = c₀`, using `R > 1`.
- If `g(a₁,z') < a₁`, then `c' > (R−1)a₁ ≥ c₀ − d₀`, using `y' ≥ 0`.
- So `c' ≥ min(c₀, c₀ − d₀) ≥ c₀ − ȳ`, using `ȳ ≥ 0`, which follows from `0 ≤ inc ≤ ȳ` with `Z` nonempty.

No step compares states with different `z`.

**Case `c₀ > C*`.**
- `hEC` with `ε = g(s₀)` gives `d ∈ (0, g(s₀)]` with `Rd ≤ p := c₀ − ȳ`. Here `g(s₀) ≥ A > 0`.
- `euler_ineq` has no i.i.d. hypothesis. With `p ≤ c'(z')` for all `z'`, it gives `u(c₀+d) − u(c₀) ≤ β[u(p) − u(p−Rd)]`.
- This contradicts the strict gap. ✓

**Case `c₀ ≤ C*`.**
- `c₀ ≤ C* ≤ (R−1)A ≤ (R−1)a₀`, so `d₀ ≤ 0` and `c' ≥ c₀` in every state.
- `cons_pos` (from `hI` and `g(s₀) > 0`) gives `c₀ > 0`.
- `hE0` at `c₀` with `p = c₀` then contradicts `euler_ineq`. ✓

**Corollaries.**
- `policy_le_max_markov`: if `A > k̄`, it holds trivially. Otherwise, for `a < A`, `policy_mono` within the same `z` (so `hQ` is `rfl`) gives `g(a,z) ≤ g(A,z) < A`.
- `policy_lt_kbar_markov` follows from `g ≤ max(A,a)` and `A < k̄`.
- The measure result goes through the general-`Q` lemma `measure_gt_eq_zero_of_bound`.
- The capped feasible set does not interfere, because the deviation lowers savings.

**Instance (`persistentHousehold`).**
- Parameters: `ȳ = 1`, `R = 11/10`, `β = 1/2`, `βR = 11/20`, `1 − (βR)² = 279/400`. `sqrt_eulerGap` holds for `c > 400/279 ≈ 1.434`, so `C* = 3/2` works.
- `hE0` holds for every `c > 0`.
- `(R−1)·15 = 3/2 = C*`, so `hAC` holds with equality.
- `A = 15 < 20 = k̄`.
- `Q` has rows (9/10, 1/10) and (1/10, 9/10). This is stochastic, irreducible and genuinely persistent. `not_iid` (`9/10 ≠ 1/10`) is meaningful.
- The `frozen_abm_defs` pins match the definition, including `h = 11/10·a + ![0,1] z`.

**Aiyagari version.** `R = 1 + r > 1` comes from `hr`, and `ȳ = w(r)·ē` uses `e ≥ 0` (a structure field) together with `he`. The `hAy` hypothesis of `household_cap_slack` is correctly dropped here as well.

**Frozen.lean.** I compared the statements with whitespace normalized. Six of the seven theorems match exactly. `household_cap_slack_markov` differs only by the explicit `(E : AiyagariEconomy Z)` binder, which comes from a section variable in the source.

## Must-fix

None.

## Should-fix

None blocking. Two optional nits:
1. **Line 6–7, "What is new here is only the derivative-free proof in this framework."** The i.i.d. proof in `AssetBound` is also derivative-free. A more precise wording would be: "What is new here is only the proof: a minimization (of `c − (R−1)a`) that avoids comparing income states". Line 48 already says this correctly, so this is cosmetic.
2. **Citation "Ljungqvist–Sargent ch. 18" (line 4, inherited from `AssetBound`).** In RMT (3rd/4th eds.), the Schechtman–Escudero bound and the i.i.d./general-endowment analysis are in ch. 17, "Self-Insurance". Ch. 18 covers incomplete-markets (Aiyagari/Bewley) models. Consider "chs. 17–18". This is low priority and depends on the edition.

## Checked and found fine

- **Hypothesis need.**
  - `hR` is needed: the bound is `C*/(R−1)`, and the step `(R−1)a₁ ≥ (R−1)a₀` uses `R > 1`.
  - `hA0` is needed: with `C* = ȳ = 0` and `A = 0`, the conclusion `g(0,z) < 0` would be false.
  - `hI` gives `c₀ > 0` in the second case.
  - `hE0` carries `βR < 1`. It is not implied by `hEC` in difference form.
  - `hgc` makes `T` compact.
  - The hypotheses can all hold together, as `persistentHousehold` shows.
- **Quantifiers.**
  - Every `s` with `A ≤ s.1` is covered. If `A > k̄`, the statement is vacuous for the honest reason that no such state exists, and `hAk` is added where slackness is claimed.
  - The Aiyagari theorem binds `[MeasurableSpace Z] [BorelSpace Z]` inside the third conjunct, as in the i.i.d. version.
- **Junk values.** There is no division in any new statement (the old `ybar / R` is gone). `![0,1] z` is total on `Fin 2`. The coercions `(g s : ℝ)` and `A ≤ s.1` are correct. `EulerGap` requires `d > 0` and `Rd ≤ c − y`, so it cannot hold vacuously. `u` is evaluated only at nonnegative arguments in every use.
- **Docstrings.**
  - The header's proof idea (lines 35–49) matches the re-derivation step by step, including the strict inequality in the "assets fall" branch.
  - The scope notes are accurate: zero borrowing limit; `u(0)` finite with `u'(0+) = ∞`, which excludes log and CRRA with `σ ≥ 1`; `R > 1`; "slack" means only that the cap never binds, not equivalence with the uncapped problem; `C*` is independent of persistence.
  - The description of `cons_le_of_le_policy` as needing equal rows is accurate, since it takes `hiid`.
- **Citations and novelty.** Huggett 1993 (two-state Markov, bounded credit), Rabault 2002 (JEDC 26, general Markov) and Ma–Stachurski–Toda 2020 (JET) are correct attributions. Açıkgöz 2018 (JET, Bewley with production) is plausible. The novelty claim is now limited to the proof technique and hedged with "not aware of a reference".
- **Consistency with `AssetBound.lean`.** The Markov theorems subsume the i.i.d. ones under weaker hypotheses, and `AssetBound`'s scope note points to this file. The i.i.d. examples' constants were re-checked:
  - `riskyHousehold`: `C* = 3/2 > 400/279`, `A = 15`.
  - `risky_cap_slack`: `w = 5/4`, `ȳ = 5/2`, `ȳ/(1 − 0.3025) ≈ 3.58 < 4 = C*`, `A = 40 < 50`.
