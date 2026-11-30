# Adversarial review: Hopenhayn–Prescott convergence (MonotoneConvergence, StationaryConvergence, slack_mixing)

## Round 1

# Adversarial statement review: MonotoneConvergence / StationaryConvergence / slack_mixing

## Verdicts

| Theorem | Verdict |
|---|---|
| `upperDist_comp_le` | OK |
| `upperDist_comp_le_of_splitting` | OK |
| `upperDist_iterComp_le` | OK |
| `monotone_convergence` | OK (one MINOR attribution/scope note) |
| `monotone_convergence_integral` | OK |
| `tendsto_pow_div_of_splitting` | OK (no docstring, which is fine for a helper) |
| `tendsto_of_monotone_mixing` | MINOR (`hN` is redundant; "the distribution converges" overstates things without a richness condition on upper sets) |
| `slack_mixing` | OK |
| `measurableSet_Iic_prod` | OK |
| `slack_convergence` | OK |
| `slack_equilibrium_stable` | MINOR (the name and docstring say "distribution", but the statement only gives convergence of aggregate wealth) |

I found no WRONG statements, no contradictory hypotheses and no vacuity.

## Findings

### 1. `monotone_convergence`: faithfulness, satisfiability and edge cases

- **Mathematical correctness.** For an upper set `U`, the function `f(x) = K(x,U)` is increasing.
  - If `c ∈ U`, then `Ici c ⊆ U`, so `f ≥ δ` (this uses only the monotonicity of outer measure, so `Ici c` need not be measurable).
  - If `c ∉ U`, then `U ∩ Iic c = ∅`, so `f ≤ 1 - δ` (this needs `Iic c` to be measurable, which is assumed as `hIic`).
  - So `f` takes values in an interval of length `1-δ`, and the layer-cake formula gives the contraction.
  - Iterating with `K = κ^N`, splitting `n = N⌊n/N⌋ + (n mod N)` and using that `π` is `κ^N`-invariant gives the bound. The bound `1` covers the first `n mod N` steps.
  - The hypotheses are exactly the ones the proof needs. Measurability of `Ici c` is correctly *not* required.
- **Satisfiable, with a nontrivial example.** Take `X = [0,2]`, `x' = x/2 + b` with `b ~ Bernoulli(1/2)`. Then:
  - the kernel is monotone;
  - splitting holds at `c = 1` with `N = 1` and `δ = 1/2`;
  - `π = Uniform[0,2]` is invariant.

  The Aiyagari instance (`slack_mixing`) is a second example. Policies exist at every `r` (`exists_joint_policy`), so that instance is not vacuous either.
- **TV claim in the docstring is correct.** In the example above, `μκⁿ` from a point mass is finitely supported while `π` has no atoms, so the TV distance is 1 for every `n`. The phrase "two different starting points can have mutually singular distributions forever" is also correct whenever `g` is injective in `a`.
- **Kolmogorov claim is correct.** On ℝ the measurable upper sets are `∅`, `ℝ`, `[t,∞)` and `(t,∞)`. So `sup_U |μU − νU|` is the sup-distance between CDFs, with left limits included in the sup.
- **`N = 0`.** Then `κ^0 = id`, and `hlow`/`hup` with `δ > 0` force every `x` to satisfy both `x ≤ c` and `c ≤ x`. So the preorder collapses to a single class, and the only upper sets are `∅` and `X`. The conclusion `(1-δ)^0 = 1` is trivially true. The statement is honest, and in this case it is also the only possible behaviour.
- **`δ ≤ 0`.** The bound `(1-δ)^k ≥ 1` is trivially true. **`δ > 1`.** `hlow` is unsatisfiable because `X` is nonempty, since `μ` is a probability measure. Both cases are harmless, and `δ ≤ 1` does not need to be a hypothesis. The docstring does not mention these cases, and it does not need to.
- **`δ > 1/2`.** This is possible only if `κ^N` puts mass on the class `{x ≈ c}`. That is consistent, for example with `δ = 1` and `κ^N = δ_c`, where exact equality after `N` steps is correct.
- **MINOR: attribution and scope.** HP (1992) Thm 2 and SLP Thm 12.12 work on a compact box `[a,b] ⊂ ℝ^l`. Their kernel is Feller and monotone, their mixing condition is a *positivity* condition at the extreme points, and their conclusions are *existence* of the invariant measure plus *weak* convergence. The Lean theorem differs in three ways:
  - it uses a *uniform* δ over all states (in HP this is equivalent to their condition by monotonicity on a compact box);
  - it *assumes* the invariant measure exists (the docstring says so under "Scope");
  - it gives a geometric rate in the upper-set metric.

  That is the Bhattacharya–Lee (1988) / Kamihigashi–Stachurski "order-mixing" form rather than literally HP Thm 2. The module docstring is honest about existence and about the metric. The theorem docstring "Hopenhayn–Prescott convergence (HP Thm 2; SLP 12.12)" is acceptable but could say "uniform-splitting version (Bhattacharya–Lee 1988)". The theorem does not claim weak convergence, and none should be inferred on general preordered spaces.

### 2. `tendsto_of_monotone_mixing`

- `hδ : 0 < δ` is genuinely needed.
- `hN : 0 < N` is **redundant**: when `N = 0`, the argument above shows that only trivial upper sets exist, and the convergence is then trivial. It is harmless but not needed. The convergence on upper sets for `N = 0` follows trivially, and the integral convergence follows because `f` is then constant on equivalence classes. You can keep it for convenience.
- `δ ≤ 1` is correctly not assumed, because it follows from `hlow` and the nonemptiness of `X`.
- `l` is not required to be nonnegative here. That is fine, because `l < 0` contradicts `hlo`/`hhi`.
- **MINOR: the docstring overstates.** "The distribution converges" is only as strong as the family of upper sets. With the indiscrete preorder (`x ≤ y` for all `x,y`):
  - every Markov kernel is monotone;
  - splitting holds with `N = 1` and `δ = 1`;
  - the conclusion says nothing, because the only upper sets are `∅` and `X`.

  The theorem is still true, but it carries no content about "the distribution" unless the upper sets are rich. `unique_invariant_of_splitting` has a σ-algebra generation hypothesis `hgen`; this theorem does not. Even with `hgen`, convergence on the π-system of upper sets does not imply setwise or weak convergence in general.

### 3. `slack_convergence` / `slack_equilibrium_stable`

- **`slack_convergence`.** The statement matches the docstring:
  - it holds for every `r` in the bracket, every invariant `π` and every initial `μ` on `S × Fin 2`;
  - it gives the upper-set bound and the aggregate-assets bound, with `l = k̄`;
  - `assets` is increasing in the product order and takes values in `[0, k̄]`.

  It is not vacuous: a policy singleton `g` exists at every `r` (`exists_joint_policy`), and a measurable `g` is available. The bound `δ = (9/10)^321 ≈ 2·10⁻¹⁵` is honestly described as very slow.
- **`slack_equilibrium_stable` is not trivially satisfiable.** `r` is existential, but `g` is pinned by `hpol` (the policy singleton), `π` is pinned by invariance and uniqueness, and the market-clearing conjunct `∫ a dπ = L k(r)` pins `r` to an equilibrium rate. The final conjunct is a real convergence claim for *every* `μ`. Its target `capDemand L r` coincides with `∫ a dπ` by the market-clearing conjunct, which is the intended reading.
- **Scope is honest.** The module docstring says explicitly that prices are fixed at `r` (partial equilibrium) and that this is not GE transition-path stability. The theorem docstring says "at the prices `r`". Good.
- **MINOR: name vs. statement.** "Stability of the Aiyagari stationary equilibrium *distribution*" suggests convergence of the distribution. The statement gives only convergence of aggregate wealth. The upper-set convergence is available from `slack_convergence`, but it is not restated here.

### 4. `slack_mixing` / `measurableSet_Iic_prod`

- **Splitting notion.** The splitting notion is the standard Bhattacharya–Lee / HP one: a single `c`, a common `N` and `δ`, and the bound holds from every state. Monotonicity is `IsMonotoneKernel`, which is consistent with the hypotheses of `monotone_convergence`.
- **Order.** Mathlib's `Prod` order is componentwise, not lexicographic, and `Fin 2` has 0 = unemployed and 1 = employed. So `Iic (k_h/100, 0)` means "unemployed with `a ≤ k_h/100`". The existential `c` cannot be chosen degenerately: even `c = ⊤` would require mass `≥ δ` on `{⊤}`.
- **Plausibility of δ.** `Q` is i.i.d. with `P(unemployed) = 9/10` and `P(employed) = 1/10`. The upper side needs only `P(employed at step 320) = 1/10 ≥ (9/10)^321`, followed by the saving floor. The lower side needs 321 consecutive unemployment draws.
- **`measurableSet_Iic_prod`.** `Iic (a,z) = Iic a ×ˢ Iic z`. The first factor is closed and hence Borel; the second is a finite set. The hypotheses are adequate and not over-strong.

### 5. Docstring claims not backed by the statement

- `tendsto_of_monotone_mixing`: "the distribution converges" (see §2).
- `slack_equilibrium_stable`: "distribution" in the name (see §3).
- `monotone_convergence`: the attribution to HP Thm 2 is loose (see §1). It is a different, uniform-δ variant with existence assumed and no weak-convergence conclusion.
- The module claim "at a geometric rate" is correct when `N > 0` and `δ > 0`.

Everything else is accurate.

## Suggested fixes (all optional)

1. `tendsto_of_monotone_mixing`:
   - Drop `hN`, or note that it is only for convenience.
   - Rephrase the docstring as "the probabilities of measurable upper sets (and integrals of bounded increasing functions) converge".
   - Optionally add a remark that this pins down the limit only when upper sets are rich enough (e.g. `hgen`).
2. `monotone_convergence` docstring: change to "uniform-splitting form of Hopenhayn–Prescott Thm 2 (cf. Bhattacharya–Lee 1988; Kamihigashi–Stachurski 2014); existence of `π` assumed; convergence in the upper-set (Kolmogorov-type) distance rather than weakly".
3. `slack_equilibrium_stable`: either
   - add a conjunct `∀ μ U, IsUpperSet U → MeasurableSet U → Tendsto (fun n => (iterComp … μ n).real U) atTop (𝓝 (π.real U))`, or
   - retitle the docstring to "Stability of aggregate capital at the equilibrium prices".

## Round 2 (after fixes)

# Adversarial statement review, round 2: MonotoneConvergence / StationaryConvergence / slack_mixing / Frozen

Scope: the files in `/tmp/claude-0/strip-hpc/out2/`. `MonotoneConvergence.lean` and `StationaryConvergence.lean` are
not yet present under `/mnt/project-files/econlean/EconLean/`, so the out2 copies were taken as the library statements.

## Verdicts

| Theorem | Verdict |
|---|---|
| `upperDist_comp_le` | OK |
| `upperDist_comp_le_of_splitting` | OK |
| `upperDist_iterComp_le` | OK |
| `monotone_convergence` | OK (round-1 attribution finding fixed; one optional wording nit) |
| `monotone_convergence_integral` | OK |
| `tendsto_pow_div_of_splitting` | OK |
| `tendsto_of_monotone_mixing` | OK (round-1 finding fixed) |
| `slack_mixing` | OK |
| `measurableSet_Iic_prod` | OK |
| `slack_convergence` | OK |
| `slack_equilibrium_stable` | OK (round-1 finding fixed) |
| `frozen_hpc_*` (all 7) | OK: verbatim identical to the library statements |

I found no WRONG statements and no new vacuity or quantifier problems.

## 1. Round-1 findings

- **`monotone_convergence` attribution: fixed.** The docstring now reads "uniform-splitting form of HP (1992, Thm 2) due to Bhattacharya–Lee (1988) and Kamihigashi–Stachurski (2014)". It states the differences correctly: HP work on a compact box, prove existence and obtain weak convergence, while here `π` is assumed and the rate is geometric in the upper-set distance.
  - Optional nit: Kamihigashi–Stachurski (2014) work with an "order-reversing / order mixing" condition plus boundedness in probability. Uniform splitting is a special case of their condition, not literally their hypothesis. "cf. Kamihigashi–Stachurski" would be more precise. This is not a correctness issue.
- **`tendsto_of_monotone_mixing` docstring: fixed.** It now says "convergence on upper sets and for increasing functions", flags that the statement is uninformative for the trivial preorder, and says `N > 0` is kept for convenience. I checked the new claims:
  - *Trivial preorder:* `Iic c = Ici c = X`, so any Markov kernel satisfies the hypotheses with δ ≤ 1. Correct.
  - *`N = 0` collapses the order:* this holds because `δ > 0` is in the statement. Correct.
  - *Upper sets on `(a,z)` generate the σ-algebra:* `Ici a × {1}` and `Ici a × Fin 2` are upper sets, and their difference is `Ici a × {0}`. So they generate Borel ⊗ P(Fin 2). Correct.
- **`slack_equilibrium_stable`: fixed.** The final conjunct is now `∀ μ, (∀ U upper measurable, μKⁿ(U) → π(U)) ∧ ∫ a d(μKⁿ) → L k(r)`. The quantifier order is right: `μ` is universal and comes after the existential `r, g, π`. The upper-set conjunct quantifies over all measurable upper sets.
  - The name "distribution stability" is now justified. On `S × Fin 2`, with `S` a real interval, convergence on every `Ici a × {1}` and `Ici a × Fin 2` means pointwise convergence (at every point, not only at continuity points) of the per-`z` sub-probability tail functions. That implies weak convergence. So the statement is in fact stronger than HP-style weak convergence for this example.
  - The docstring matches the statement.

## 2. New problems introduced?

None.

- **Hypotheses:** the hypothesis lists of `monotone_convergence`, `monotone_convergence_integral` and `tendsto_of_monotone_mixing` are unchanged from round 1. `hN` was kept, and the docstring now explains it.
- **New `slack_equilibrium_stable` conjunct:** it does not make the statement easier to satisfy, because it adds content.
  - `g` is still pinned by `hpol`.
  - `π` is still pinned by invariance and uniqueness.
  - `r` is still pinned by market clearing.
  - It is consistent with `slack_convergence` combined with `tendsto_pow_div_of_splitting`, because `0 < (9/10)^321 ≤ 1` and `N = 321 > 0`.
- **Coercions:** `ProbabilityMeasure → Measure` is used for `μ`, `π` and `iterComp`, as in `slack_convergence`. Fine.
- **Module docstrings:**
  - `MonotoneConvergence`: "the distribution of the state converges to the invariant one" is immediately qualified by "Convergence is in the upper-set distance". Acceptable.
  - `StationaryConvergence`: the scope paragraph (prices fixed, not GE transition-path stability) is still accurate. The new sentence "the distribution converges to π on upper sets" matches the statement.
- **Comparison with canonical references:** none of the statements claims total-variation convergence. HP/SLP 12.12 conclusions (existence, weak convergence on compact boxes) are not overclaimed. Aiyagari (1994) does not prove stability; the docstrings attribute the stability result to this formalization at fixed prices, not to Aiyagari.

## 3. Frozen statements

I parsed each `frozen_hpc_X` and the library `X`, stripped comments, normalised whitespace and removed the extra `{X : Type*} [MeasurableSpace X] [Preorder X]` binders (section variables in the library). All seven are **textually identical** in hypotheses and conclusion:
`upperDist_comp_le_of_splitting`, `monotone_convergence`, `monotone_convergence_integral`, `tendsto_of_monotone_mixing`, `slack_mixing`, `slack_convergence` and `slack_equilibrium_stable`. None is weaker.

The closing tactics (`apply lib <;> assumption`, and `exact` for the hypothesis-free one) give the intended guard:
- a library theorem that gains a hypothesis not in the frozen context fails `assumption`;
- a library theorem with a weakened conclusion fails `apply`.

Housekeeping (not a statement issue):
1. The `Frozen.lean` header cites `Audit/REVIEW-monotone-convergence.md`, which does not exist yet under `EconLean/Audit/`. Copy this review there, or fix the reference.
2. `upperDist_comp_le`, `upperDist_iterComp_le` and `measurableSet_Iic_prod` are not frozen. That is acceptable because they are helpers.
