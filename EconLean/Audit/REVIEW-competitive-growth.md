# Adversarial review: competitive equilibrium in the Brock–Mirman economy (CompetitiveGrowth)

## Round 1

# Adversarial statement review: CompetitiveGrowth.lean

Scope: the statements only (proofs assumed to compile). References: SLP §2.2 and ch. 15–16, LS ch. 12, Acemoglu §8.6, Prescott–Mehra 1980, MWG ch. 16.

## 1. `IsCE`: OK (two small notes)
- **Markets.** Capital: the household's asset path *is* the firm's capital demand `k t` (the same sequence appears in `household` and `firm`). Labour: the firm's candidate choice is `L = 1`, which equals the inelastic supply. Goods: consumption is *defined* as `r a + w − a'`, so the budget holds with equality by construction. Goods clearing then follows from zero profit (`rental_mul_add_wage`). All three markets are covered.
- **Profits.** The household budget has no dividend term. This is correct here: under CRS, firm optimality forces zero profit (`isFirmOptimal_iff` together with `rental_mul_add_wage`).
- **Timing and depreciation.** With δ = 1 the budget `c + k' = r k + w` matches SLP §2.2, LS ch. 12 and Acemoglu §8.6 (where δ = 1).
- **`pos` field.** It is redundant but harmless. At `k = 0` the choice `(0,1)` is never profit-maximising, since `K^α − rK > 0` for small `K > 0` whenever `r` is finite. A side effect is that `IsCE` forces `k₀ > 0`; every theorem assumes this anyway.
- **No borrowing.** `a_{t+1} ≥ 0` is a standard choice (LS use either it or a no-Ponzi condition). It is disclosed in both the module header and the `HHFeasible` docstring. The header's claim that "with log utility and positive wages this constraint does not bind" is **not a theorem**. It is plausible (the Euler equation holds with equality on the interior path), but it is not stated or proved. MINOR: either reword it as a remark ("one can check…") or add a lemma, for example that the equilibrium remains household-optimal under a natural borrowing limit.

## 2. `HHOptimal`: OK
- **What it says.** It requires `limsup_n (u_n(a') − u_n(a)) ≤ 0` for every feasible `a'`. This is the catching-up criterion SLP use in Thm 4.15, and it matches `IsOptimalPlan`.
- **Equivalence with the usual notion.** When `a`'s partial sums converge (they do at the equilibrium), it is equivalent to "Σ for `a` ≥ limsup of Σ for `a'`", which is the textbook notion.
- **Not trivial.** It quantifies over all feasible plans.
- **Not impossible.** `planner_isCE` exhibits a witness.

## 3. `isFirmOptimal_iff`: OK
- The firm maximises profit over `K, L ≥ 0` with no upper bound, as a price taker.
- Prices are not assumed positive, but they don't need to be: with `r ≤ 0` or `w ≤ 0`, profit is unbounded or improvable, so the iff itself forces the marginal-product prices.
- `rpow` edge cases are fine: `0^α = 0` and `0^(1−α) = 0` because `0 < α < 1`. At `(k,1)` output is `k^α` because `1^(1−α) = 1`.
- The static, per-period firm problem is correct because households own the capital and rent it out.

## 4. Welfare theorems
- **`planner_isCE`: OK.** It shows the optimum can be supported as a competitive equilibrium with explicit prices. This is the second welfare theorem in its one-agent form, without transfers.
- **`isCE_optimal`: OK.** `IsOptimalPlan` for `Γ` needs `0 < k_{t+1} < k_t^α`. This follows from `pos` together with the strict budget inequality and goods clearing, so the planner problem is the right one. The conclusion is stronger than a bare optimality claim: it also gives the value.
- **`optimal_plan_unique`: OK.**
- **`isCE_iff`: OK, not vacuous.** `IsCE` is satisfiable by `planner_isCE`, so the forward direction is not trivial. Together the two directions give existence and uniqueness of the price system as well as the allocation, as the docstring claims.
- **Hypotheses.** `0<α<1` and `0<β<1` appear where they are needed. `isFirmOptimal_iff` correctly omits the β hypotheses.

## 5. Docstrings and header
- **`goods_clearing`: MINOR.** The docstring says `c_t + k_{t+1} = k_t^α`, but the statement is `r t * k t + w t = k t ^ α`. These are equivalent only through the implicit definition of consumption. Suggested fix: state it literally as `(r t * k t + w t - k (t+1)) + k (t+1) = k t ^ α`, or introduce a `consumption` definition. The label "Walras" is loose, since the result really comes from zero profit plus the budget, but that is acceptable.
- **"Not binding" claim: MINOR.** See item 1.
- **Proof-method statements: OK.** Sentences such as "proved from its own Euler equation and transversality condition" and "every planner-feasible plan affordable" describe how the proofs work. They make no claim about the statements, so they are not checked here.
- **Recursive CE: OK.** It is honestly marked as not formalized.
- **"Profit is then zero": OK.** This is backed by `rental_mul_add_wage`.

## Verdict
No WRONG items. There are two MINOR docstring issues: the `goods_clearing` phrasing and the unproved claim that the borrowing constraint does not bind. The definitions capture the sequential competitive equilibrium of the Brock–Mirman economy faithfully.

## Round 2 (after fixes)

# Adversarial statement review, round 2: CompetitiveGrowth.lean and Frozen.lean

Files reviewed: `out2/CompetitiveGrowth.lean` (proofs stripped) and `out2/Frozen.lean`. Context files: `SequenceProblem.lean` (`IsOptimalPlan`, `planOf`, `partialPayoff`) and `BrockMirman.lean` (`Γ`, `F`, `brockMirman_value`).

## 1. Round-1 findings

### R1-a: `goods_clearing` docstring (OK, fixed)
- The docstring now states the theorem's literal content, `r_t k_t + w_t = k_t^α`.
- It then says explicitly that the consumption identity follows from it via `c_t = r_t k_t + w_t - k_{t+1}`, which is the consumption term inside `hhPayoff` and `HHFeasible`.
- Docstring and statement now agree.

### R1-b: claim that the borrowing constraint does not bind (OK, fixed)
- The header now says only that the household "holds positive capital, so the constraint is slack along the equilibrium path." The field `IsCE.pos` (`∀ t, 0 < k t`) supports this directly: `a_{t+1} = k_{t+1} > 0`, so `a_{t+1} ≥ 0` is strict.
- It also states openly that whether a looser borrowing limit (for example the natural one) would change the equilibrium is not formalized.
- The unproved claim is gone.

## 2. New problems (OK, nothing found)
- **Definitions.** `IsCE`, `HHFeasible`, `HHOptimal` and `IsFirmOptimal` are unchanged from round 1.
- **Optimality criterion.** `HHOptimal` has exactly the quantifier structure of `IsOptimalPlan`: feasible, and for all feasible plans `a'` and all `ε > 0`, eventually `u_n(a') ≤ u_n(a) + ε`.
- **First welfare theorem.** `isCE_optimal` targets the right planner problem: `Γ α k = {k' | 0<k ∧ 0<k' ∧ k'<k^α}` and `F = log(k^α − k')`. The stated limit equals the value in `brockMirman_value`.
- **Second welfare theorem and uniqueness.** In `planner_isCE` and `isCE_iff`, the plan is `planOf (fun k => αβk^α)`, the same plan that `BrockMirman` proves optimal.
- **`isCE_iff` is not vacuous.** It is non-trivial in both directions, and `planner_isCE` shows that `IsCE` is satisfiable.
- **Hypotheses.** `0<α<1` and `0<β<1` are standard (SLP 2.2, LS ch. 12, Acemoglu 8.6).
- **Header and docstrings.** The "exists, is unique, and coincides with the planner's solution" claim is justified by `isCE_iff` together with `planner_isCE`. The recursive competitive equilibrium is still honestly marked as not formalized. I found no overclaiming.

## 3. Frozen statements (OK for all six)

For each theorem I checked the section-variable bookkeeping: `variable {α β}` with `hα0 hα1` included and `omit` used only on `rental_mul_add_wage`. `hβ0 hβ1` are declared and included only after `goods_clearing`. Every frozen statement is closed by a direct `exact` application of the library theorem, with arguments in the library's order.

| Frozen theorem | Section variables in the library theorem | Frozen hypotheses | Conclusion | Verdict |
|---|---|---|---|---|
| `frozen_cg_isFirmOptimal_iff` | `hα0 hα1` | `hα0 hα1 hk` | identical | OK |
| `frozen_cg_goods_clearing` | `hα0 hα1` (β implicit, enters only through `IsCE`) | `hα0 hα1 h t` | identical | OK |
| `frozen_cg_planner_isCE` | all four | all four, plus `hk₀` | identical | OK |
| `frozen_cg_isCE_optimal` | all four | all four, plus `hk₀ h` | identical, including the value expression | OK |
| `frozen_cg_optimal_plan_unique` | all four | all four, plus `hk₀ hx` | identical | OK |
| `frozen_cg_isCE_iff` | all four | all four, plus `hk₀ k r w` (explicit, as in the library) | identical | OK |

No frozen statement is weaker than its library theorem: none adds a hypothesis or drops a conjunct. Because each one is proved by applying the library theorem directly, any future weakening of a library statement would break compilation.

(Peripheral note: the Frozen header points to `Audit/REVIEW-competitive-growth.md`. Make sure that file exists when this is committed.)

## Verdict
Both round-1 MINOR findings are resolved. I found no new problems, and all six frozen statements match their library theorems exactly. There are no WRONG or MINOR items.
