# Adversarial review: recursive competitive equilibrium and exact aggregation (RecursiveCompetitive)

## Round 1

# Adversarial review: RecursiveCompetitive.lean (statements only)

## Overall
The statements are mathematically sound. No vacuous or contradictory hypotheses. The main problems are two
overclaims in docstrings about the heterogeneous economy, and one theorem that could be stronger.

## 1. `hhOptimal_of_euler`: OK
- The Euler equation `β r_{t+1}/c_{t+1} = 1/c_t` is the right one for log utility with budget
  `c_t = r_t a_t + w_t - a_{t+1}` (gross return r_t, full depreciation).
- The TVC `β^n (r_n/c_n) a_n → 0` is SLP 4.15's `β^t F_x(x_t,x_{t+1}) x_t → 0` with `F_x = r_t/c_t`.
- Proof sketch (checked by hand). Use `log c' - log c ≤ (c'-c)/c` and telescope with Euler. The leftover is
  `-β^n r_n (a'_n - a_n)/c_n ≤ β^n r_n a_n / c_n`. This uses `a'_n ≥ 0` (n ≥ 1, from HHFeasible), `r_n ≥ 0` and `c_n > 0`.
  Because `a'_0 = a_0`, the time-0 terms cancel, so `a_0 ≥ 0` is not needed. The missing `a_0 ≥ 0` in HHFeasible is harmless.
- `r_0 ≥ 0` is never used, and `β = 0` makes Euler unsatisfiable. Both are harmless.
- Satisfiable: the hypotheses hold on the Brock–Mirman path (see §3).
- Caveat to disclose: optimality is against the **no-borrowing** set (`a'_{t+1} ≥ 0`) from HHFeasible.
  L–S §12.6 usually uses natural or ad hoc debt limits. The module header should say "no borrowing".
  This is a **MINOR** disclosure gap, not an error.

## 2. `IsRCE`: OK (MINOR disclosure)
- The structure is right. It has price functions, firm optimality at each K>0 (which forces marginal-product prices),
  a law of motion H, a policy g, optimality from every (k₀,K₀) with k₀≥0 (so k≠K is covered), and consistency g(K,K)=H(K).
- Market clearing: in a representative-agent RCE, consistency plus firm demand at (K,1) is the market-clearing condition (L–S).
  Inelastic labour supply of 1 is implicit. Nothing is missing.
- `H_pos` is an extra condition but a benign one. It is needed so that the path stays in the domain where firm optimality is imposed.
- The definition is not trivial. Optimality at every k₀ is a real restriction, and isRCE_unique shows it pins down H and prices.
- Sequence-form household optimality at the induced price sequences is legitimate here: H is time-invariant, so the
  principle of optimality applies. The module header's Scope discloses this. The `IsRCE` docstring cites L–S §12.6 but does not
  mention the replacement of value function and Bellman equation by sequence form. **MINOR**: add one sentence to the docstring, plus "no borrowing".

## 3. `isRCE_brockMirman`: OK (checked by hand)
Write s = k₀/K₀ and D = (1-β)α s + (1-α). Then k_t = s K_t and c_t = (1-β) r_t k_t + w_t = D K_t^α > 0.
- Euler: β r_{t+1}/c_{t+1} = βα/(D K_{t+1}) = βα/(D αβ K_t^α) = 1/c_t. ✓
- TVC: β^n r_n k_n / c_n = β^n α s / D → 0. ✓
- Feasibility: 0 ≤ β r k < r k + w because w > 0. ✓
- Edge case k₀ = 0: the household consumes w_t, and Euler still holds with equality. ✓
- Interpretation check: human wealth is Σ PV(w) = w_t/(1-β). Then (1-β)(r_t k_t + w_t/(1-β)) = (1-β) r_t k_t + w_t, so
  "consume all wage income plus (1-β) of capital income" is right.
- Consistency: g(K,K) = β α K^{α-1} K = αβK^α. ✓

## 4. `isRCE_unique`: OK, but weaker than it could be (MINOR)
- It matches the docstring: H, r and w are pinned down at every K>0. The proof route is sound: consistency plus H_pos give indPath = aggPath at k₀=K₀, so IsCE holds and isCE_iff applies.
- It says nothing about **g off the diagonal**. Strict concavity makes the optimal plan unique, so g(k,K) = β r(K) k for all k ≥ 0, K > 0 is also provable.
  Suggested fix: add the conjunct `∀ k ≥ 0, g k K = β * rental α K * k`. Otherwise rename the claim to "uniqueness of the aggregate law and prices" (as now) and state explicitly that g's uniqueness is not claimed.

## 5. Aggregation theorems
### `aggregate_capital`: OK
This is a pure linear identity from indPath_eq: Σ μ_i (k_i/K₀) K_t = K_t. Arbitrary μ makes it a harmless generalisation,
and the docstring is honest about it.

### `relative_wealth_const`: OK
It is correct, and the header formula checks: βαK^{α-1}k/(αβK^α) = k/K.

### `heterogeneous_equilibrium`: MINOR, bordering on WRONG for its docstring
- **Labour and goods markets.** The firm hires L = 1, and each household supplies 1 unit of labour with weight μ_i.
  Labour-market clearing therefore needs **Σ μ_i = 1**, and goods-market clearing (Walras) needs the same.
  Without Σμ=1 and μ≥0, the three conjuncts still hold but they do not describe an equilibrium.
  For example, with Σμ=2 labour supply is twice demand. So "only the mean condition is used" is honest about the *proof*,
  but the docstring's economic claim ("equilibrium") needs those hypotheses.
  Fix: add `(hμ0 : ∀ i ∈ s, 0 ≤ μ i) (hμ1 : ∑ i ∈ s, μ i = 1)`. They can be unused. Optionally add a
  goods-clearing conjunct: Σ μ_i c_{i,t} + K_{t+1} = K_t^α.
- **Existence vs. uniqueness.** The theorem shows that the representative-agent prices and aggregate path *support* an
  equilibrium of the heterogeneous economy (existence). It does **not** show that every heterogeneous equilibrium has these
  prices or this aggregate path. No heterogeneous-CE predicate is even defined. The title "Heterogeneous-agent equilibrium =
  representative-agent equilibrium" and the header's "aggregates exactly to BrockMirman's planner ... whatever the initial
  wealth distribution" read as an equivalence. Fix: reword to "the representative-agent prices and aggregate path form an
  equilibrium of the heterogeneous economy". Alternatively, define `IsHetCE` and prove the iff (uniqueness follows from
  per-household strict concavity plus firm FOCs, but that is a separate theorem).
- Small point: `hk₀ : ∀ i` should be `∀ i ∈ s`, with the conclusion `∀ i ∈ s`. As written it demands k₀ ≥ 0 for
  households outside the economy.
- It is stated in sequence form, not as an RCE with the distribution as a state variable. That is fine, but "Gorman-type"
  aggregation is only illustrated, not formalised as a statement about the recursive state space.

## 6. Docstrings and header
- The header's description of Euler sufficiency, the RCE, uniqueness and relative wealth is accurate.
- Overclaims are listed in §5 (equivalence or uniqueness for the heterogeneous economy, and markets clearing without Σμ=1).
- Scope should add "households cannot borrow (a_{t+1} ≥ 0)".
- The header's "uniqueness" paragraph is accurate, but the suggested strengthening for g is in §4.

## Verdict summary
| Item | Verdict |
|---|---|
| hhOptimal_of_euler | OK (disclose no-borrowing) |
| IsRCE | OK / MINOR (docstring: sequence form, no borrowing) |
| isRCE_brockMirman | OK |
| isRCE_unique | OK; MINOR: could also pin down g |
| aggregate_capital | OK |
| relative_wealth_const | OK |
| heterogeneous_equilibrium | MINOR (borderline WRONG docstring): add μ≥0, Σμ=1; reword "=" to existence; ∀ i ∈ s |
| Header | MINOR: same overclaim; add no-borrowing |

## Round 2 (after fixes)

# Adversarial review, round 2: RecursiveCompetitive.lean + Frozen.lean

## 1. Round-1 findings
| Round-1 item | Status | Verdict |
|---|---|---|
| hhOptimal_of_euler: disclose no-borrowing | The docstring says "against all feasible, i.e. non-borrowing, plans". The header Scope says the same. | OK |
| IsRCE docstring: sequence form, no borrowing | Added at lines 110-112. The header Scope also says the value function is not constructed. | OK |
| isRCE_unique: pin down g off the diagonal | Declined. Scope now says "household policy is not shown to be unique off the diagonal". The docstring title is "uniqueness of the aggregate law and of prices", which matches the conclusion. Declining is reasonable. | OK |
| heterogeneous_equilibrium: μ ≥ 0, Σμ = 1 | Added as `_hμ` and `hμ1`. | OK |
| heterogeneous_equilibrium: equivalence overclaim | Reworded to "support an equilibrium ... (existence)". The docstring and the header both state that uniqueness is not claimed. | OK |
| ∀ i vs ∀ i ∈ s | `hk₀` and the optimality conjunct are now `∀ i ∈ s`. | OK |
| Goods-market conjunct (optional) | Added. | OK (checked below) |
| aggregate_capital: μ arbitrary | The docstring says μ is "nonnegative and summing to one in applications; only the mean condition ... is used". This is honest. | OK |
| Gorman-type wording | The header still says "a Gorman-type result". This is acceptable because the sentence now describes only existence and the aggregate path. | OK |

## 2. New problems from the changes?
### heterogeneous_equilibrium (strengthened): OK
- **Hypotheses are not vacuous.** Take s = {i}, μ_i = 1 and k₀ i = K₀ > 0. Then every hypothesis holds.
  `_hμ` is unused, which its name signals. Keeping it is fine because it is part of the economic setting (round-1 recommendation).
- **Quantifiers.** Optimality is required `∀ i ∈ s`. Market clearing is `∀ t`. Firm optimality is `∀ t` at
  (K_t, 1), and K_t > 0 by aggPath_pos. All are correct. Nothing is quantified over households outside s.
- **The goods-market conjunct is correct.** Write r_t, w_t for the representative-agent prices. Then
  Σ μ_i (r_t k_{i,t} + w_t − k_{i,t+1}) + K_{t+1} = r_t Σμ_i k_{i,t} + w_t Σμ_i − Σμ_i k_{i,t+1} + K_{t+1}
  = r_t K_t + w_t (by conjunct 2 at t and t+1, and Σμ = 1) = K_t^α (rental_mul_add_wage, K_t > 0).
  This genuinely uses hμ1, so the conjunct is provable and non-trivial. It is the L–S resource constraint with full depreciation.
- **Labour market.** Labour-market clearing is not a conjunct. It is exactly the hypothesis Σμ = 1 against the firm's L = 1,
  and the docstring says so. Acceptable.
- **Consistency with the literature.**
  - Chatterjee (1994) and Caselli–Ventura (2000): with homothetic or linear policies and a common slope, aggregates are
    independent of the distribution and relative wealth is constant (here because there is no labour-income heterogeneity). This matches.
  - L–S 12.6: the RCE uses sequence-form optimality, and this is disclosed.
  - SLP 4.15: the Euler/TVC sufficiency is time-varying, using F_x = r_t / c_t. This matches.
- `Ks` is written with `planOf` here, while aggregate_capital uses `aggPath`. Since `aggPath := planOf`, the two are definitionally equal, so this is harmless.
- **MINOR (cosmetic).** In the header at lines 42-44, a stray line break before "The\nwealth distribution persists" leaves a fragment. This is not a semantic issue.

### Others
Statements other than heterogeneous_equilibrium are unchanged from round 1 apart from docstrings. No new issues.

## 3. Frozen statements
Each library theorem's section variables are `{α β}` followed by `hα0 hα1 hβ0 hβ1`, all brought in by `include`, except where an `omit hα1 hβ1 in` applies.

| Frozen | Section variables | Body vs library | Verdict |
|---|---|---|---|
| frozen_rce_hhOptimal_of_euler | none (declared before `variable`) | identical | OK |
| frozen_rce_isRCE_brockMirman | hα0 hα1 hβ0 hβ1 | identical | OK |
| frozen_rce_isRCE_unique | hα0 hα1 hβ0 hβ1 (included, not omitted) | identical | OK |
| frozen_rce_aggregate_capital | hα0 hβ0 (omit hα1 hβ1) | identical | OK |
| frozen_rce_relative_wealth_const | hα0 hβ0 (omit hα1 hβ1) | identical | OK |
| frozen_rce_heterogeneous_equilibrium | hα0 hα1 hβ0 hβ1 | identical, including `_hμ`, `hμ1`, `∀ i ∈ s` and all 4 conjuncts | OK |

- **Argument order.** Every application passes the arguments in the library's order: section variables first, then the theorem's own binders.
- **Strength.** No frozen statement is weaker than its library theorem. Each has exactly the same hypotheses and conclusion.

## Verdict summary
| Item | Verdict |
|---|---|
| hhOptimal_of_euler | OK |
| IsRCE | OK |
| isRCE_brockMirman | OK |
| isRCE_unique | OK (off-diagonal g uniqueness declined and disclosed) |
| aggregate_capital | OK |
| relative_wealth_const | OK |
| heterogeneous_equilibrium | OK |
| Header / docstrings | OK; MINOR cosmetic line break at lines 42-44 |
| Frozen.lean (all 6) | OK |

No WRONG findings.
