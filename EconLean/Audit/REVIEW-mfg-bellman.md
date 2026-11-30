# Review record: Bellman-optimal MFG equilibria (Macro/MFG/Bellman.lean)

Context-isolated adversarial review, two rounds, 2026-11-30. Nothing WRONG. Frozen statements: Audit/Statements/MFGBellman.lean (frozen_mfgb_*, 14, including unfolding lemmas for J, V, bellObj, gap, IsBellmanOptimal). Reverifiers: standard axioms, leanchecker exit 0, nanoda no typechecker errors.

Disposition: round-1 MINOR points all fixed (admissibility in IsBellmanOptimal, V_le_J, exists_isBellmanOptimal, fixed-path qualification, unfolding lemmas frozen). Round 2: bellObj/gap unfoldings frozen; continuity of F on all of X → ℝ is inherited from MFG/Existence and disclosed there.

## Round 1

# Adversarial review: `Macro/MFG/Bellman.lean` (statements only)

Reference points: Gomes–Mohr–Souza (2010) §2 (agents choose transition rows
P, Bellman `V^n_i = min_P { c_i(m, P) + Σ_j P_ij V^{n+1}_j }` at *every* state);
Puterman Ch. 4 (finite-horizon backward induction, Markov sufficiency);
subgame perfection / sequential rationality.

Verdict: **no WRONG findings.** Statements are faithful, non-vacuous, and Frozen.lean matches the library verbatim.

## Definitions

| Item | Class | Notes |
|---|---|---|
| `J` (cost-to-go) | OK | For `t < T`: `F t (m t) x + L t x (β t x) + Σ_y β t x y · J(t+1) y`; for `t ≥ T`: `G (m T) x`. This matches `cost = controlCost + envCost` term for term (`F` and `L` paid at dates `0..T-1`, `G(m_T)` at `T`), and `cost_eq_sum_J` / `sum_flow_mul_J` tie the two. Using `m T` (not `m t`) for `t > T` is a harmless convention: the value is constant past the horizon. |
| `bellObj`, `V` | OK | This is the standard one-step Bellman operator over the simplex (GMS's `P ∈ simplex`). `sInf` on ℝ falls back to the junk value 0 when the image is empty or unbounded below. That cannot happen here: every theorem that gives `V` meaning assumes `hLc` (continuity on the compact `distSet`) and `Nonempty X`, which is derivable for any `Game` via `m₀_dist`. So the image is nonempty and compact, and the infimum is attained (`exists_isLeast_bellObj`). `V` is not even evaluated on junk in practice. |
| `IsBellmanOptimal` | OK / MINOR | `∀ t ≤ T, ∀ x, ∀ β admissible, J α m t x ≤ J β m t x` is optimality from every date and state, reached or not, against the frozen path `m`. This is sequential rationality, and it is GMS's own equilibrium notion (Bellman at all states). Comparing with whole policies `β` is right, because `J β t x` depends only on the rows of `β` at dates `≥ t`. The restriction to Markov deviations is harmless (Puterman: Markov policies suffice in finite-horizon MDPs, and randomisation is already built in because the control *is* the row). MINOR: the definition does not require `α` itself to be admissible, so a non-admissible `α` (say, with negative row entries) might satisfy it vacuously-badly. Every headline use pairs it with `IsEquilibrium`, which does include admissibility, so no stated result is affected. |
| `gap` | OK | Gap is measured against `V(t+1)`, not `J α (t+1)`, so `gap = 0` really means "row attains the Bellman minimum". This is the right quantity for the performance-difference identity. |

## Theorems

| Theorem | Class | Notes |
|---|---|---|
| `J_ge_V` | OK / MINOR | `∀ n t, g.T - t = n → ...`: here `n` is universally quantified and determined by `t`, so the statement is logically equivalent to `∀ t x, V ≤ J β`. It does cover `t > T` (there `T - t = 0` in ℕ, and both sides equal `G(m T) x`, so the claim is true and not vacuous). MINOR: the `n` is an induction-scaffolding artefact that leaks into the frozen headline. `∀ t x, ...` would read cleaner. |
| `cost_eq_sum_J` | OK | It holds for arbitrary (even non-admissible) `β` and arbitrary `m`, as expected from linearity. |
| `exists_bellmanOptimal` | OK | Gives an admissible `α` with `J α = V` on `t ≤ T`. Together with `J_ge_V` this yields `IsBellmanOptimal`. MINOR: it does not state `IsBellmanOptimal α m` directly. |
| `sum_flow_mul_J`, `sum_flow_mul_J_sub_V` | OK | Same `∀ n t, T - t = n` pattern, guarded by `t ≤ T`, so the statements are meaningful. |
| `gap_nonneg`, `flow_mul_gap_eq_zero` | OK | Equilibrium (population optimality) ⇒ zero gap at every reached `(t, x)`, `t < T`. This is the correct and nontrivial content. |
| `refine_equilibrium` | OK | Its last clause, `∀ t x, flow α t x ≠ 0 → α' t x = α t x`, says exactly that rows at reached states are kept, i.e. "changed only at unreached states". It quantifies over all `t`, including `t ≥ T`, where rows are cost-irrelevant. That makes it stronger than needed but still satisfiable (keep those rows). Since `IsEquilibrium α' m` forces `flow α' = m = flow α` on `t ≤ T`, "reached" means the same under `α` and `α'`. The statement is not vacuous (`α` need not be Bellman-optimal), and it is true by the gap argument plus backward induction. |
| `exists_bellman_equilibrium` | OK | Uses the same hypotheses as `exists_equilibrium`, and they are satisfiable (`example₁` meets them). The conclusion is a genuinely stronger equilibrium notion. |

## Docstrings

- MINOR (terminology): "subgame-perfect" here means individual sequential rationality *against the fixed equilibrium path `m`*. It does not mean robustness to off-path population distributions (a closed-loop / master-equation "Markov perfect" MFE, where policies depend on `m`). This is standard in GMS-style MFG and the docstrings explain it ("optimal for an individual starting anywhere"), but a reader from the dynamic-games literature could read more into the word. Suggest "sequentially rational (subgame-perfect for the individual, path held fixed)".
- OK: "V … the least such cost-to-go" is justified by `J_ge_V` + `exists_bellmanOptimal`.
- OK: "Only continuity of each `L t x` … is used here": the convexity and continuity of `F`/`G` enter only through `exists_equilibrium`, and the module docstring says so.

## Frozen.lean

OK. All six frozen statements match the library character for character in binders, hypotheses and conclusions, including the absence of `[Nonempty X]` on `flow_mul_gap_eq_zero`/`refine_equilibrium`.
MINOR: definitions (`J`, `V`, `IsBellmanOptimal`, `gap`) are not frozen. Weakening one of them, for example making `IsBellmanOptimal` quantify only over reached states, would not break Frozen.lean. Consider freezing an unfolding lemma such as `IsBellmanOptimal α m ↔ ∀ t ≤ T, ∀ x, ∀ β, β.Admissible → J α m t x ≤ J β m t x`, plus `J_of_lt`/`V_of_lt`.

## Round 2

# Adversarial review, round 2: `Macro/MFG/Bellman.lean` (statements only)

References: Gomes–Mohr–Souza (2010) §2, where the Bellman equation over transition rows in the simplex holds at every state; Puterman Ch. 4, finite-horizon backward induction with Markov sufficiency.

**Verdict: no WRONG findings.** The round-1 MINOR points have been addressed. Two small residual MINORs remain.

## Independent check of the definitions

| Item | Class | Notes |
|---|---|---|
| `J` | OK | For `t < T`, `J` is `F t (m t) x + L t x (β t x) + Σ_y β t x y · J(t+1) y`. From `T` on it is `G (m T) x`. This matches `cost = controlCost + envCost` term by term: `F` and `L` are paid at dates `0..T-1` and `G(m_T)` at `T`. `cost_eq_sum_J` confirms the match. Using `m T` for `t > T` is a harmless convention. |
| `bellObj`, `V` | OK | `V` is the standard Bellman operator, an inf over the simplex `distSet`. The junk `sInf` value (empty or unbounded image) is never reached under `hLc`, because `distSet` is compact and nonempty (`Nonempty X` follows from `m₀_dist`; see `nonempty_of_game`). Every meaningful theorem about `V` assumes `hLc`. |
| `IsBellmanOptimal` | OK | This is admissibility plus optimality from every `t ≤ T` and every state against all admissible Markov `β`, with the path held fixed. That is GMS's notion. Markov deviations suffice (Puterman), and randomisation is built in because the control is the row itself. |
| `gap` | OK | The gap is measured against `V(t+1)`, which is the correct quantity for the performance-difference identity. |

## Independent check of the theorems

| Theorem | Class | Notes |
|---|---|---|
| `V_le_J` | OK | `∀ t x` for every admissible `β`. For `t > T` the claim is trivially true, since both sides are equal. |
| `exists_bellmanOptimal`, `exists_isBellmanOptimal` | OK | Both are non-vacuous. Their hypothesis `hLc` is satisfiable, for example by `example₁`. |
| `cost_eq_sum_J`, `sum_flow_mul_J`, `sum_flow_mul_J_sub_V` | OK | These are correct linear identities. The last two keep the `∀ n t, T - t = n` scaffolding, but they are not frozen and they are guarded by `t ≤ T`. |
| `gap_nonneg`, `flow_mul_gap_eq_zero` | OK | These state the correct content: population optimality implies a zero Bellman gap at every reached `(t, x)` with `t < T`. |
| `refine_equilibrium` | OK | "Reached" means `flow α t x ≠ 0`, and flows are nonnegative under admissibility. Equilibrium consistency forces `flow α' = flow α` on `t ≤ T`. The statement is non-vacuous, because `α` itself need not be Bellman-optimal. |
| `exists_bellman_equilibrium` | OK | It has the same hypotheses as `exists_equilibrium` and a strictly stronger conclusion. |

## Status of the round-1 MINOR points

1. *`IsBellmanOptimal` did not require `α` to be admissible.* **Addressed**: `α.Admissible` is now the first conjunct.
2. *The `n` scaffolding in `J_ge_V` leaked into the frozen headline.* **Addressed**: the clean `V_le_J` (`∀ t x`) has been added and frozen. `J_ge_V` is no longer frozen.
3. *`exists_bellmanOptimal` did not state `IsBellmanOptimal`.* **Addressed**: `exists_isBellmanOptimal` has been added and frozen.
4. *The term "subgame-perfect" could overclaim.* **Addressed**: the module docstring and the `IsBellmanOptimal` docstring now say "path held fixed; not robustness to off-path population distributions". The docstring of `exists_bellman_equilibrium` still says "(subgame-perfect)", but it immediately glosses this as optimality for an individual. Acceptable.
5. *Definitions were not pinned in `Frozen.lean`.* **Mostly addressed**: `J_of_lt`, `J_of_ge`, `V_of_lt`, `V_of_ge` and `isBellmanOptimal_iff` are now frozen, with explicit right-hand sides.

## Residual findings

- MINOR: `bellObj` and `gap` are still not pinned. `V_of_lt` is stated in terms of `bellObj`, and `flow_mul_gap_eq_zero` in terms of `gap`, so redefining either one would change what those frozen statements mean without breaking compilation. Low impact: the headline results (`refine_equilibrium`, `exists_bellman_equilibrium`, `exists_isBellmanOptimal`) depend only on `J`, `IsBellmanOptimal` and `IsEquilibrium`, and `J` and `IsBellmanOptimal` are pinned. Suggested fix: freeze `bellObj m t x W p = F t (m t) x + L t x p + Σ p y W y` and the `gap` unfolding (both hold by `rfl`).
- MINOR (inherited from `Existence`): `hF : ∀ t, Continuous (g.F t)` requires continuity on all of `X → ℝ`, not just on the simplex. This is slightly stronger than the canonical assumption, but it is satisfiable and does not affect correctness.

## Frozen.lean

OK. All 12 frozen statements match the library verbatim in binders, hypotheses and conclusions.
