# Review: mean field games with forbidden transitions (Macro/MFG/Forbidden)

Disposition: two context-isolated adversarial rounds; no statement WRONG. Round 1 (pass with should-fix): J_penalize was not frozen (fixed); added penalty_exact_iff (both directions of exactness), isConstrainedEquilibrium_true_iff and face_true (reduction to the unconstrained notion), constrained Lasry–Lions uniqueness (constrained_sum_nonpos, constrained_common_path, exists_unique_constrained_path), not_exists_constrained_equilibrium, the one-way road example oneWay_constrained where the constraint binds, a docstring note relating the notion to literal +∞ costs; exists_common_bound moved out of Game. Round 2 (pass, no must-fix): the +∞ paragraph and the necessity claim were narrowed (Respects at unreached states is harmless only when every (t, x) has an allowed move; necessity is for IsConstrainedEquilibrium, not for the +∞ model); added constrained_lasryLions (strict F, monotone G). Not done: an equilibrium-level exactness corollary (the policy-level penalty_exact_iff and exists_constrained_equilibrium cover it), a crowd-averse version of the example (oneWay has no mean-field interaction; it only shows the constraint binds), and dropping the redundant `ht` in convexOn_penalize.

Reverifiers: #print axioms standard only (39 frozen); leanchecker exit 0; nanoda clean (32100 decls). Blueprint sec:mfg_forbidden builds, 0 undefined references, all \lean names checked.

## Round 1
# Review: `MFG/Forbidden.lean` (forbidden transitions / exact penalty)

**Verdict: PASS with should-fix** (one must-fix in the frozen file, no false or vacuous headline statement).

Scope read: `Forbidden.lean`, `Frozen.lean`, context `LasryLions.lean`, `Bellman.lean`,
`ExistenceWeak.lean` (proofs stripped). `distSet` is not shown in these files; I take it to be
`{p | IsDist p}` as the docstrings and `ExistenceWeak` use it.

## Overall assessment

* The modelling of `+∞` costs is sound: `L t x` only has to be continuous and convex on
  `face A t x`, and every cost of a policy that `Respects A` (`J`, `controlCost`) evaluates `L t x`
  only at rows in the face and only at dates `t < T`. So the values of `L` off the face are never
  read on the constrained side. `J_penalize` / `cost_penalize` confirm this, since they need only
  `Respects`, not admissibility.
* Dates are right. `Respects` and `hA` quantify `t < T`, which are exactly the dates where rows are
  used (`J`, `controlCost` use `range T`). `face` is defined for all `t` but is used only for `t < T`.
* `IsConstrainedEquilibrium` is a faithful (slightly refined) version of the extended-real notion.
  Under the `0·∞ = 0` convention, a competitor that uses a forbidden move only at states of zero
  mass has finite cost, equal to the cost of its redirected version. So restricting competitors to
  `Respects` policies loses nothing. Requiring `α` itself to respect `A` at unreached states is
  stronger than the `+∞` model needs, and existence of the stronger object is the stronger result.
  No lemma links the two models, though (see S4).
* `penalty_exact` has the right quantifier order (`∃ K₀, ∀ K > K₀, ∀ α m`), so the threshold is
  uniform in the path, as the docstring claims. The claim is plausible and the proof sketch is sound:
  * Bellman optimality bounds the continuation above by the cost of a respecting policy, which does
    not depend on `K`.
  * `K ≥ 0` and compactness of the face bound it below.
  * `F` continuous on the compact simplex gives uniformity over `m`.

  Using the Bellman notion (not population optimality) is necessary. With `IsEquilibrium` only,
  rows at unreached states could use forbidden moves and `Respects` (which covers all `x`) would fail.
* The penalty is not Bertsekas' pure ℓ¹ penalty `f(p) + K·dist(p, face)`. Here `L` is first
  extended by `L ∘ redirect`, because `L` has no meaning off the face. The docstring states this.
  Calling it "exact penalty" is fair. The converse half of exactness is missing (S1).
* `Frozen.lean` matches `Forbidden.lean` statement for statement, except that **`J_penalize` is not
  frozen** (M1). `flow_penalize` binds `t` explicitly in Frozen and uses `∀ t` in the library, which
  is equivalent. The definition pins are faithful and complete:
  * the values of `forbMass` and `redirect`
  * `face` by `rfl`
  * `Respects` by `Iff.rfl`
  * all four fields of `IsConstrainedEquilibrium`
  * the fields `T`, `m₀`, `F`, `G` and `L` of `penalize`

## Per-statement table

| Name | Verdict | Note |
|---|---|---|
| `forbMass` (def) | OK | Linear map Σ_{¬A y} p y; pinned in Frozen. |
| `redirect` (def) | OK | Keeps allowed entries and puts forbidden mass on `y₀`; linear; pinned. |
| `forbMass_apply`, `redirect_apply` | OK | Unfolding lemmas. |
| `forbMass_eq_zero` | OK | Correct. |
| `forbMass_nonneg` | OK | Correct. |
| `le_forbMass` | OK | Correct, needs `p ≥ 0`. |
| `redirect_eq_self` | OK | Correct; needs no `A y₀`. |
| `forbMass_redirect` | OK | Correct; needs `A y₀`. |
| `sum_redirect_mul` | OK | Exact identity. |
| `sum_redirect_mul_le` | OK | Change is Σ_{¬A} p_y (W y₀ − W y) ≤ 2C·f; `p ≥ 0` is enough. |
| `face` (def) | OK | Simplex ∩ {no forbidden mass}; convex and compact; right notion. |
| `Respects` (def) | OK | `t < T`, all `x` (reached or not). Same as "admissible rows lie in the face". |
| `IsConstrainedEquilibrium` (def) | OK | Population optimality among respecting admissible policies; see the assessment for the link to `+∞`. |
| `penalize` (def) | OK | `L∘redirect + K·forbMass` for `t < T`, 0 after; `T, m₀, F, G` unchanged. |
| `isCompact_face`, `face_subset` | OK | Correct. |
| `redirect_mem_face` | OK | Correct, given `A t x y₀`. |
| `penalize_L`, `penalize_L_of_zero` | OK | Correct, for `t < T`. |
| `J_congr` | OK | General congruence; correct quantifier on `t ≥ t₀`, including `t ≥ T`. |
| `flow_penalize` | OK | Correct (`m₀` unchanged). Binder form differs from Frozen (cosmetic). |
| `J_penalize` | ISSUE | Statement is correct (needs only `Respects`). **Not in `Frozen.lean`** although the module docstring lists it as a result. |
| `cost_penalize` | OK | Correct. |
| `J_ge_of_bound`, `J_le_of_bound` | OK | Correct helper bounds; the `n = T − t` induction form is awkward but harmless. |
| `exists_common_bound` | OK | Generic finite-max lemma, true. Placed in `namespace Game`, which is odd (cosmetic). |
| `penalty_exact` | OK | Right quantifier order, uniform in `m`; hypotheses are minimal and natural. Gives only one direction of exactness (S1). |
| `exists_constrained_equilibrium` | OK | Hypotheses natural and satisfiable (`A ≡ True` gives back `exists_bellman_equilibrium_of_simplex`). Conclusion includes constrained Bellman optimality at every `t ≤ T` and `x`, as the docstring says. |
| `not_respects_of_empty` | OK | True. It supports "necessary" only indirectly (S5). |
| Frozen def pin `frozen_mfgf_defs` | OK | Pins all definitions faithfully. |

## Must-fix

1. **Freeze `J_penalize`.** The module docstring lists `J_penalize` among the results, and the
   existence proof relies on it. It is absent from `Frozen.lean`, so the statement could change
   without the frozen file breaking. Add:
   ```lean
   theorem frozen_mfgf_J_penalize {A : ℕ → X → X → Prop} {y₀ : ℕ → X → X} {K : ℝ}
       {β : Policy X} (hβ : g.Respects A β) (m : ℕ → X → ℝ) (t : ℕ) (x : X) :
       (g.penalize A y₀ K).J β m t x = g.J β m t x :=
     Econ.MFG.Game.J_penalize hβ m t x
   ```

## Should-fix

1. **State both directions of exactness.** In Bertsekas, exactness means the penalized and
   constrained problems have the same minimisers. `penalty_exact` proves only "penalized-optimal ⇒
   respects". The converse also holds for `K > K₀` and is cheap to prove from the existing lemmas.
   It is what a referee expects from an "exact penalty" theorem. Suggested restatement:
   ```lean
   theorem penalty_exact_iff ... :
     ∃ K₀, ∀ K > K₀, ∀ α m, (∀ t ≤ g.T, m t ∈ g.distSet) →
       ((g.penalize A y₀ K).IsBellmanOptimal α m ↔
         α.Admissible ∧ g.Respects A α ∧ ∀ t ≤ g.T, ∀ x, ∀ β : Policy X,
           β.Admissible → g.Respects A β → g.J α m t x ≤ g.J β m t x)
   ```
   An equilibrium-level corollary would also help: for `K > K₀`, Bellman equilibria of
   `g.penalize A y₀ K` are exactly the constrained-Bellman equilibria of `g`. (The `→` direction
   additionally needs `hLc`/`hy₀`, as in `penalty_exact`.)
2. **Reduction to the unconstrained case.** Add `isConstrainedEquilibrium_true :
   g.IsConstrainedEquilibrium (fun _ _ _ => True) α m ↔ g.IsEquilibrium α m`, and note that
   `face (fun _ _ _ => True) t x = g.distSet`. This shows the new notion extends the old one.
3. **Lasry–Lions uniqueness for constrained equilibria.** The duality argument in
   `lasryLions_sum_nonpos` uses only that each equilibrium policy is a competitor admissible for the
   other. That still holds here, because both respect `A`. Add `lasryLions_constrained`: if each
   `F t` (`t < T`) is strictly monotone and `G` is monotone, then
   `IsConstrainedEquilibrium A α m → IsConstrainedEquilibrium A α' m' → ∀ t < g.T, m t = m' t`.
   Also add the `≤ T` version when `G` is strictly monotone. Combined with existence this gives
   `exists_unique_path_constrained`, the analogue of `exists_unique_path_of_simplex`.
4. **Bridge to the literal `+∞` model.** Optionally define
   `Lbar t x p : EReal := if p ∈ face A t x then L t x p else ⊤` and the extended-real cost. Then
   show that, for admissible `β`, the extended cost is finite iff `β` respects `A` at reached states,
   and that it equals `g.cost (redirectPolicy β) m` there. Without this, the claim that "values of L
   elsewhere stand for `+∞`" is justified only informally. At least add a docstring sentence on the
   `0·∞ = 0` convention and on why `Respects` at unreached states is a harmless refinement.
5. **Make the necessity claim literal.** `not_respects_of_empty` says that no policy respects `A`.
   The docstring claims the hypothesis is necessary for existence. State that directly:
   `(∃ t < g.T, ∃ x, ∀ y, ¬ A t x y) → ¬ ∃ α m, g.IsConstrainedEquilibrium A α m`. It is a one-line
   corollary, using `admissible` and `respects`.
6. **Add a non-vacuity example with a genuinely forbidden move.** Example: on `Fin 2`, take a
   one-way road `A t x y := x = 0 ∨ y = 1` (state 1 is absorbing), `L = 0`, and a crowd-averse `F`.
   Exhibit a constrained equilibrium that is *not* an unconstrained equilibrium, which shows the
   constraint binds. As it stands, nothing shows that the forbidden case differs from `A ≡ True`.
7. **Cosmetic.**
   * Move `exists_common_bound` out of `namespace Game`.
   * Align the binder form of `flow_penalize` (`(t : ℕ)`) with Frozen.
   * In the `penalty_exact` docstring, say that `K₀` is uniform over all distribution paths and all
     Bellman-optimal policies. The statement proves this, but the theorem docstring says only
     "there is a threshold".
   * The module docstring says the threshold "depends only on bounds for L, F, G". That is a proof
     remark, not something the statement says; reword it to "is independent of the path".

## Round 2
# Review (round 2): `MFG/Forbidden.lean` (forbidden transitions / exact penalty)

**Verdict: PASS with should-fix.** No must-fix. Every round-1 must-fix and substantive should-fix
was addressed except the `G`-merely-monotone uniqueness variant. No new statement is false, vacuous
or wrongly quantified. One docstring paragraph (literal `+∞` costs) overstates what is harmless.

Scope read: `Forbidden.lean`, `Frozen.lean`, context `LasryLions.lean`, `Bellman.lean`,
`ExistenceWeak.lean` (proofs stripped), and `REVIEW-round1.md`.

## Frozen file

* Every theorem in `Forbidden.lean` (36 of them) has a `frozen_mfgf_*` copy. A whitespace-normalised
  comparison found the statements identical, including the new ones (`J_penalize`,
  `penalty_exact_iff`, `continuousOn_penalize`, `convexOn_penalize`, `isConstrainedEquilibrium_true_iff`,
  `constrained_sum_nonpos`, `constrained_common_path`, `face_true`, `exists_unique_constrained_path`,
  `not_exists_constrained_equilibrium`, `oneWay_cost`, `oneWay_flow_stay`, `oneWay_constrained`).
* `frozen_mfgf_defs` still pins `forbMass`, `redirect`, `face`, `Respects`, all four fields of
  `IsConstrainedEquilibrium`, and `T`, `m₀`, `F`, `G`, `L` of `penalize`. These are faithful.
* The new `frozen_mfgf_oneWay_defs` pins `T`, `m₀`, `L`, `F`, `G` of `oneWay`, and `oneWayA`. These
  are faithful; only the proof field `m₀_dist` is left out, which is irrelevant.

## Round-1 items

| # | Item | Status | Note |
|---|---|---|---|
| M1 | Freeze `J_penalize` | **Fixed** | `frozen_mfgf_J_penalize`, verbatim. |
| S1 | Both directions of exactness | **Fixed** | `penalty_exact_iff` has exactly the suggested form. The optional equilibrium-level corollary is absent (see should-fix 3). |
| S2 | Reduction to `A ≡ True` | **Fixed** | `isConstrainedEquilibrium_true_iff` and `face_true`. |
| S3 | Constrained Lasry–Lions | **Mostly fixed** | Added `constrained_sum_nonpos`, `constrained_common_path` (F and G strict, `t ≤ T`) and `exists_unique_constrained_path`. The variant with `G` merely `Monotone'` and `t < T` (analogue of `lasryLions`) is missing, and nothing says why. |
| S4 | Bridge to literal `+∞` | **Addressed by docstring** | The module paragraph "Relation to literal `+∞` costs" explains `0·∞ = 0` and unreached states. That is acceptable as a justified omission of a formal bridge. One claim in it is too strong (should-fix 1). |
| S5 | Literal necessity | **Fixed** | `not_exists_constrained_equilibrium`. |
| S6 | Non-vacuity with a binding constraint | **Fixed** | `oneWay_constrained`. It is correct, but there is no mean-field interaction in it (should-fix 4). |
| S7 | Cosmetic | **Fixed** | `exists_common_bound` is out of `Game`. The `flow_penalize` binder is aligned. The `penalty_exact` docstring states that `K₀` is uniform over paths. The module docstring says "independent of the path", but keeps the proof aside "(built from bounds on L, F, G)", which is harmless. |

## New statements

| Name | Verdict | Note |
|---|---|---|
| `continuousOn_penalize` | OK | `redirect` maps the simplex into the face (by `hy₀`), and it is linear and continuous. So `L ∘ redirect` is continuous on the simplex, and so is the added `K·forbMass` term. At `t ≥ T` the cost is `0`. True for every `t`. |
| `convexOn_penalize` | OK | Convex `L` on the face composed with a linear map that sends the simplex into the face, plus a linear term. `ht` is redundant, since `L = 0` for `t ≥ T` (cosmetic). |
| `penalty_exact_iff` | OK | Quantifiers are `∃ K₀ ∀ K > K₀ ∀ α m`, so `K₀` is uniform. (→): by `penalty_exact` the policy `α` respects `A`. `J_penalize` then turns penalized optimality into constrained optimality in `g`. (←): take a penalized Bellman-optimal `α*`. It exists by `continuousOn_penalize` and `exists_isBellmanOptimal`, and it respects `A`. Then `J^K α = J α ≤ J α* = J^K α* ≤ J^K β` for every admissible `β`. True. The right-hand side is not vacuous, by the same `α*`. The docstring matches. |
| `isConstrainedEquilibrium_true_iff` | OK | With `A ≡ True`, `Respects` holds trivially, so the fields reduce to those of `IsEquilibrium`. True. |
| `face_true` | OK | Trivial and true. |
| `constrained_sum_nonpos` | OK | Each equilibrium policy is an admissible, respecting competitor for the other, so the duality argument goes through. It uses consistency only on `t ≤ T`. True. |
| `constrained_common_path` | OK | Strict monotonicity needs `IsDist (m t)`, which follows from consistency and `flow_isDist`. Each term is `≥ 0` and the sum is `≤ 0`, so all terms are `0`. Conclusion `∀ t ≤ T`. The docstring says "up to the horizon", which matches. |
| `exists_unique_constrained_path` | OK | Same shape as `exists_unique_path_of_simplex`. Hypotheses are satisfiable (e.g. `F t m x = m x`, `G m x = m x`). |
| `not_exists_constrained_equilibrium` | OK | An admissible `α` has `α t x` summing to `1`, but respecting `A` forces every entry to `0`. True. Necessary for the Lean notion; see should-fix 1 for the `+∞` model. |
| `oneWay`, `oneWayA` | OK | `x = 0 ∨ y = 1`: from 0 every move is allowed, from 1 only staying. The docstring is accurate. |
| `oneWay_cost` | OK | `L = F = 0`, `T = 1`, and the cost is `flow 1 (1) = ½β₀(0,1) + ½β₀(1,1)`. Correct and independent of `m`. |
| `oneWay_flow_stay` | OK | `stay` keeps the uniform distribution. |
| `oneWay_constrained` | OK | `stay` respects `A`. Any respecting `β` has `β 0 1 1 = 1`, so its cost is `≥ ½ =` the cost of `stay`, and `stay` is a constrained equilibrium. Every constrained equilibrium has cost `≥ ½`, while moving everyone to 0 costs `0`, so none is an unconstrained equilibrium. True, and the constraint really binds. |
| Module docstring, `+∞` paragraph | ISSUE (should-fix 1) | See below. |

## Must-fix

None.

## Should-fix

1. **Qualify the "literal `+∞` costs" paragraph and the necessity claim.**
   * The paragraph says that requiring `Respects` at unreached states "is harmless", because any
     finite-cost policy can be changed at unreached states into one that respects `A`. That works
     only if every `(t, x)` with `t < T` has an allowed move (`hA`). Counterexample: a state `x`
     that is never reached (e.g. `m₀ x = 0`, and every move into `x` is forbidden) and has no
     allowed move out of it. In the `+∞` model with `0·∞ = 0`, equilibria exist. Yet
     `not_exists_constrained_equilibrium` says there is no `IsConstrainedEquilibrium`.
   * For the same reason, "The nonemptiness hypothesis is necessary" (Scope) holds for the Lean
     notion, not for the `+∞` model. In that model, only nonemptiness at reachable states matters.
   * Fix: add "given an allowed move at every `(t, x)`, `t < T`" to the harmlessness sentence, and
     "for `IsConstrainedEquilibrium`" to the necessity sentence. Also write "an admissible policy"
     in "a policy has finite population cost iff …".
2. **Constrained `lasryLions` with `G` only monotone.** Round-1 S3 asked for the analogue of
   `lasryLions`: `F t` strictly monotone and `G` `Monotone'` give `∀ t < T, m t = m' t`. It is not
   stated and no docstring explains why. It is cheap to prove from `constrained_sum_nonpos`. Either
   add it or say in the module docstring that only the strict-`G` version is provided.
   Optionally, also add the analogue of `lasryLions_common_path`'s second half: `α'` is a
   constrained best response to `m`.
3. **Optional equilibrium-level exactness corollary.** For `K > K₀`, `(α, m)` would be a
   Bellman-optimal equilibrium of `g.penalize A y₀ K` iff it is a constrained equilibrium of `g`
   whose `α` is constrained-Bellman-optimal. This follows from `penalty_exact_iff`,
   `flow_penalize`, `cost_penalize` and `cost_eq_sum_J`. Stating it would make "the equilibria of
   the penalized game are the constrained equilibria" a theorem rather than a remark in the Proof
   paragraph.
4. **Example has no mean-field interaction.** In `oneWay`, `F = 0` and `G` does not depend on `m`,
   so the example is a single-agent control problem. It does show that the constraint binds, which
   was the round-1 request. A crowd-averse variant would show the binding constraint inside a
   genuine equilibrium (e.g. `G m x = m x + [x = 1]`, or `F t m x = m x` with `T = 2`). Low priority.
5. **Cosmetic.** Drop the redundant `ht` in `convexOn_penalize`, or note that it is only for
   symmetry with the existence hypotheses.
