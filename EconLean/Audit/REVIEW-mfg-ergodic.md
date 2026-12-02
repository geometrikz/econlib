# Review: ergodic mean field equilibria (Macro/MFG/Ergodic), batch B19

Disposition: two context-isolated adversarial rounds; no formal statement WRONG and no must-fix in either round. Round 1 (pass with should-fix): Inv is exactly the feasible set of Manne's average-reward LP; existence via Kakutani (Inv nonempty compact convex, argmax convex/nonempty, closed graph) re-derived; the Lasry–Lions inequality in marg_unique (private terms cancel, strict monotonicity forces equal marginals) re-derived; congestion example (unique distribution (1/2,1/2), off-centre marginals lose by p(2p−1)) and coordination counterexample checked. Should-fixes applied: Scope documents that maximizing over all of Inv is a refinement in multichain MDPs and the standard notion when communicating; docstring name fixed (coordAt_eq); hypotheses over all m : X → ℝ documented as a convenience. Round 2 (PASS): all items fixed; nits applied (Puterman §9.3 cited; "communicating MDP" wording).

Reverifiers: #print axioms standard only (19 frozen statements, all [propext, Classical.choice, Quot.sound]); leanchecker exit 0; nanoda clean (30959 decls). Full `lake build` clean (9024 jobs). Blueprint sec:mfg_ergodic builds, 0 undefined references, all \lean names checked.

## Round 1

**Verdict: PASS with should-fix**

Subject: `out/Ergodic.lean` (namespace `Econ.ErgMFG`), imports `StatMFG.SA`, `StatMFG.marg`.

## Re-derivations

**Equilibrium notion vs. the LP (Manne / Puterman §8.8, §9.3).** `Inv` is exactly the
feasible set of the average-reward primal LP: `ρ ≥ 0`, `Σρ = 1`,
`Σ_{x,a} ρ(x,a) P(x,a,y) = Σ_a ρ(y,a)`. `payoff m ·` is the LP objective. Its maximum over
`Inv` equals `max_x g*(x)`, the best optimal gain over all initial states. This holds in the
multichain case as well, because the extreme points of `Inv` are invariant measures on
single recurrent classes of deterministic stationary policies.
- Unichain (the Lasry–Lions setting, where the diffusion is nondegenerate): the LP value
  is the optimal gain from every state, so `IsErgodicEq` is the usual ergodic MFG
  equilibrium written as a Jovanovic–Rosenthal distributional equilibrium.
- Multichain: if `ρ` attains the LP maximum, then `ρ` is a mixture of class-extremal
  invariant measures, and every class with positive weight attains `max_x g*(x)`. So every
  agent in the support is individually Cesàro-optimal. The converse fails. A population
  sitting in a closed class with lower gain, which it cannot leave, is individually
  optimal but is not an `IsErgodicEq`. The notion is therefore a **refinement** (it is
  stronger than per-state optimality). Existence still holds, so nothing is vacuous, but
  the docstring should say so (see Should-fix 1).
- Off-support behaviour is unrestricted, as in JR's a.e. optimality. The criterion is
  gain only, not bias (the Scope section says so).

**Existence (Kakutani).** The set is `s = Inv`.
- Convex: the constraints are linear.
- Closed: by continuity. Compact: it is a closed subset of the compact `SA`.
- Nonempty: fix `a₀`. The matrix `M x y = P x a₀ y` is stochastic, so it has an invariant
  `π`. Then `ρ(x,a) = [a = a₀] π x` lies in `Inv`. This needs `Nonempty X`, since
  `SA` is empty when `X` is empty, and `Nonempty A`. Both are hypotheses. ✓
- `best ρ ⊆ Inv`. It is nonempty because the linear (hence continuous) objective attains
  its maximum on a compact nonempty set. It is convex because it is the argmax of a
  linear functional over a convex set.
- Closed graph: the set is `{(ρ,ρ') | ρ,ρ' ∈ Inv, ∀σ∈Inv, payoff(marg ρ)σ ≤ payoff(marg ρ)ρ'}`.
  This is an intersection of closed sets, because `(ρ,ρ') ↦ payoff(marg ρ) ρ'` is jointly
  continuous by `r_cont ∘ marg`. A fixed point `ρ ∈ best ρ` is exactly `IsErgodicEq ρ`. ✓

**Lasry–Lions (`marg_unique`).** Write `m = marg ρ` and `m' = marg ρ'`. Equilibrium gives
`payoff_m ρ ≥ payoff_m ρ'` and `payoff_{m'} ρ' ≥ payoff_{m'} ρ`. With separability,
`payoff_m σ = Σ σ c − Σ_x marg σ x · f m x`. Add the two inequalities. The `c` terms
cancel, leaving `−Σ_x (f m x − f m' x)(m x − m' x) ≥ 0`.
`marg_mem` puts `m` and `m'` in `Distributions X`, so strict monotonicity forces
`m = m'`. The argument relies on `Inv` not depending on `m`, which holds because `P` does
not depend on `m`. The Scope section states this. ✓

**Congestion example.** `P x a y = [y = a]`. Balance on `Fin 2` reduces to
`ρ(0,1) = ρ(1,0)`. Against `m = (½,½)`:
- `payoff σ = −¼(σ₀₁+σ₁₀) − ½ ≤ −½`.
- `congStay` attains `−½`, and `marg congStay = (½,½)`. So `cong_isErgodicEq` holds. ✓
- `f m x = m x` gives `Σ (m−m')² > 0` for `m ≠ m'`. So `cong_unique` follows from
  `marg_unique`.
- Direct check: take `m = (p, 1−p)` with `p > ½`. The deviation "all stay at 1" earns
  `−(1−p)`. Any `ρ` with `marg ρ = m` earns at most `−(p²+(1−p)²)`. The difference is
  `p(2p−1) > 0`, so no such `ρ` is an equilibrium. ✓

**Coordination counterexample.** `r m x _ = m x`. `coordAt i` is in `Inv`, because the
inflow to `y` is `[y = i]`, which equals its marginal. Against `m = δ_i`,
`payoff σ = marg σ i ≤ 1`, and `coordAt i` attains 1. The two marginals `δ₀ ≠ δ₁`.
So `f m x = −m x` violates monotonicity, and uniqueness fails. ✓

**Vacuity.** `IsStrictlyMonotone` is satisfiable (the congestion game), and
`IsErgodicEq` is inhabited (by existence and by the examples). No hypothesis is
unsatisfiable, and no quantifier is wrong.

## Must-fix

None.

## Should-fix

1. **Multichain refinement is undocumented.** The module docstring says the equilibrium
   is "generated by long-run-optimal behaviour against `m`", and the LP is cited as
   Manne's formulation. In multichain games, `IsErgodicEq` also requires every occupied
   class to reach the *global* best gain `max_x g*(x)`. It excludes populations trapped in
   inferior closed classes, which are individually optimal. Add one sentence to **Scope**:
   the notion coincides with per-agent ergodic optimality under unichain (or communicating)
   transitions, and is a refinement otherwise.
2. **Wrong theorem name in the module docstring.** The docstring cites `coord_two_eq`, but
   the theorem is `coordAt_eq`. Rename one of them.
3. (Nit) `IsSeparable` quantifies over every `m : X → ℝ`, not only `m ∈ Distributions X`.
   `r_cont` likewise requires continuity on all of `X → ℝ`. Both are stronger than the
   literature needs and harmless for correctness, but they slightly narrow when the
   theorems apply. Optionally restrict them to distributions, or note this in the
   docstring.
4. (Nit) `inv_nonempty` and `best_nonempty` take `[DecidableEq A]`, which is only an
   implementation artefact. `exists_ergodicEq` correctly does not expose it.

## Frozen-file match

All pins agree with the source token for token:
- **Definitions:** `Inv`, `payoff`, `IsErgodicEq`, `IsSeparable`, `IsStrictlyMonotone`,
  `congGame.P/r`, `congStay`, `coordGame.P/r`, `coordAt`. Each `rfl`/`Iff.rfl` body
  restates the definition faithfully.
- **Theorems:** `exists_ergodicEq`, `marg_unique`, `cong_separable`,
  `cong_strictlyMonotone`, `cong_isErgodicEq`, `cong_unique`, `coordAt_eq`,
  `coord_not_unique`. Statements and binders are identical.

`SA` and `marg` are pinned elsewhere, as the header says. `best` is not pinned, which is
fine because it is not in any headline statement. The only pin-coverage gap is
`Distributions`, which is imported from context and matches `context-defs.txt`.

## Round 2

**Verdict: PASS**

Subject: `out/Ergodic.lean` (namespace `Econ.ErgMFG`). Round 2, independent re-check.
The theorem and definition lines match `src/Ergodic.lean` once proof bodies are removed.
`src/Ergodic.lean` and `Frozen.lean` are identical to the project copies in
`~/work/econlean`.
- `lake env lean` on the source and on `Audit/Statements/MFGErgodic.lean` produces no
  output: no errors, no warnings, no `sorry`.
- `#print axioms` on `exists_ergodicEq`, `marg_unique`, `cong_unique` and
  `coord_not_unique` reports only `propext`, `Classical.choice` and `Quot.sound`.

## Round-1 items
1. **Multichain refinement (should-fix).** Fixed. Scope now says the notion is standard
   when all states communicate. With several closed classes it is a refinement that rules
   out a population stuck in an inferior class. This is correct (see below).
2. **Wrong name `coord_two_eq` (should-fix).** Fixed. The docstring now cites
   `coordAt_eq`, which exists.
3. **Hypotheses quantified over all `m` (nit).** Documented in Scope ("a convenience,
   restrictions to the simplex extend"). I checked the claim. Compose with the continuous
   Euclidean projection onto the simplex: continuity and separability extend, and
   `f ∘ proj` agrees with `f` on distributions. `IsStrictlyMonotone` already quantifies
   only over `Distributions X`. Accurate.
4. **`[DecidableEq A]` on `inv_nonempty` and `best_nonempty` (nit).** Unchanged, and
   harmless. It is an internal lemma artefact, and the headline `exists_ergodicEq` does not
   expose it.

## Re-derivations
- **`Inv` is the feasible set of the Manne LP.** It is `ρ ≥ 0`, `Σρ = 1`, and
  `Σ_{x,a} ρ(x,a)P(x,a,y) = Σ_a ρ(y,a)`.
  - A stationary policy `α` with invariant `m` gives `ρ = m·α`. Then
    `Σ_x m_x (P_α)_{xy} = m_y = marg ρ y`, so `ρ ∈ Inv`.
  - Conversely, `ρ ∈ Inv` gives `α = ρ(x,·)/m_x` on the support, with arbitrary actions
    off it. That `α` leaves `marg ρ` invariant. The docstring's description and its
    pointer `StatMFG.Game.marg_mul_polOf` are correct; the namespace was checked.
- **Equilibrium notion.**
  - The LP maximum over `Inv` equals `max_x g*(x)`, because the extreme points are
    invariant measures on recurrent classes of deterministic policies.
  - In a communicating (or weakly communicating) MDP, `g*` is constant, so the argmax is
    exactly the set of gain-optimal stationary frequencies. That is the standard ergodic
    MFG equilibrium, written in Jovanovic–Rosenthal distributional form.
  - In a multichain MDP, every class in the support attains the global maximum. That is
    stronger than per-agent optimality, as Scope now says.
  - Off-support behaviour is unrestricted, as in JR's a.e. optimality.
  - The notion is neither too weak nor vacuous.
- **Existence.** Kakutani's hypotheses all hold:
  - `Inv` is convex, closed and compact, being a closed subset of `SA`.
  - `Inv` is nonempty: fix `a₀`, take an invariant `π` of the stochastic matrix
    `P(·,a₀,·)`, and set `ρ = π ⊗ δ_{a₀}`. This needs `Nonempty X` and `Nonempty A`, which
    are exactly the hypotheses.
  - `best` is the argmax of a linear functional over a compact convex set, so it is
    nonempty and convex.
  - The graph is closed because `ρ ↦ r(marg ρ)` is continuous.
- **Lasry–Lions.**
  - Under separability, `payoff_m σ = Σσc − Σ_x marg σ x · f m x`.
  - Add the two equilibrium inequalities. The `c` terms cancel, leaving
    `Σ_x (f m x − f m' x)(m x − m' x) ≤ 0`, where `m` and `m'` are distributions
    (`marg_mem`).
  - Strict monotonicity then forces `m = m'`.
  - The argument relies on `Inv` being independent of `m` (`P` does not depend on `m`).
    Scope states this.
  - Uniqueness is claimed only for `marg`, not for `ρ`. Correctly scoped.
- **Discounted remark** (module header). Correct. In the discounted stationary game, the
  value of `α'` averaged over `m` (the stationary distribution of `α`) is not
  `payoff_m(ρ')/(1−β)`. So the cross-comparison step of Lasry–Lions fails "verbatim".
- **`congGame`.** `P x a y = [y = a]`, and the move cost of `1/4` matches `r`.
  - Balance reduces to `ρ(0,1) = ρ(1,0)`.
  - Against `(½,½)`: `payoff σ = −¼(σ₀₁+σ₁₀) − ½ ≤ −½`, which `congStay` attains, and
    `marg congStay = (½,½)`.
  - `f m x = m x` gives `Σ(m−m')² > 0`.
  - Direct check: for `m = (p, 1−p)` with `p > ½`, the deviation "all at 1" beats any
    `ρ` with that marginal by `p(2p−1) > 0`. So `cong_unique` is the true statement.
- **`coordGame`.** `coordAt i ∈ Inv`, because the inflow to `y` is `[y = i]`.
  - Against `δ_i`, `payoff σ = marg σ i ≤ 1`, and `coordAt i` attains it.
  - `δ₀ ≠ δ₁`, so `coord_not_unique` holds.
  - The `(½,½)` equilibrium also exists. That is not claimed and does not matter.
- **Vacuity.** No hypothesis is unsatisfiable. `IsStrictlyMonotone` is inhabited by the
  congestion `f`, and `IsErgodicEq` is inhabited by the examples and by existence. The
  quantifiers are correct: `∀ σ ∈ Inv` and `∃ ρ ρ'`.

## Must-fix
None.

## Should-fix
None blocking. Optional nits:
- The header cites Puterman §8.8, the unichain average-reward LP. The multichain remark
  in Scope corresponds to the multichain LP of §9.3. Consider citing "§§8.8, 9.3".
- In Scope, "all states communicate" could say "every state is reachable from every other
  under some policy (communicating MDP)". This makes clear that the condition is weaker
  than the Lasry–Lions nondegenerate-diffusion setting, which makes every policy
  irreducible, and that it still suffices.
- Carried over from round 1: `[DecidableEq A]` on the helper lemmas.

## Frozen-file match
- **Definition pins** match the source token for token: `Inv`, `payoff`, `IsErgodicEq`,
  `IsSeparable`, `IsStrictlyMonotone`, `congGame.P/r`, `congStay`, `coordGame.P/r` and
  `coordAt`.
  - Each `rfl`/`Iff.rfl` body is a faithful restatement.
  - `omit [Fintype A]` on the `IsStrictlyMonotone` pin is correct, because that
    definition does not use `A`.
- **Theorem pins** have identical binders and conclusions: `exists_ergodicEq`,
  `marg_unique`, `cong_separable`, `cong_strictlyMonotone`, `cong_isErgodicEq`,
  `cong_unique`, `coordAt_eq` and `coord_not_unique`.
- **Not pinned here:**
  - `SA` and `marg` are pinned in the MFGStationary audit file, as the header says. Their
    definitions in the imported file are `{ρ | ρ ≥ 0 ∧ Σρ = 1}` and `Σ_a ρ(x,a)`.
  - `Distributions` matches `context-defs.txt`.
  - `best` is not pinned. Acceptable, since it appears in no headline statement.
- The frozen file compiles warning-free in the project.
