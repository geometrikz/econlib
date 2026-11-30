# Review record: MFG existence (Macro/MFG/Existence.lean)

Context-isolated adversarial review, two rounds, 2026-11-30. Frozen statements: Audit/Statements/MFGExistence.lean (frozen_mfgx_*, 8). Reverifiers: #print axioms (propext, Classical.choice, Quot.sound), leanchecker exit 0, nanoda 30893 declarations, no typechecker errors.

Disposition: round 1 MINOR points disclosed in the module header (stronger-than-needed continuity, real-valued costs, population-level optimality). Round 2 M1 fixed (lasryLions_common_path docstring). M2: LasryLions theorems are already frozen in Audit/Statements/LasryLions.lean. M3/M5 accepted as is.

## Round 1

# Review: EconLean/Macro/MFG/Existence.lean (statements and definitions only)

Overall verdict: **OK with MINOR issues.** `exists_equilibrium` is a real existence theorem for the
`IsEquilibrium` notion in LasryLions.lean. The encodings are right and the hypotheses can be met
(for example `L = 0`, `F t m = m`, `G m = m`). I found no wrong statements.

## 1. `exists_equilibrium`: OK (one MINOR disclosure point, one MINOR point on hypothesis strength)
- **Conclusion.** `∃ α m, g.IsEquilibrium α m` asks for an admissible `α`, consistency `m t = flow α t`
  for `t ≤ T`, and `cost α m ≤ cost β m` for every admissible `β`. This is the full notion and
  nothing is weakened. The path `m` is free after `T`, which is harmless because costs never read it.
- **Hypotheses can be met and are not vacuous.** `example₁` (with `G := m` for strict monotonicity)
  meets them all. Convexity of `L t x` is needed for this symmetric formulation. Without it, agents
  in the same state would need to mix between different rows, and one symmetric Markov row cannot
  express that, so a Kakutani argument fails. The theorem is more general than Gomes–Mohr–Souza
  (GMS) 2010, which assumes a unique best reply and uses Brouwer. Here plain convexity is enough,
  via Kakutani.
- **Hypotheses are stronger than needed (MINOR).**
  (a) `hF : ∀ t, Continuous (g.F t)` and `hG : Continuous g.G` require continuity on all of `X → ℝ`.
      The proof only needs `ContinuousOn · g.distSet`, and the header says so ("only continuity on
      distributions is used in substance"). The global version rules out costs that are continuous
      on the simplex but defined badly off it, such as normalisations `m / Σ m`.
  (b) `hLc`, `hLconv`, `hF` quantify over every `t : ℕ`, but only `t < T` affects anything.
  *Fix:* use `∀ t < g.T, ContinuousOn (g.F t) g.distSet` and `ContinuousOn g.G g.distSet`, and
  restrict `hLc`/`hLconv` to `t < g.T`. If that is not done, state the gap in the theorem docstring.
- **`L` is real-valued.** This rules out `+∞` costs for forbidden transitions, which GMS-style
  models sometimes use. It is a modelling choice, but it is not disclosed. MINOR.
- **Population-level vs. individual optimality (MINOR, partly disclosed).** For a fixed `m`, the
  population cost is linear in the initial mass: `cost β m = Σ_x m₀(x) J^β_0(x)`. So `α` is
  population-optimal exactly when it is individually optimal (Bellman-optimal) at every state with
  positive flow. At zero-mass states `α` can be arbitrary and suboptimal. This matches the gap
  between Nash and subgame-perfect equilibrium. GMS define equilibrium through the backward
  Bellman equation at *every* state, so the notion here is weaker off the equilibrium path. The
  `polOf` construction in fact "stays put" at zero-mass rows, which may be suboptimal.
  The header says only "population (symmetric Markov) sense". LasryLions.lean notes the
  implication from state-by-state to population optimality, but neither file says that the
  converse fails off-path.
  *Fix:* add one sentence to the header saying optimality holds only at states reached with
  positive mass, and that off-path rows are unrestricted. Optionally, strengthen the result by
  replacing the zero-mass rows with Bellman-optimal ones. This keeps the flow and cost unchanged
  and yields a GMS-style equilibrium.

## 2. Encodings: OK
- `distSet`, `Occ`, `occ`, `marg` are correct (`μ_0 = m₀`, `μ_{t+1}(y) = Σ_x ρ_t(x,y)`).
- `OccSet` encodes nonnegativity plus row sums equal to the current marginal. These are the
  standard flow-conservation constraints. "Exactly the occupation measures of admissible policies"
  is backed by `occOf_mem` together with `occOf_polOf` and `polOf_admissible`.
- `persp` gives the perspective `a L(q/a)`, set to `0` at `a = 0`. On `OccSet` the case `a = 0`
  forces `q = 0` (`row_zero`), so the convention is correct.
- `occOf` (`ρ = flow · β`) and `polOf` (normalise; stay put on zero mass or when `t ≥ T`) are correct.
- `liftCost_occOf` holds for *all* `β`, with no admissibility assumption. That is correct and
  expected: when the flow is 0 the term `flow·L` is 0 as well, and `marg_occOf` holds
  unconditionally for `t ≤ T`.
- `bestReply` is the expected argmin correspondence. It is defined but not used in any statement,
  which is harmless.

## 3. `convexOn_liftCost`, `continuousOn_liftCost`: OK
- Convexity: `(μ_t(x), ρ_t(x,·))` is linear in `ρ`, and the perspective of a convex function is
  convex on the cone `{(a,q): a>0, q/a ∈ Δ} ∪ {(0,0)}`. The boundary case `persp(λa, λq) = λ persp(a,q)`
  is consistent. `envCost` is affine in `ρ` (`envCost_combo`). The claim is correct.
- Continuity at zero mass: on `OccSet`, `q/a ∈ Δ`, and `L` is continuous on the compact set `Δ`,
  so it is bounded by some `M`. Then `|a L(q/a)| ≤ aM → 0`, so `ContinuousOn` the polytope is
  plausible and correct. It is continuity on the subspace only, which is exactly the claim. Joint
  continuity in `(ρ', ρ)` follows from continuity of `marg` and `F`, `G`.

## 4. `exists_unique_path`: OK
Existence combined with `lasryLions_common_path` gives `∀ t ≤ T, m' t = m t`. The docstring claims
uniqueness of the path only, not of the policy, which matches the statement. The hypotheses are
consistent with each other (`F = G = id` is continuous and strictly monotone).

## 5. Docstring / header claims
- "compact convex polytope": compactness and convexity are proved. "Polytope" is not stated but is
  only descriptive. OK.
- "nonempty convex values and a closed graph" for the best reply: these are internal to the proof
  and not exported as lemmas. Not an overclaim, but consider exporting them. MINOR.
- **Stale scope note (MINOR):** the LasryLions.lean header says "Existence (which needs
  Kakutani/Brouwer on the simplex) is not formalised here." It should point to
  `Existence.exists_equilibrium`.
- Every other header claim (lift identity, convexity, continuity, uniqueness corollary) is backed
  by a matching statement.

## Round 2

# Review round 2: MFG Existence / LasryLions / Frozen (statements only)

Overall verdict: **OK. No WRONG findings.** Every statement I checked is true, its hypotheses can
be met, and it matches its docstring. The MINOR points from round 1 are now disclosed
adequately, with one small leftover (M4).

## Definitions (LasryLions.lean): OK
- `Game`, `Policy`, `flow`, `controlCost`, `envCost` and `cost` encode the GMS 2010 model in
  discrete time with a finite state space. Agents choose next-state probability rows, `L t x`
  gives the cost of a row, `F t` is the running congestion cost and `G` is the terminal cost. The
  game is separable: `L` does not depend on `m`, and the header says so.
- `IsEquilibrium` requires three things. `α` is admissible. `m t = flow α t` for `t ≤ T`; `m` is
  free after `T`, which is harmless because no cost reads it. Population cost is minimal among
  admissible Markov `β`. Because `cost β m = Σ_x m₀ x · J^β_0(x)`, this is the same as Bellman
  optimality at every state-date with positive mass. Restricting to Markov policies loses nothing
  in a finite MDP.
- `Monotone'` and `StrictMonotone'` are the Lasry–Lions monotonicity conditions, restricted to
  distributions. They can be met (`F t m = m`, `G m = m`).

## LasryLions theorems: OK
- `lasryLions_sum_nonpos`: two optimality inequalities, with `(α,m)` against `α'` and `(α',m')`
  against `α`. Adding them cancels `controlCost`, which needs separability, and leaves the
  monotonicity sum ≤ 0. The statement is correct.
- `lasryLions`: strict `F t` for `t<T` and monotone `G` give `m t = m' t` for `t<T`. Correct.
  `lasryLions_terminal` adds strict `G` and gives equality at `T`. Correct. The `example₁` remark
  correctly explains why strict `G` is needed at `T`: with `G=0`, staying at `t=0` and moving
  everyone to one state at `t=1` is also an equilibrium.
- `lasryLions_common_path`: same path, and `α'` is a best response to `m`. Correct.
  - MINOR (M1): the docstring says "each equilibrium policy is a best response to the other's
    path". The statement gives only one direction (`α'` against `m`). The other direction is the
    same lemma with `α` and `α'` swapped, so this is cosmetic.
  - The header's "equilibrium set is exactly the set of best responses to `m*` whose flow is
    `m*`" is an informal corollary that follows directly from the definition. It is not a stated
    theorem. OK.

## Existence.lean: OK
- `OccSet`, `marg`, `persp`, `occOf` and `polOf` are correct. `occOf_mem`, `occOf_polOf` and
  `polOf_admissible` back the claim "exactly the occupation measures". `liftCost_occOf` holds
  for all `β`, which is correct because flow 0 gives a zero term in both costs.
- `convexOn_liftCost` and `continuousOn_liftCost` are true under their hypotheses. The
  perspective is continuous at zero mass because `L` is continuous on the compact simplex,
  hence bounded.
- `exists_equilibrium`: the conclusion is the full `IsEquilibrium`, nothing weakened. The
  Kakutani route is sound: the best-reply map has nonempty convex values and a closed graph.
  The hypotheses can be met, so it is not vacuous. Since `IsDist m₀` forces `X` to be nonempty,
  no degenerate case arises. `T = 0` is also fine.
- `exists_unique_path`: existence plus `lasryLions_common_path` gives `∀ t ≤ T, m' t = m t`. It
  claims uniqueness of the path only, not of the policy. This is faithful.

## Frozen.lean: OK
I compared all 8 frozen statements token by token with the library: `occOf_mem`,
`occOf_polOf`, `liftCost_occOf`, `isCompact_occSet`, `convexOn_liftCost`,
`continuousOn_liftCost`, `exists_equilibrium` and `exists_unique_path`. They are identical. The
only difference is where `[DecidableEq X]` sits in the binder list, which has no effect.
- MINOR (M2, scope): the file freezes only Existence headlines. `lasryLions`,
  `lasryLions_terminal` and `lasryLions_common_path` are not frozen here. If they are not frozen
  elsewhere, consider adding them, since `exists_unique_path` depends on them.

## Round-1 MINOR points: are they disclosed now?
| Round-1 point | Status |
|---|---|
| `F`, `G` must be continuous on all of `X → ℝ`; hypotheses quantify over all `t` | Disclosed in the Existence header ("Hypotheses" paragraph: stronger than necessary). Adequate. The theorem docstrings themselves do not repeat it (M3, cosmetic). |
| `L` real-valued, no forbidden transitions | Disclosed ("Costs are real-valued…"). Adequate. |
| Population vs Bellman optimality off-path | Disclosed ("Equilibrium notion" paragraph, `polOf` stays put). Adequate. |
| Stale "existence not formalised" note in LasryLions | Fixed: it now points to `MFG/Existence`. |
| Best-reply nonempty/convex/closed graph not exported | Not changed (M4): the header still asserts these, but no lemma states them. `bestReply` is defined and unused. They are internal proof facts, not an overclaim about a headline. |

## Other MINOR notes
- M5: `example₁` is a weak illustration. With the uniform path and `L = G = 0`, every policy
  costs exactly 1, so the "equilibrium" holds trivially and does not show crowd aversion at
  work. The terminal non-uniqueness claim in the header is true, as checked above, but not
  formalised.
- The theorems do not cover the other Lasry–Lions uniqueness route: monotone (not strict) `F`
  combined with strictly convex `L`. That is fine, because nothing claims it.
