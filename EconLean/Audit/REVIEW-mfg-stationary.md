# Review: stationary equilibria of discounted mean field games (Macro/MFG/Stationary), batch B18

Disposition: two context-isolated adversarial rounds; no formal statement WRONG and no must-fix in either round. Round 1 (pass with should-fix): contraction moduli, the Lipschitz bound ‖V m − V m'‖ ≤ rGap/(1−β), optimality of greedy policies at every state, convexity/nonemptiness/closed graph of the state–action best-reply correspondence, the policy read off a fixed point, and the explicit example (V ≡ −5, staying strictly optimal) re-derived; the equilibrium notion (optimality at every state) matches Adlakha–Johari–Weintraub and Light–Weintraub. Should-fixes applied: rGap and polOf pinned (greedyAct by its argmax property); docstring notes that r_cont is over all of X → ℝ (no loss by Tietze), that payoffs depend only on the state marginal, softened "Bewley–Aiyagari–Hopenhayn" wording; bound variable β in IsStationaryMFE renamed α'. Round 2 (PASS): all items fixed; header rewrapped. Not done: optimality against history-dependent policies (Puterman 6.2.10), uniqueness, N-player approximation of the stationary game.

Reverifiers: #print axioms standard only (34 frozen statements, all [propext, Classical.choice, Quot.sound]); leanchecker exit 0; nanoda clean (31465 decls). Full `lake build` clean (9008 jobs). Blueprint sec:mfg_stationary builds, 0 undefined references, all \lean names checked.

## Round 1

**Verdict: PASS with should-fix**

Subject: `out/Stationary.lean` (namespace `Econ.StatMFG`), checked against Jovanovic–Rosenthal (1988),
Adlakha–Johari–Weintraub (2015), Light–Weintraub (2022) and Puterman ch. 6. Proofs were stripped, so the
review covers statements, definitions and docstrings only. I did not compile anything.

## Re-derivations

1. **Contraction (`norm_bellOp_sub_le`, modulus β).** The norm on `X → ℝ` is Mathlib's sup norm.
   `|qOf m v x a - qOf m w x a| = β|Σ_y P x a y (v-w) y| ≤ β‖v-w‖`, because each row of `P` is a
   probability vector. Also `|max f - max h| ≤ max|f-h|` (`abs_sup'_sub_le`), so `T_m` is a
   β-contraction with β ∈ [0,1). `polOp` is the same, with averaging over the probability vector
   `α x ·` in place of the max. Correct.
2. **Lipschitz bound in m (`dist_V_le`).** `‖V m − V m'‖ = ‖T_m V m − T_{m'} V m'‖ ≤ ‖T_m V m − T_{m'} V m‖ + β‖V m − V m'‖`,
   and `‖T_m v − T_{m'} v‖ ≤ max_{x,a}|r m x a − r m' x a| ≤ rGap m m'`. Hence
   `‖V m − V m'‖ ≤ rGap/(1−β)`. True. It is loose, since rGap is a sum and the max would do, but the
   docstring states the sum, so the two agree. `continuous_V` follows from `continuous_rGap` and `rGap_self`.
3. **Greedy optimality / no improvement.** For a greedy α, `polOp m α (V m) = bellOp m (V m) = V m`,
   so uniqueness of the fixed point gives `polVal = V` at every state. `polOp ≤ bellOp`, together with
   monotonicity and iteration, gives `polVal ≤ V` pointwise. Optimality is therefore at **every**
   state, not only on the equilibrium path, which matches AJW/LW. Correct.
4. **Best-reply correspondence `bestSA`.**
   - *Support condition.* Because ρ' ≥ 0, `ρ'(x,a)·(Q a' − Q a) ≤ 0 ∀a'` is equivalent to
     "ρ'(x,a) > 0 ⇒ a ∈ argmax Q(marg ρ) x ·". This is the right restriction.
   - *Convexity.* For fixed ρ, every constraint (simplex, invariance `Σ_{x,a} ρ'(x,a)P x a y = marg ρ' y`,
     support) is linear in ρ'. Convex. ✓
   - *Closed graph.* `Q (marg ρ) x a` is continuous in ρ (`continuous_Q ∘ continuous_marg`), and each
     constraint is a closed condition in (ρ,ρ'). The domain is restricted to `SA`, which is closed. ✓
   - *Nonempty.* Take the deterministic greedy policy d = `greedyAct (marg ρ)` and an invariant π of the
     finite stochastic matrix `P(x, d x, ·)`, which needs `Nonempty X`. Then `ρ'(x,a) = π x·[a = d x]` is in
     `SA`, is invariant, and is supported on argmax. ✓
   - *Kakutani.* `SA ⊂ X×A → ℝ` (finite-dimensional) is convex, compact and nonempty, and the hypotheses
     match the stated `exists_fixedPoint`. ✓
5. **Policy from ρ (`polOf`) and `isStationaryMFE_of_eq`.** Set m = marg ρ.
   - Where m x > 0: α = ρ(x,·)/m x, which is a probability vector, and α > 0 ⇔ ρ > 0, so α is greedy.
   - Where m x = 0: α is the point mass on a greedy action.
   - `m x · α x a = ρ(x,a)` in both cases, because ρ(x,·) = 0 when m x = 0. So
     `Σ_x m x Σ_a α x a P = Σ_{x,a} ρ P = marg ρ`, i.e. m is invariant.
   - m ∈ Distributions follows from `sum_SA`.
   - Optimality: `polVal α = V ≥ polVal β` for every policy β. ✓
6. **Example (β = 9/10, P x a y = [y = a], r = −m a − ¼[a ≠ x]).**
   - Under `stay` with m = (½,½), the flow payoff is −½ forever, so V = −½/(1 − 0.9) = −5.
   - `Q(x,a) = −½ − ¼[a≠x] + 0.9·(−5) = −5 − ¼[a≠x]` matches `example_Q`. Hence `max_a Q = −5 = V`, the
     Bellman equation holds, and `example_V` is consistent.
   - `stay` puts mass only on a = x, the unique argmax, and `half` is invariant under `stay`. ✓
   - Sanity check: m = (1,0) is *not* an equilibrium. Staying at 0 is worth −10, while moving to 1 is
     worth −¼. So the example is not trivially satisfied by every m.
7. **Non-vacuity.** The `Game` hypotheses are satisfiable (`exampleGame`). `IsStationaryMFE` is
   satisfiable, with an explicit witness. `polVal`'s junk value 0 is never reached, because the
   equilibrium definition quantifies only over `IsPolicy β`. The `Nonempty X` assumption in the
   existence theorems is necessary, since `Distributions X` is empty when X is empty.

## Must-fix

None. All headline statements are true, non-vacuous, and agree with the standard notions of
stationary MFE (AJW 2015 Def.; LW 2022) and JR distributional equilibrium.

## Should-fix

1. **`rGap` is not pinned in Frozen.lean.** `frozen_sm_dist_V_le` uses `g.rGap`, but no
   `frozen_sm_rGap_eq : g.rGap m m' = ∑ x, ∑ a, |g.r m x a - g.r m' x a| := rfl` exists. If rGap were
   silently redefined (e.g. as a large constant), the frozen bound would lose its content.
   Add the pin.
2. **`polOf` is not pinned.** `frozen_sm_isStationaryMFE_of_eq` concludes MFE for `g.polOf ρ`. The
   conclusion is still meaningful under any definition, because MFE is pinned. But the docstring's claim
   ("ρ(x,·)/marg ρ x where the state has mass, greedy elsewhere") is not audited. Pinning it is
   optional but cheap.
3. **`r_cont` is stronger than the literature.** It requires continuity in m on all of `X → ℝ`,
   whereas the literature only needs continuity on the simplex. This loses no generality: Tietze
   extends any payoff that is continuous on the compact simplex. Worth one sentence in the docstring.
4. **Scope note is incomplete.** Payoffs depend only on the *state* marginal m, not on the joint
   state–action distribution as in JR 1988. That matches AJW, but the Scope paragraph should say it.
5. **"Bewley–Aiyagari–Hopenhayn style" overreaches slightly.** Hopenhayn (1992) has entry/exit with a
   non-probability mass measure, and Aiyagari closes the model through prices and market clearing. Here
   payoffs are a reduced-form `r m`, and the measure is a probability on a finite space. Suggest "in the
   spirit of", or a one-line caveat.
6. **Cosmetic: the bound variable `β` in `IsStationaryMFE` shadows `g.β`.** This is not a logical
   error, since `g.β` is accessed by projection, but it is confusing next to the discount factor. Rename
   it to `σ` or `α'`.

## Frozen-file match

- **Theorem statements.** Each statement in `section Main` and `section Example` matches the source
  statement character for character (modulo the namespace): V_eq_sup, dist_V_le, continuous_V,
  continuous_Q, polVal_greedy, polVal_le_V, exists_stationaryEq, isStationaryMFE_of_eq,
  exists_stationaryMFE, example_exists, example_V, example_Q, example_isStationaryMFE.
- **`rfl` / `Iff.rfl` pins.** IsPolicy, marg, SA, qOf, bellOp (applied pointwise), Q, polOp, IsGreedy,
  IsStationaryMFE, bestSA, IsStationaryEq, and exampleGame.β/P/r, stay, half each restate the source
  definition faithfully.
- **V and polVal** are pinned by their fixed-point equations (`bellOp_V`, `polOp_polVal`). Together
  with the pinned operators being β-contractions (re-derived above), this determines both uniquely on
  policies. Acceptable.
- **Unpinned definitions used in frozen statements:** `rGap` (Should-fix 1), `polOf` (Should-fix 2),
  and `greedyAct` (harmless). `Distributions` comes from context-defs and is standard.
- **Instance arguments.** Frozen uses `omit [Nonempty A] in` on the polOp, polVal and IsStationaryMFE
  pins. Whether that elaborates depends on whether the source defs captured `[Nonempty A]`. I could not
  build it, so confirm that Frozen.lean compiles.

## Round 2

**Verdict: PASS**

Round 2 review of `out/Stationary.lean` (namespace `Econ.StatMFG`) against Jovanovic–Rosenthal (1988),
Adlakha–Johari–Weintraub (2015), Light–Weintraub (2022) and Puterman ch. 6. I also compared it with
`src/Stationary.lean`: the two differ only in proof bodies, and `src` contains no `sorry`, `axiom`,
`admit` or `native_decide`.

## Round-1 items

1. **Pin `rGap`.** Done. `frozen_sm_rGap_eq` restates `∑ x, ∑ a, |r m x a - r m' x a|` by `rfl`. Resolved.
2. **Pin `polOf`.** Done. `frozen_sm_polOf_eq` restates the two-branch definition by `rfl`.
   `greedyAct` is pinned by its spec (`frozen_sm_greedyAct_spec`), which is enough because only the
   argmax property matters. Resolved.
3. **Note on `r_cont` over all `X → ℝ` (Tietze).** Added to the header ("continuity is required on
   all of `X → ℝ`, which loses nothing ... by Tietze"). The claim is correct: the simplex is closed in
   `X → ℝ`, so Tietze extends each `r · x a` continuously. Resolved.
4. **Payoffs depend only on the state marginal.** Added to Scope ("not through the joint
   state–action distribution as in Jovanovic–Rosenthal"). Resolved.
5. **Soften "Bewley–Aiyagari–Hopenhayn style".** The text now reads "reduced-form analogue of the
   stationary equilibria of Bewley, Aiyagari and Hopenhayn models, where the population interacts
   through prices and, in Hopenhayn, entry and exit". This is accurate enough. Resolved.
6. **Rename the bound `β` in `IsStationaryMFE`.** It is now `α'` in both the source and Frozen.
   Resolved.

## Re-derivations

- **`bellOp` / `polOp` are β-contractions in the sup norm.**
  - The continuation term satisfies `|Σ_y P x a y (v-w) y| ≤ ‖v-w‖` because each row of `P` is a
    probability vector.
  - The max is 1-Lipschitz in sup norm (`abs_sup'_sub_le`).
  - Averaging over a probability vector `α x ·` is 1-Lipschitz in the same way.
  - With β ∈ [0,1), this gives `ContractingWith ⟨β, _⟩`.
- **`dist_V_le`.** We have `‖V m − V m'‖ ≤ ‖T_m V m − T_{m'} V m‖ + β‖V m − V m'‖` and
  `‖T_m v − T_{m'} v‖ ≤ max_{x,a}|Δr| ≤ rGap`. Hence `‖V m − V m'‖ ≤ rGap/(1−β)`, which is true and
  matches the docstring. `continuous_V` then follows from `continuous_rGap` and `rGap_self`, and
  `continuous_Q` from that together with continuity of `r`.
- **`polVal_greedy` / `polVal_le_V`.**
  - A greedy α gives `polOp m α (V m) = bellOp m (V m) = V m`, so by uniqueness of the fixed point,
    `polVal = V`.
  - `polOp ≤ bellOp`, together with monotonicity of `bellOp`, gives `polVal ≤ V` pointwise.
  - Optimality therefore holds at **every** state, including states that `m` gives zero mass. This is
    the AJW/LW notion. The weaker "m-a.e. optimal" version would also be standard, so the definition
    errs on the strong side, and the existence result still goes through because `polOf` is greedy off
    the support.
- **`bestSA`.**
  - Because ρ' ≥ 0, the condition `ρ'(x,a)(Q a' − Q a) ≤ 0 ∀a'` is equivalent to support on argmax.
  - Every constraint is linear in ρ', so the values are convex.
  - The graph is closed: the domain is restricted to the closed set `SA`, and `Q (marg ρ) x a` is
    continuous in ρ.
  - The values are nonempty: take a deterministic greedy policy and an invariant distribution of the
    finite stochastic matrix `P(x, d x, ·)`. This needs `Nonempty X`, which is assumed.
  - These hypotheses match the stated `exists_fixedPoint`, and `bestSA ρ ⊆ SA` holds by definition.
- **`isStationaryMFE_of_eq`.** Let m = marg ρ.
  - `m x · polOf ρ x a = ρ(x,a)` in both branches: when `m x = 0`, ρ(x,·) = 0.
  - So `Σ_x m x Σ_a α x a P x a y = Σ_{x,a} ρ P = marg ρ y`, i.e. m is invariant.
  - `polOf` is greedy (positive weight implies ρ(x,a) > 0, which implies argmax), so `polVal = V ≥ polVal α'`.
  - m is a distribution by `sum_SA`.
  - Correct.
- **Example** (β = 9/10, P x a y = [y = a], r = −m a − ¼[a ≠ x], m = (½,½), stay).
  - V = −½/(1−0.9) = −5.
  - Q(x,a) = −½ − ¼[a≠x] + 0.9·(−5) = −5 − ¼[a≠x], and max_a Q = −5 = V. This is consistent with
    `example_V` and `example_Q`.
  - `stay` is supported on the unique argmax, and `half` is invariant.
  - The example is non-trivial: m = (1,0) with `stay` fails, because staying at 0 is worth −10 while
    moving to 1 is worth −¼.
- **Non-vacuity.**
  - The `Game` fields are satisfiable (`exampleGame`).
  - `IsStationaryMFE` has an explicit witness.
  - `polVal`'s junk value `0` is never reached in the equilibrium condition, which quantifies only
    over policies.
  - `Nonempty X` is needed, since `Distributions ∅` is empty. `Nonempty A` is needed for `sup'`.
- **Scope claims.** The note that history-dependent policies do no better is attributed to Puterman
  Thm 6.2.10 and correctly flagged "not formalized". Transitions do not depend on m, and the docstring
  says so. It makes no uniqueness claim. Everything is accurate.

## Must-fix

None.

## Should-fix

None of substance. Two cosmetic nits (optional):
- `src/Stationary.lean` line 15 is 137 characters long: the header paragraph was not rewrapped after
  the Round-1 edit ("... entry and exit). This file proves ...").
- `example_exists` is listed in the header as showing that the example "satisfies the hypotheses". It
  does show that, but it is just the general theorem applied to the example, and
  `example_isStationaryMFE` subsumes it. This is harmless.

## Frozen-file match

- **Theorem statements.** Each statement in `section Main` and `section Example` matches the source
  character for character (modulo namespace and proof term): V_eq_sup, dist_V_le, continuous_V,
  continuous_Q, polVal_greedy, polVal_le_V, exists_stationaryEq, isStationaryMFE_of_eq,
  exists_stationaryMFE, example_exists, example_V, example_Q, example_isStationaryMFE.
- **`rfl` / `Iff.rfl` pins.** I checked these against the source definitions and each is a faithful
  restatement: IsPolicy, marg, SA, qOf, bellOp (pointwise), Q, polOp, IsGreedy, IsStationaryMFE
  (with `α'`), bestSA, rGap, polOf, IsStationaryEq, and exampleGame.β/P/r, stay, half.
- **V and polVal** are pinned by their fixed-point equations. The pinned operators are
  β-contractions, so this determines both uniquely (polVal on policies, which is the only place it is
  used).
- **`greedyAct`** is pinned by its argmax spec, which is sufficient.
- **`Distributions`** comes from context-defs and is standard.
- I was told Frozen.lean compiles warning-free. The `omit` placements are consistent with which
  definitions use `Nonempty A` (`sup'` appears in bellOp, V, Q, IsGreedy, bestSA, polOf).
