# Review: limits of N-player equilibria with continuous costs (Macro/MFG/NPlayerLimitCont)

Disposition: two context-isolated adversarial rounds; no statement WRONG; frozen statements unchanged between rounds. Round 1: docstring fixes (C depends only on g and eta; citations; 'truncated after T'; distSet = {mu | IsDist mu} noted), stale scope notes in Macro/MFG/NPlayerLimit and Macro/MFG/NPlayer updated. Round 2: accept; remaining header/blueprint nits applied (header bullet wording, Chebyshev wording, missing \uses).

Reverifiers: #print axioms standard only (6 frozen); leanchecker exit 0; nanoda clean (16807 decls).

## Round 1
# Review: `Macro/MFG/NPlayerLimitCont.lean` (limits of N-player equilibria, continuous costs)

Reviewer: context-isolated adversarial review. Inputs: `out/NPlayerLimitCont.lean`, `out/Frozen.lean`, `out/support/*`.

**Overall verdict: ACCEPT with minor fixes.** I found no WRONG statements: no vacuous hypotheses, no quantifier errors, and nothing that overclaims a result. All six frozen statements match the module verbatim. The only textual difference is the explicit `(g : Game X)`, and `abs_iidMean_sub_le_uniform` already takes `g` explicitly in the module. I checked this mechanically with a whitespace-normalised diff of each statement.

## Per-theorem verdicts

| Theorem | Frozen | Verdict |
|---|---|---|
| `abs_iidMean_sub_le_uniform` | yes | OK |
| `cost_le_of_isEpsNash_of_bound` | yes | OK (optional nit) |
| `exists_uniform_bound` | no | OK (cosmetic) |
| `cost_le_of_isEpsNash_cont` | yes | MINOR (docstring) |
| `tendsto_of_continuousOn` | no | OK |
| `isEquilibrium_of_tendsto_all_cont` | yes | OK |
| `isEpsNash_congr` | no | OK |
| `isEquilibrium_of_tendsto_cont` | yes | OK |
| `exists_isEquilibrium_of_isEpsNash_cont` | yes | OK |
| Module header / cross-file docs | – | MINOR |

### `abs_iidMean_sub_le_uniform`: OK
- The quantifier order `∃ C, ∀ m, IsDist m → ∀ Q, …` is correct, and it is the point of the lemma: `C` does not depend on `m`. The statement is true. `F` is uniformly continuous and bounded by `B` on the compact simplex. Split on `‖emp − m‖ < δ(η)`, then apply Chebyshev's inequality with `iidMean_sqDist_le` to get `C = 2B/δ²`, which does not depend on `m`.
- `0 < card Q` makes `emp z` a distribution, so `hF` applies. `C` may depend on `x`, which is harmless because `X` is finite.
- The `/` and `+` cast to ℝ correctly.

### `cost_le_of_isEpsNash_of_bound`: OK
- The statement is true. `costN_eq_costAgainst` applies to both `α` and the deviation `β`, and `abs_costAgainst_sub_le` gives `(T+1)δ` per side, using admissibility of `α` and `β`. Together that gives `ε + 2(T+1)δ`.
- The date ranges match the costs: `t < g.T` for `F` and `g.T` for `G`. If `δ < 0`, then `hFb` cannot be satisfied. That only makes those instances vacuous and is not a defect.
- Optional nit: `hP : 1 < card P` is stronger than this abstract version needs, since one player (`Nonempty P`) suffices. Keeping it matches the sibling and avoids the junk `emp` of an empty type. No change required.

### `exists_uniform_bound`: OK (cosmetic)
- `∃ C` comes before `∀ Q ∀ m`, which is correct and uniform in `m`.
- Cosmetic: the binder order (`∀ Q` then `∀ m`) is the reverse of `abs_iidMean_sub_le_uniform` (`∀ m` then `∀ Q`). Consider aligning them.

### `cost_le_of_isEpsNash_cont`: MINOR
- **Quantifiers are correct and in the strong order.** `∃ C` comes before `∀ P, ∀ α, ∀ ε, ∀ β`. This uniformity in `α` is exactly what the limit theorem needs, because `α n` changes with `n`, so `m = flow (α n)` moves.
- The statement is true: apply `exists_uniform_bound` with `Q = {j // j ≠ i}`. That type lives in `Type u` because `P : Type u`, and its card is `N − 1 ≥ 1` by `card_others`.
- `C / (Fintype.card P - 1)` is elaborated in ℝ through the binop elaborator because `η : ℝ`. There is no truncated ℕ subtraction and no division by zero.
- The restriction to `P : Type u` (where the sibling uses `Type*`) is forced by putting `∃ C` first, and it is harmless.
- **Fix (docstring):** "in every game with `N ≥ 2` players" reads as if `g` varies. It should say: "for every finite player set `P` with `|P| ≥ 2` (the `|P|`-player version of `g`), every admissible `α` and every `ε` such that the symmetric `α` profile is `ε`-Nash, and every admissible `β`, … ; the constant `C` depends only on `g` and `η`, not on `P`, `α`, `ε` or `β`." Spelling out the uniformity matters because it is the content of the theorem.

### `tendsto_of_continuousOn`: OK
- The statement is true, given that `distSet = {μ | IsDist μ}` (see the caveat below). The `g` argument is used only to name `distSet`, as in `NPlayerCont`.

### `isEquilibrium_of_tendsto_all_cont`: OK
- I checked the proof route. Admissibility of `a` comes from `admissible_of_tendsto`, and consistency is by definition. For optimality, pass to the limit in `cost (α n) (flow (α n)) ≤ cost β (flow (α n)) + ε n + 2(T+1)(η + C/(|P n|−1))`:
  - `controlCost` needs `hL` (continuity of `L` on the simplex) and the rows `α n t x → a t x` inside the simplex;
  - `envCost` needs `hFc` and `hGc` along the flows (`tendsto_flow`);
  - `|P n| > 1` holds eventually by `hP`.
  This gives the bound with `2(T+1)η` for every `η > 0`.
- The hypotheses match the Lipschitz sibling, with Lipschitz replaced by `ContinuousOn`. That is a strict generalisation, since Lipschitz on the simplex implies continuity there.
- `hlim` at every date is satisfiable, for example with constant tails.

### `isEpsNash_congr`: OK
- The statement is true without admissibility. `costN` reads `pol` only at dates `< T`: `profLaw` at `t ≤ T` uses flows, and `L` is applied at `t < T`. `Function.update pol i β` keeps that agreement.

### `isEquilibrium_of_tendsto_cont`: OK
- It matches the reviewed sibling `isEquilibrium_of_tendsto` exactly, with `hFL`/`hGL` replaced by `hFc`/`hGc`.
- It requires `hlim` only at `t < T` and concludes for `trunc a`, which is correct because `a` may not be admissible after `T`. The docstring is accurate.

### `exists_isEquilibrium_of_isEpsNash_cont`: OK
- `∃ a φ, StrictMono φ ∧ (convergence at t < T) ∧ IsEquilibrium a (flow a)` is correct. Rows at dates `< T` lie in a compact set, so the existential `a` can be taken as the truncation. This matches the sibling.
- The hypotheses are satisfiable, for example by `example₁` together with the forward theorem `isEpsNash_eventually`, so the statement is not vacuous.
- Nit: the docstring is a single line. Consider expanding it as in the sibling: "any such sequence has a subsequence converging at every date `t < T`, and the (truncated) limit is a mean field equilibrium."

## Cross-cutting findings

1. **`distSet` vs `{p | IsDist p}` (MINOR, cannot verify).** `distSet` is defined in `MFG/Existence`, which is not among the inputs. The module uses `g.distSet` for `F` and `G` but `{p | IsDist p}` for `L`. The statements are only as intended if `g.distSet = {μ | IsDist μ}`. If `distSet` were larger, for example `Set.univ`, then `hF`/`hFc` would be stronger than necessary. That would make the theorems weaker, though not false. **Fix:** confirm the definition, or add and cite `distSet_eq : g.distSet = {μ | IsDist μ}`, or use one spelling throughout.
2. **Literature fidelity (OK).** These statements are the finite-state, discrete-time (Gomes–Mohr–Souza 2010) analogue of the symmetric case of Lacker 2016 and Carmona–Delarue 2018 vol. II ch. 6: limits of approximate Nash equilibria are MFG equilibria under continuity of the running and terminal interaction costs. Huang–Malhamé–Caines 2006 is the forward (ε-Nash) direction, and the module correctly does not cite it for the converse. The scope limits are stated: symmetric profiles, independent transitions, and deviations to own-state Markov policies (a weaker premise, so a stronger converse). Nothing is overclaimed, and "No rate is claimed" is correct.
3. **Module header (MINOR).** It has no citations of its own and relies on `NPlayerLimit`. **Fix:** add one line, such as "cf. Lacker 2016 (PTRF); Carmona–Delarue 2018, vol. II ch. 6; model of Gomes–Mohr–Souza 2010". Also, in the `isEquilibrium_of_tendsto_cont` bullet, "every limit point … is a mean field equilibrium" should say "(truncated after `T`)", as the theorem docstring does.
4. **Stale docs in already-reviewed files (MINOR, outside this module).**
   - `NPlayerLimit.lean` Scope, lines 43–45: "a version under mere continuity, and lower semicontinuous `L`, is not formalized". The mere-continuity part is now formalized here. Update it to point to `Macro/MFG/NPlayerLimitCont` and keep only "lower semicontinuous `L` is not formalized".
   - `NPlayer.lean` lines 42–43: "Mere continuity would give `ε_N → 0` without a rate (not formalized)". This is now superseded by `NPlayerCont`, which says so itself but leaves the original remark in place.
5. **Possible extension (not required).** Lower semicontinuity of `L t x` would suffice for the limit theorems, because only a liminf of `cost (α n) (flow (α n))` is used. This is already listed as not formalized.

## Required changes before freezing
None are blocking. Recommended:
- (a) Make the `cost_le_of_isEpsNash_cont` docstring precise about what `C` depends on.
- (b) Settle and document `distSet = {μ | IsDist μ}`.
- (c) Add citations to the module header and the truncation wording.
- (d) Fix the stale "not formalized" remarks in `NPlayerLimit.lean` and `NPlayer.lean`.

## Round 2
# Review round 2: `Macro/MFG/NPlayerLimitCont.lean`

Reviewer: context-isolated adversarial review, round 2. Inputs: `out2/*`, `REVIEW-round1.md`.

**Overall verdict: ACCEPT.** No WRONG statements. Every round-1 finding is resolved or was deliberately waived. One residual docstring slip remains in the module header (R1 below). It is non-blocking.

## Mechanical checks
- `diff out/ out2/` on the module: only comments and docstrings changed. **No statement changed** since round 1, so the round-1 mathematical analysis still applies unchanged.
- `out2/Frozen.lean` is byte-identical to round 1. A whitespace-normalised comparison of all six frozen statements against the module shows they **all match verbatim**, apart from the explicit `(g : Game X)`. `abs_iidMean_sub_le_uniform` already takes `g` explicitly in the module.
- `support/Existence-full.lean:73`: `def distSet (_g : Game X) : Set (X → ℝ) := {p | IsDist p}`. The two spellings are equal by `rfl`, so the hypotheses are exactly the intended ones.

## Per-theorem verdicts

| Theorem | Frozen | Verdict |
|---|---|---|
| `abs_iidMean_sub_le_uniform` | yes | OK |
| `cost_le_of_isEpsNash_of_bound` | yes | OK |
| `exists_uniform_bound` | no | OK |
| `cost_le_of_isEpsNash_cont` | yes | OK (docstring now precise) |
| `tendsto_of_continuousOn` | no | OK |
| `isEquilibrium_of_tendsto_all_cont` | yes | OK |
| `isEpsNash_congr` | no | OK |
| `isEquilibrium_of_tendsto_cont` | yes | OK |
| `exists_isEquilibrium_of_isEpsNash_cont` | yes | OK |
| Module header | – | MINOR (R1) |
| Blueprint | – | OK, with nit R3 |

## Status of round-1 findings

| # | Finding | Status |
|---|---|---|
| (a) | `cost_le_of_isEpsNash_cont` docstring: say what `C` depends on | **Resolved.** It now reads "depending only on the game `g` and `η`, such that for every finite player set `P` with `N = \|P\| ≥ 2`". This matches the `∃ C, ∀ P α ε β` order. |
| (b) | `distSet` vs `{p \| IsDist p}` | **Resolved.** The definition is confirmed `rfl`-equal, and the header now notes it. |
| (c) | Header citations and "truncated after T" | **Resolved.** It cites Lacker 2016 (PTRF), Carmona–Delarue 2018 vol. II ch. 6, and Gomes–Mohr–Souza 2010. The limit bullet now says "truncated after `T`". |
| (d) | Stale "not formalized" remarks in `NPlayerLimit` / `NPlayer` | **Resolved.** `NPlayerLimit` scope now points to `Macro/MFG/NPlayerLimitCont` and keeps only "Lower semicontinuous `L` is not formalized". `NPlayer` scope now says "Mere continuity gives `ε_N → 0` without a rate (`Macro/MFG/NPlayerCont`)". |
| nit | `exists_*_cont` one-line docstring | **Resolved.** It is expanded and accurate. The returned `a` is the truncated limit, and it converges at every `t < T` along `φ`. |
| nit | `1 < card P` in `cost_le_of_isEpsNash_of_bound` | Waived. That is acceptable: the condition is harmless and matches the sibling. |
| nit | Binder order in `exists_uniform_bound` vs `abs_iidMean_sub_le_uniform` | Waived. That is acceptable: the difference is cosmetic and the theorem is not frozen. |

## New or residual issues

- **R1 (MINOR, header only).** The module-header bullet for `cost_le_of_isEpsNash_cont` still says "in every game with `N ≥ 2` players". Round 1 flagged exactly this wording, and the fix was applied to the theorem docstring but not to the header. Suggest: "for every finite player set `P` with `N = |P| ≥ 2` (with `C` depending only on `g`, `η`)".
- **R2 (nit).** The header sentence "Continuity on the simplex `g.distSet`, which is by definition `{μ | IsDist μ}`." has no verb. Suggest: "Continuity is on the simplex `g.distSet`, which is by definition `{μ | IsDist μ}`."
- **R3 (nit, blueprint).** The finite-`N` sentence leaves out `N ≥ 2` and does not say that `C` is independent of `N`, `α`, `ε` and `β`. Suggest: "for every $\eta>0$ there is $C$, depending only on the game and $\eta$, such that for every $N\ge2$ a symmetric $\varepsilon$-Nash policy …". Two smaller points:
  - The proof sketch says "weak law of large numbers". The actual argument is a Chebyshev variance bound (`iidMean_sqDist_le`), which is what gives the `C/n` form. "Chebyshev" would be more precise.
  - The sketch references `thm:mfg_limit_finite`, which is not listed in `\uses` (it may be reached transitively through `thm:mfg_limit`).

## Literature check (no new overclaims)
- The citations are apt and correctly attributed:
  - Lacker 2016, PTRF ("A general characterization of the mean field limit for stochastic differential games") is the general converse, with limits of approximate Nash equilibria that are weak/randomized MFG equilibria.
  - Carmona–Delarue 2018, vol. II ch. 6 is "Convergence and Approximations".
  - Gomes–Mohr–Souza 2010 is the discrete-time, finite-state model.
- In the sibling scope notes, Lacker 2020 (AAP) on closed-loop limits and Doncel–Gast–Gaujal 2016 (counterexample) are correctly described as not formalized.
- The header correctly labels the Lacker and Carmona–Delarue references as "continuous-time theory", so the module does not claim to reproduce them.
- Quantifiers:
  - The uniform `∃ C` before `∀ m` / `∀ P α ε β` is correct and is the substantive content.
  - The limit theorems take `hlim` at `t < T` and conclude for `trunc a`, which is correct.
  - The `_all` variant needs `hlim` at every `t`, which is satisfiable.
- No vacuous hypotheses. Every hypothesis set is satisfiable, for example by a game with continuous `F`, `G`, `L` together with the forward ε-Nash theorem. `δ < 0` in `cost_le_of_isEpsNash_of_bound` only makes that instance vacuous, which is harmless.
- "No rate is claimed" is accurate.

## Required before freezing
None. Fixing R1 is recommended. R2 and R3 are optional.
