# Review: ergodic mean field equilibria as approximate N-player equilibria (Macro/MFG/ErgodicNPlayer), batch B20

Disposition: two context-isolated adversarial rounds; no formal statement WRONG and no must-fix in either round. Round 1 (pass with should-fix): the 2L/N bound re-derived (payoff Lipschitz in the population, a unilateral deviator moves the self-inclusive population by (1/N)(marg σ − marg ρ), at most 2/N in ℓ¹, then equilibrium optimality); the ε-Nash notion (comparison payoff on path, deviations over all of Inv, own state included) is standard; congestion example L = 1 valid. Should-fixes applied: Scope no longer claims the frequency game coincides in expectation with the stochastic game (they can differ by an O(1/N) own-state term); "unilateral" deviations; 1/N rate contrasted with O(1/√N) stochastic rates; Kalai cited as motivation; IsLipschitz over all m documented (McShane); congStay noted as exactly Nash (not formalized). Round 2 (PASS): all items fixed; nit applied ("can differ").

Reverifiers: #print axioms standard only (8 frozen statements, all [propext, Classical.choice, Quot.sound]); leanchecker exit 0; nanoda clean (11102 decls). Full `lake build` clean (9036 jobs). Blueprint sec:mfg_ergodic_nplayer builds, 0 undefined references, all \lean names checked.

## Round 1

**Verdict: PASS with should-fix**

Subject: `out/ErgodicNPlayer.lean` (statements only, proofs stripped), against `Ergodic-stripped.lean`, `context-defs.txt` and `Frozen.lean`.

## Re-derivations

**The ε-Nash notion.** In the symmetric profile every player uses ρ, so the population, own state included, is (1/N)·N·marg ρ = marg ρ (devPop N ρ ρ = marg ρ for N > 0). The on-path payoff is therefore `payoff (marg ρ) ρ`, which is the comparison used. When player i deviates to σ, the population is ((N−1)/N) marg ρ + (1/N) marg σ. This includes the deviator's own state, so it is the right population after a deviation. The deviator is paid `payoff (devPop) σ`, which is the right deviation payoff. Deviations range over all of `Inv`, which is the whole strategy set of the frequency game. The notion is the standard unilateral ε-Nash notion and is not too weak.

**The bound 2L/N.**
1. payoff m σ − payoff m' σ = Σ_p σ_p (r m p − r m' p) ≤ Σ_p σ_p · L‖m−m'‖₁ = L‖m−m'‖₁. This uses σ ≥ 0 and Σσ = 1, so `hσ : σ ∈ SA` is needed and is enough.
2. devPop − marg ρ = (1/N)(marg σ − marg ρ). Both marginals are distributions (`marg_mem`), and the ℓ¹ distance between two distributions is at most 2. So ‖devPop − marg ρ‖₁ ≤ 2/N, with `0 < N` needed for the division.
3. payoff(devPop) σ ≤ payoff(marg ρ) σ + L·2/N ≤ payoff(marg ρ) ρ + 2L/N. The second step is equilibrium optimality (h.2 σ hσ) and needs L ≥ 0.

The constant is correct. It is tight in the generic ℓ¹ form: take σ with a marginal disjoint from marg ρ. Edge case N = 1: the bound becomes 2L, which is the trivial bound and is still true. Nothing is wrong there.

**The congestion example.** r m x a = c(x,a) − m x, so |r m x a − r m' x a| = |m x − m' x| ≤ Σ_y |m y − m' y|. The constant L = 1 is valid, and L = 1 ≥ 0. `cong_epsNash` then follows from `epsNash` with `cong_isErgodicEq`, and 2·1/N = 2/N.
- Sharper facts, not claimed by the file: on the 2-point simplex, |m x − m' x| = ‖m−m'‖₁/2, so L = 1/2 also works. More strongly, with μ = marg σ, payoff(devPop) σ ≤ −[(N−1)/(2N) + Σμ_x²/N] ≤ −1/2 = payoff(marg congStay) congStay, because Σμ² ≥ 1/2. So congStay is an **exact** Nash equilibrium of every N-player frequency game. The 2/N claim is true but very loose.

**Hypotheses.** None is vacuous. `IsLipschitz` is satisfiable: `cong_isLipschitz` proves it. `IsErgodicEq` is satisfiable (`exists_ergodicEq`, `cong_isErgodicEq`). With L < 0 the inequality fails for any m ≠ m', so requiring `0 ≤ L` loses nothing.

## Must-fix

None.

## Should-fix

1. **The scope remark overclaims ("for payoffs affine in m and independent players these coincide in expectation").** Take the stochastic N-player game with the empirical measure including the player's own state, and r affine in m, r = c + Σ_y k(x,a,y) m(y). The own-state term is E[k(x^i_t, a^i_t, x^i_t)]/N. This is not Σ_{x,a} σ(x,a) Σ_y k(x,a,y) marg σ(y)/N, because a player's own state is perfectly correlated with itself. Congestion example: the stochastic self term is Σ_x μ_x/N = 1/N, while the frequency model gives Σ_x μ_x²/N. The two coincide only up to O(1/N). The equivalence also needs stationarity of each chain (or Cesàro limits that exist, plus the multichain caveats). Suggested fix: say they agree up to an O(1/N) self-interaction term, or that they coincide when own state is excluded from the population. Alternatively, drop the claim.
2. **The scope wording "Only symmetric deviations from the symmetric profile are considered" is wrong.** The deviations are *unilateral*: one player deviates and the others keep playing ρ. They are not symmetric. Reword to "only unilateral deviations from the symmetric profile".
3. **The rate needs context.** ε_N = 2L/N is O(1/N) only because the frequency game has no sampling noise. In the cited stochastic results (Huang–Malhamé–Caines; Carmona–Delarue II ch. 6), the rates are O(1/√N) or worse, and they come from the law of large numbers or propagation of chaos. A sentence saying the 1/N rate is not the stochastic rate would prevent misreading. Kalai (2004) is about ex-post robustness of equilibria in large games, a different notion. Cite it as related or motivating, not as the source of this result.
4. **`IsLipschitz` quantifies over all m, m' : X → ℝ, not over distributions.** This is stronger than the proof uses: the proof only evaluates r at devPop and marg ρ, which are distributions. It excludes, for example, r = m(x)², which is Lipschitz on the simplex but not globally. It is harmless in substance, because a McShane extension of r(·,x,a) from the simplex keeps the same constant and continuity, and the parent file has the same convention. Still, either restrict the definition to `Distributions X` or add a sentence to the docstring as `MFG/Ergodic` does.
5. **Optional: the congestion docstring.** It could say that congStay is in fact an exact Nash equilibrium of the N-player frequency game, so the 2/N figure is not read as a real incentive to deviate.
6. **Minor.** The N-player payoff of a general profile is never defined. The theorem is stated directly through devPop and marg ρ. This is acceptable, and the module docstring explains it. A `profPayoff` definition with a lemma `devPop N ρ ρ = marg ρ` would make the link to "the N-player game" explicit.

## Frozen-file match

- `frozen_ernp_payoff_sub_le`, `_l1_devPop_le`, `_epsNash`, `_cong_isLipschitz` and `_cong_epsNash` match the source statements token for token: same binders, same hypothesis names and the same conclusions, including `2 * L / N` and `2 / N`.
- The definition pins restate the definitions faithfully:
  - `frozen_ernp_l1_eq` (`∑ y, |m y - m' y|`).
  - `frozen_ernp_isLipschitz_iff` (`0 ≤ L ∧ ∀ m m' x a, ... ≤ L * l1 m m'`).
  - `frozen_ernp_devPop_eq` (`((N - 1 : ℝ) / N) * marg ρ y + (1 / N) * marg σ y`).
- The `omit` annotations are consistent with what each definition uses: l1 needs only `Fintype X`, and devPop/marg need only `Fintype A`.
- `l1_le_two` is auxiliary and correctly left unfrozen.
- `Inv`, `payoff`, `IsErgodicEq`, `congGame` and `congStay` are said to be pinned in `Audit/Statements/MFGErgodic`. That file was not provided, so I did not verify it.
- I could not compile here (no Lean toolchain on PATH), so the warning-free claim is unchecked.

## Round 2

**Verdict: PASS**

Subject: `out/ErgodicNPlayer.lean` (statements only), checked against `src/ErgodicNPlayer.lean`, `Ergodic-stripped.lean`, `context-defs.txt`, `Frozen.lean` and `FrozenErgodic.lean`. The source and the subject differ only in proof bodies (`diff` shows nothing but proof-to-`sorry` hunks), so all statements and docstrings are identical. No Lean toolchain is available here, so the warning-free compile claim is not re-checked.

## Round-1 items
1. **Scope overclaim about "coinciding in expectation".** Fixed. The docstring now says the two notions differ even for affine payoffs with independent players, through the player's own state (an O(1/N) discrepancy). This is correct. In the congestion example the own-state term is 1/N in the stochastic game and Σμ²/N in the frequency game.
2. **"Symmetric" → "unilateral".** Fixed ("Only unilateral deviations from the symmetric profile...").
3. **1/N rate versus O(1/√N) stochastic; Kalai as motivation.** Both fixed. The scope says the 1/N rate reflects the absence of sampling noise. The header cites Kalai (2004) "for the motivating idea" only.
4. **`IsLipschitz` is required for all m.** Documented in the scope with the McShane remark. The extension also keeps `r_cont`, because a Lipschitz function is continuous. The convention is harmless and is the same as in the parent file.
5. **Note that congStay is an exact Nash equilibrium.** Added to the `cong_epsNash` docstring, marked "not formalized". I re-checked the claim; see below.
6. **`profPayoff` / `devPop N ρ ρ = marg ρ` (minor).** Not added. The module docstring states the on-path population, which is enough. It remains optional.

## Re-derivations
- **The ε-Nash notion.** On path, devPop N ρ ρ = ((N−1)/N + 1/N)·marg ρ = marg ρ for N > 0, so the benchmark `payoff (marg ρ) ρ` is the on-path payoff. After a unilateral deviation to σ ∈ Inv (the full strategy set of the frequency game), the population includes the deviator's own state with weight 1/N, and the deviator is paid `payoff (devPop) σ`. This is the standard unilateral ε-Nash notion and is not weakened: deviations range over all of Inv and the population includes the player's own state.
- **The bound 2L/N.**
  - (a) payoff m σ − payoff m' σ = Σ σ_p (r m p − r m' p) ≤ L‖m−m'‖₁, which needs σ ≥ 0 and Σσ = 1 (`hσ : σ ∈ SA`).
  - (b) devPop − marg ρ = (1/N)(marg σ − marg ρ), and the ℓ¹ distance between two distributions is at most 2. Together these give ≤ 2/N, which needs N > 0.
  - (c) payoff(devPop) σ ≤ payoff(marg ρ) σ + L·(2/N) ≤ payoff(marg ρ) ρ + 2L/N. The first step needs L ≥ 0 and the second uses `h.2 σ hσ`.
  - The constant is correct, and it is tight for the generic ℓ¹ argument (take marg σ disjoint from marg ρ). At N = 1 the bound becomes 2L, which is the trivial bound and is still true.
- **The congestion example.** |r m x a − r m' x a| = |m x − m' x| ≤ ‖m−m'‖₁, so L = 1 is valid. Because Lipschitz continuity is required for all m, L = 1 is the best constant (take m − m' supported on x). On the simplex alone, 1/2 would do.
  - Exact Nash check: let μ = marg σ. Then payoff(devPop) σ ≤ −Σ_x μ_x·devPop_x = −(N−1)/(2N) − Σμ²/N ≤ −1/2 = payoff(marg congStay) congStay, since Σμ² ≥ 1/2. So the docstring's "exact Nash" claim is true.
- **Hypotheses.** None is vacuous. `IsLipschitz` is satisfied by `cong_isLipschitz`, and `IsErgodicEq` by `cong_isErgodicEq` and `exists_ergodicEq`. Requiring L ≥ 0 loses nothing, because for m ≠ m' the inequality fails whenever L < 0.

## Must-fix
None.

## Should-fix
None blocking. Optional nits:
- In the scope, "The two differ even for payoffs affine in m" would be more precise as "can differ". They agree when r does not depend on the player's own-state coordinate, for example when r is constant in m.
- The `cong_epsNash` docstring could add that the constant 1 is forced by the all-m Lipschitz convention.
- The round-1 optional `profPayoff` lemma is still absent. This is acceptable.

## Frozen-file match
- `frozen_ernp_payoff_sub_le`, `_l1_devPop_le`, `_epsNash`, `_cong_isLipschitz` and `_cong_epsNash` match the source token for token: same binders, same hypotheses, and conclusions including `2 * L / N` and `2 / N`.
- The pins `l1_eq`, `isLipschitz_iff` and `devPop_eq` restate the definitions verbatim.
- The `omit`s fit the instances used: l1 needs only `Fintype X`, and devPop needs only `Fintype A` (through marg).
- `l1_le_two` is auxiliary and correctly left unfrozen.
- The `FrozenErgodic.lean` pins (`Inv`, `payoff`, `IsErgodicEq`, `congGame.P/r`, `congStay`) match `Ergodic-stripped.lean` verbatim.
- The `SA`/`marg` pins in `MFGStationary` were not provided, so they are not verified.
