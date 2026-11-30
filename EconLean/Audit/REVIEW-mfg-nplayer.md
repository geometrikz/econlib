# Review record: MFG equilibria as approximate N-player equilibria (Macro/MFG/NPlayer.lean)

Context-isolated adversarial review, two rounds, 2026-11-30. Nothing WRONG. Frozen statements: Audit/Statements/MFGNPlayer.lean (frozen_mfgn_*, 9, with rfl pins for emp, iidMean, profLaw, costN, IsEpsNash). Reverifiers: standard axioms, leanchecker exit 0, nanoda no typechecker errors.

Disposition: round-1 MINOR points disclosed or fixed (own-state deviation class in docstrings, Euclidean vs l1 norm, N = 1 junk, header wording, citation). Round-2 citation point fixed.

## Round 1

# Adversarial review: `Macro/MFG/NPlayer.lean` (statements only)

References checked against: Gomes–Mohr–Souza 2010 (discrete-time finite-state MFG),
Carmona–Delarue 2018 vol. II ch. 6, Huang–Malhamé–Caines 2006. Proofs are `sorry` and were
not judged. Supporting files: `LasryLions.lean` (Game, Policy, flow, cost, IsEquilibrium), `Bellman.lean`.

**Verdict: no WRONG findings.** The headline theorem is a correct, non-vacuous statement of the
standard "MFE gives an ε_N-Nash equilibrium" bridge at the usual O(1/√N) rate. The deviation class
is narrower than in parts of the literature, but the docstring says so. There are a few MINOR
docstring and citation issues.

## Frozen.lean consistency
OK. Every frozen statement (`emp`, `iidMean`, `profLaw`, `profLaw_succ`, `costN`, `IsEpsNash`,
`iidMean_sqDist_le`, `isEpsNash_of_isEquilibrium`, `tendsto_epsNash_bound`) matches the library
text exactly: the same hypotheses, the same ε expression `2 * ((g.T + 1) * (K / √(card P - 1)))`, and
the same `1 < Fintype.card P`. The `rfl` and `Iff.rfl` proofs pin the definitions.

## Definitions

1. **`profLaw` = ∏ₖ flow (pol k) t (y k)**: OK. Each player starts from m₀ independently and moves
   by her own row `pol k t (y k)`, independently of the others. So the profile is a product chain, and
   its time-t marginal is the product of the individual flows. `profLaw_succ` states the product-kernel
   recursion correctly. This correctly models independent play under own-state Markov policies. For
   non-admissible policies the values are junk, which is harmless because all uses involve admissible
   policies.

2. **`costN`**: OK. Player i's ex-ante expected cost is
   Σ_{t<T} E[L(t, x_i, pol i t x_i) + F_t(emp_{-i})(x_i)] + E[G(emp_{-i})(x_i)], and emp_{-i} is the
   empirical measure of the N−1 other players. This matches the GMS / Carmona–Delarue N-player
   cost. Some references include the player herself in the empirical measure, which changes the cost by
   O(K/N) and does not affect the rate. The control cost is separable (no interaction through `L`),
   which is consistent with `Game`.
   - MINOR (junk): for N = 1, `{j // j ≠ i}` is empty, so `emp` = 0/0 = the zero function. That is not a
     distribution, and `costN` evaluates `F` and `G` at a non-distribution. The value is meaningless but
     harmless, because the bridge theorem assumes `1 < card P`.

3. **`IsEpsNash`**: OK as an ε-Nash notion. It is ex-ante (expected cost under m₀) and unilateral
   (`Function.update pol i β`), with deviations β ranging over all admissible Markov policies of the
   player's *own* state.
   - MINOR (deviation class, disclosed): this is the "distributed / decentralized information"
     notion. Because the others' states are independent of player i's trajectory, own-history and
     randomized deviations gain nothing over own-state Markov policies. So the class is WLOG among
     deviations based on own information. It is strictly narrower than closed-loop, full-information
     deviations (feedback on the whole profile), which Carmona–Delarue II ch. 6 and the finite-state
     literature (e.g. Cecchin–Pelino) also treat at the same O(1/√N) rate. Feedback on emp_{-i} could
     exploit fluctuations of order K/√N, so the full-information result is genuinely stronger. The
     module docstring's **Scope** section says this, but the `IsEpsNash` docstring says "any admissible
     Markov policy" without "of her own state". Suggest adding those words.

4. **`iidMean`, `emp`**: OK. `iidMean` is the expectation under the product measure m^{⊗Q}. When Q is
   empty it reduces to h of the unique profile, which is consistent.

## Lipschitz hypotheses
OK, with one MINOR note.
- They are stated only on distributions (`IsDist μ → IsDist ν`), only for t < T (the only dates that
  `costN` uses), uniformly in x, and with a common constant K for F and G (take the max). This is the
  right domain.
- They are satisfiable and non-vacuous. `example₁` (F t μ x = μ x, G = 0) satisfies them with K = 1,
  since |μ x − ν x| ≤ ‖μ − ν‖₂, and it has an equilibrium. Constant F and G give K = 0, and the theorem
  then correctly yields an exact Nash equilibrium.
- MINOR (norm choice): Euclidean-K-Lipschitz is a *stronger* assumption than K-Lipschitz in TV/ℓ¹
  (or W₁), the norm usual in the literature. ℓ¹-K-Lipschitz only gives Euclidean K√|X|-Lipschitz. The
  apparently dimension-free rate (E‖emp − m‖₂² ≤ 1/n) therefore hides a √|X| factor when F is
  naturally ℓ¹-Lipschitz. This is not wrong, but a docstring remark would help readers.

## LLN and variance statements
OK.
- `iidMean_ind`, `iidMean_ind_ind` (j ≠ k) and `iidMean_cov` (Var = m − m², Cov = 0) are correct
  under `IsDist m`.
- `iidMean_emp_sq`: E(emp x − m x)² = m x(1 − m x)/n is correct and needs n > 0.
- `iidMean_sqDist_le`: E Σₓ (emp − m)² ≤ 1/n is correct (the exact value is (1 − Σm²)/n).
- `emp_isDist` correctly needs n > 0.
- `iidMean_sqrt_le` (Jensen) is correct because the weights sum to 1.
- `iidMean_mono` correctly needs nonnegative weights.
- `abs_iidMean_sub_le` assumes Lipschitz continuity only at m, which is weaker and fine. Its bound
  K/√n follows from E|ΔF| ≤ K·E‖·‖₂ ≤ K·√(E‖·‖₂²).
- MINOR (docstring): the module header attributes the equality E Σₓ(...)² = (1 − Σm²)/n to
  `iidMean_emp_sq`. That theorem is per state x, and the summed equality is not stated anywhere (only
  the ≤ 1/n bound).

## The bound ε = 2(T+1)K/√(N−1)
OK, and the order is right.
- Argument: the N−1 others are i.i.d. from flow α t = m t (by `consistent`). So `costN_eq_costAgainst`
  together with `abs_iidMean_sub_le` (n = N−1) and `abs_costAgainst_sub_le` (T flow dates plus 1
  terminal date, giving the factor T+1) puts both the on-path cost and any deviation's cost within
  (T+1)K/√(N−1) of the mean field costs.
- Optimality in `IsEquilibrium` is population-level ex-ante, against the same admissible Markov class,
  which matches the ex-ante `IsEpsNash`. Together these give the factor 2.
- The rate O(N^{-1/2}) matches finite-state results. Continuous-state results, as in Carmona–Delarue,
  are slower because of empirical-measure convergence in W₁.
- The bound holds non-asymptotically for every N ≥ 2.
- `costN_eq_costAgainst`: the statement is correct. It needs admissibility of α only, not of `pol i`,
  which is fine because the expected costs factor out of player i's marginal.
- `abs_costAgainst_sub_le` correctly needs β admissible.

## Junk values
OK.
- Empty X is impossible because `Game.m₀_dist` forces Σ m₀ = 1.
- In the main theorem, `hP : 1 < card P` makes √(N−1) > 0.
- In `tendsto_epsNash_bound`, N = 0 gives √(−1) = 0 and so a value of 0, and N = 1 divides by 0. Both
  are junk at finitely many N and do not affect the limit, which holds for every real K.
- `card_others` is correct.

## Docstrings and citations
- MINOR (citation): the module header and the bridge theorem cite "Gomes–Mohr–Souza 2010, §5" for the
  N-player approximation. To this reviewer's knowledge, GMS 2010 (JMPA) covers existence, uniqueness and
  convergence to stationarity of the discrete-time finite-state MFG. The N-player approximation results
  of that group are in Gomes–Mohr–Souza 2013 (continuous-time finite state, AMO). Please verify the
  section reference or change the citation.
- Huang–Malhamé–Caines 2006 is a continuous-state (diffusion) result, so citing it "in spirit" is
  acceptable.
- MINOR: the bridge theorem's docstring could say "ε-Nash with respect to own-state Markov deviations".
  The module Scope section already says this.
- The "No overclaims" check is otherwise OK. Scope correctly disclaims the continuity-only case, the
  converse (limits of N-player equilibria), and asymmetric profiles.

## Summary table
| Item | Class |
|---|---|
| Frozen = library | OK |
| profLaw / profLaw_succ | OK |
| costN (emp of others) | OK; N = 1 junk is MINOR |
| IsEpsNash | OK; deviation class narrower than full-information deviations (disclosed) is MINOR |
| Lipschitz hypotheses | OK; hidden √\|X\| factor from the Euclidean norm vs ℓ¹ is MINOR |
| LLN and variance lemmas | OK; header slightly misdescribes `iidMean_emp_sq` (MINOR) |
| ε = 2(T+1)K/√(N−1) | OK, correct order |
| tendsto | OK |
| GMS 2010 §5 citation | MINOR (likely the 2013 paper) |

## Round 2

# Adversarial review, round 2: `Macro/MFG/NPlayer.lean` (statements only)

I checked the file against Gomes–Mohr–Souza 2010 (discrete-time, finite-state MFG), Huang–Malhamé–Caines 2006 and
Carmona–Delarue 2018 vol. II ch. 6. The supporting files were `LasryLions.lean`, `Bellman.lean` and `Frozen.lean`.
Proofs are `sorry` and were not judged. I formed my own view first and only then compared it with round 1.

**Verdict: no WRONG findings. One MINOR finding remains, about a citation in a docstring.**

## Independent check

- **Frozen = library: OK.** All nine frozen statements match the library text token for token.
  - Checked: the hypotheses `hK`, `hFL`, `hGL` and `hP : 1 < Fintype.card P`; the ε expression
    `2 * ((g.T + 1) * (K / Real.sqrt (Fintype.card P - 1)))`; the `tendsto` function; and the definitional
    `rfl` and `Iff.rfl` pins for `emp`, `iidMean`, `profLaw`, `costN` and `IsEpsNash`.
  - The instance arguments are compatible. `profLaw` and `emp` do not use the `DecidableEq P` and
    `DecidableEq Q` variables, so the frozen copies can leave them out.
- **`profLaw` / `profLaw_succ`: OK.** `profLaw` is the product of the individual flows. `profLaw_succ` is the
  correct recursion for the product kernel. Together they model players who start i.i.d. from `m₀` and move
  independently under policies that depend on their own state.
- **`costN`: OK.**
  - It is player i's ex-ante expected cost: the control cost at the player's own state and action, plus
    `F t (emp_{-i})` for t < T, plus `G (emp_{-i})` at T.
  - This matches `Game.cost` and the standard N-player cost.
  - Leaving player i out of the empirical measure is a convention. Including her would change the cost only by
    O(K/N).
- **`IsEpsNash`: OK.** It is unilateral (`Function.update`), ex-ante, and allows all admissible Markov deviations
  that depend on the player's own state. It is consistent with the population-level ex-ante optimality in
  `IsEquilibrium`, which is what gives the factor 2.
- **Lipschitz hypotheses: OK.**
  - They are assumed only on distributions and only for t < T.
  - They are not vacuous: `example₁` satisfies them with K = 1, and constant costs satisfy them with K = 0,
    which gives an exact Nash equilibrium.
  - When N ≥ 2, the others' empirical measure is a distribution, so the hypotheses cover every case the theorem
    uses.
- **LLN and variance lemmas: OK.**
  - The covariance and variance identities are right under `IsDist m`.
  - `iidMean_emp_sq` and `emp_isDist` correctly need n > 0.
  - Jensen (`iidMean_sqrt_le`) holds because the weights sum to 1.
  - `abs_iidMean_sub_le` needs Lipschitz continuity only at `m`, which is a weaker and harmless hypothesis.
- **Bound ε = 2(T+1)K/√(N−1): OK.**
  - The factor T+1 counts T flow dates plus the terminal date (`abs_costAgainst_sub_le`).
  - The factor 2 comes from comparing both the on-path cost and the deviation cost with the mean field costs.
  - The O(N^{-1/2}) rate is the standard one for finite-state problems.
  - The bound is non-asymptotic for every N ≥ 2.
  - `costN_eq_costAgainst` correctly needs only α to be admissible.
- **`tendsto_epsNash_bound`: OK.** At N = 0 and N = 1 the expression takes junk values (`√(−1) = 0` and division
  by 0). These are finitely many N and do not affect the limit, which holds for any real K.
- **Scope disclosures: OK.** The docstrings disclose the following:
  - the deviation class is restricted to policies of the player's own state;
  - the symmetric profile is the only one treated;
  - the converse direction is not formalized;
  - the continuity-only case gives no rate;
  - the Euclidean norm hides a √|X| factor when F is naturally ℓ¹-Lipschitz;
  - the case N = 1 gives junk values.

## Status of round-1 MINOR points

| Round-1 MINOR | Status |
|---|---|
| N = 1: `emp` of an empty population is the zero (junk) distribution | **Disclosed.** The module Scope now states it and notes that the theorems assume N ≥ 2. |
| `IsEpsNash` docstring lacked "of her own state" | **Fixed.** The docstring now says "any admissible Markov policy *of her own state*" and explains what is excluded. |
| Euclidean norm vs ℓ¹/TV hides a √\|X\| factor | **Disclosed.** Scope now says that ℓ¹-K′-Lipschitz implies Euclidean-K′√\|X\|-Lipschitz, so the bound is not dimension-free in that sense. |
| The header misdescribed `iidMean_emp_sq` as a summed equality | **Fixed.** The header now says "`E (emp x - m x)² = m x (1 - m x)/n` for each state" and states only the ≤ 1/n bound for the sum. |
| Citation "GMS 2010, §5" for the N-player result | **Partly fixed.** See the MINOR finding below. |
| The bridge-theorem docstring lacked "own-state deviations" | **Fixed.** It now reads "against deviations to Markov policies of the player's own state". |

## Remaining finding

- **MINOR (citation).** The module header is fixed: it cites GMS 2010 for the model and HMC 2006 and CD 2018 for the
  approximation result "in spirit". The docstring of `isEpsNash_of_isEquilibrium`, however, still opens with
  "Mean field equilibria are approximate Nash equilibria of large finite games (Gomes–Mohr–Souza 2010;
  Carmona–Delarue 2018, ch. 6)", which credits GMS 2010 with the N-player result. As far as I know, GMS 2010 has no
  N-player approximation theorem; the closest result from that group is GMS 2013, in continuous time. Two possible
  fixes:
  - cite GMS 2010 for the model only, for example "model of GMS 2010; approximation result as in HMC 2006 /
    CD 2018 ch. 6"; or
  - add GMS 2013 if that is the source intended.

  This affects only the attribution. The statement itself is correct.

## Summary

| Item | Class |
|---|---|
| Frozen = library | OK |
| profLaw, profLaw_succ, costN, IsEpsNash | OK |
| Lipschitz hypotheses, LLN lemmas | OK |
| ε bound and tendsto | OK |
| Round-1 MINORs | 5 of 6 fixed or disclosed; the citation is partly fixed |
| Bridge-theorem docstring still credits GMS 2010 with the N-player result | MINOR |
