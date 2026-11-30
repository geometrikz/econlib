# Review record: Becker's irrational consumers (Bridges/Behavioral/Becker.lean)

Context-isolated adversarial review, two rounds, 2026-11-30. Frozen statements: Audit/Statements/Becker.lean (frozen_becker_*, 13, with unfolding lemmas for IsShare, shareDemand, aggDemand, avgShare). Reverifiers: standard axioms, leanchecker exit 0, nanoda no typechecker errors.

Disposition: round-1 W1 (fixed share rules are Cobb–Douglas, hence rational) fixed by reframing the docstrings and adding integral_shareDemand_family (shares drawn afresh at each price from a price-dependent symmetric distribution). M1, M2, M4 disclosed; M3 harmless. Round-2 N1–N4 (docstring wording) fixed.

## Round 1

# Adversarial review: `Becker.lean` (statements only)

Scope: statements and definitions in `out/Becker.lean`, checked against Becker (1962), MWG ch. 2 (Prop. 2.F.1, Slutsky compensation) and MWG Ex. 3.D.1. Proofs are `sorry` and were not judged.

## Frozen.lean consistency: OK
Every frozen headline (`cost_shareDemand`, `compensated_law_shareDemand`, `aggDemand_eq_cdDemand`, `demand_aggDemand`, `aggDemand_strictAnti`, `compensated_law_aggDemand`, `integral_share`, `integral_shareDemand`) matches the library statement token for token. That includes binder order, hypothesis names, and the `omit [Fintype ι]` on `aggDemand_strictAnti`, which Frozen reproduces by declaring only `[Fintype A]`. The definitional equations for `IsShare`, `shareDemand`, `aggDemand` and `avgShare` are frozen by `Iff.rfl` / `rfl`. The helper lemmas (`one_le_sum_mul_sum`, `sum_avgShare`, `share_le_one`, `integrable_share`) are not frozen, which is acceptable.

## Findings

### W1 (WRONG, docstring and framing): share-rule consumers are rational
The module header says "Nothing is maximized" and "no individual is rational". The `demand_aggDemand` docstring says "irrational individuals". Both are false for the model as defined. A consumer with a fixed, price-independent share vector `σ` and income `w` has demand `σ i * w / p i`. That is exactly the Cobb–Douglas Walrasian demand with exponents `σ` (MWG Ex. 3.D.1). With zero shares it is still rationalizable, by the utility `Π_{σ i > 0} x i ^ σ i`. So every deterministic share-rule consumer satisfies WARP and is utility-maximizing.

As a result, the deterministic results show nothing "without rationality":
- `compensated_law_shareDemand` and `compensated_law_aggDemand` are the compensated law for Cobb–Douglas consumers.
- `aggDemand_eq_cdDemand` and `demand_aggDemand` are the classical aggregation of Cobb–Douglas consumers with fixed incomes.

The theorems themselves are true. Only the economic reading is overclaimed. Becker's irrationality is randomness ("impulsive") or inertia, and only the random-consumer section models that. Fix: reword. Becker's actual lesson is that the budget constraint alone, not the choice rule, forces these properties. Share rules are a tractable class of choice rules that turn out to coincide with Cobb–Douglas rationality, and the irrationality enters only through the random draw.

### M1 (MINOR): the compensated law is weak only
MWG Prop. 2.F.1 states the compensated law with strict inequality whenever `x(p',w') ≠ x(p,w)`. Here `(p'−p)·(x'−x) = w(1 − (Σσr)(Σσ/r))`. For `w > 0` this is strictly negative exactly when `x' ≠ x`, so the strict form holds and could be stated. The current statement is correct but weaker than the result it cites.

### M2 (MINOR): individual incomes may be negative
`aggDemand_eq_cdDemand` and `demand_aggDemand` require only `0 < Σ w a`. Individual incomes can therefore be negative. This gives negative individual bundles and possibly negative `avgShare` in `aggDemand_eq_cdDemand`, which is then an algebraic identity rather than a "Cobb–Douglas" statement. `demand_aggDemand` is protected by `hpos`. Nothing is false, but "population of consumers" implicitly assumes `w a ≥ 0`. Consider adding that hypothesis or noting it.

### M3 (MINOR): `hpos` in `demand_aggDemand` is stronger than needed
Zero average shares still give a unique Cobb–Douglas optimum (`x i = 0`), so `0 ≤ avgShare` would do. `[Nonempty ι]` is redundant because it follows from `hσ` and `hW`. Both are harmless.

### M4 (MINOR): random consumer — expectation vs. market, and budget line vs. set
`integral_shareDemand` gives the expected demand of one random consumer. Becker's claim concerns the market average over many households, which needs only linearity or a law of large numbers. This is not formalized, but it is a standard step.

Uniformity on the budget plane (the boundary) maps, by the linear map `x i = s i w / p i`, to uniformity on the share simplex, which is symmetric. So the theorem covers Becker's opportunity-boundary case, and the header honestly says this link is not formalized.

If the intended claim is uniform on the whole budget set `{x ≥ 0, p·x ≤ w}`, the centroid is `w/((n+1) p i)`. That distribution is not supported on the simplex, so `hs` excludes it and the theorem does not cover it. The header correctly says "budget plane". The caller's phrase "uniform-on-budget-set" would be an overreading.

Symmetry is used only to pin the exponents to `1/n`. The downward slope of expected demand holds for any price-independent share distribution. The hypotheses are satisfiable: for example, the Dirac measure at `(1/n,…,1/n)`, or the Dirichlet(1,…,1) distribution. `Measure.map` is applied to a measurable map, so `hsym` is not vacuous through junk `map = 0`.

## OK items
- **Sign and notion of the compensated law: OK.** The Slutsky compensation `w' = cost p' (shareDemand σ p w) = p'·x(p,w)` is the correct notion for MWG 2.F.1 (not Hicksian). The sign `≤ 0` is correct. The expression reduces to `w(1 − (Σσr)(Σσ/r)) ≤ 0`, and `hw : 0 ≤ w` is needed for this.
- **`cost_shareDemand`: OK.** True for every `w`, given positive prices.
- **`one_le_sum_mul_sum`: OK.** Weighted Cauchy–Schwarz with weights summing to 1.
- **`aggDemand_eq_cdDemand`: OK.** `cdDemand` divides by `Σ avgShare = 1`, and the identity holds for every `p`, including the junk value 0 when `p i = 0`. Zero total income is excluded by `hW`, which avoids the junk `avgShare = 0`.
- **`demand_aggDemand`: OK.** Positive exponents that sum to 1, positive prices and positive wealth give a unique Cobb–Douglas maximizer (Ex. 3.D.1).
- **`aggDemand_strictAnti`: OK.** Total spending on good `i` is fixed, so demand equals `(Σ σ a i w a)/p i`, which is strictly decreasing for `p i > 0`. Other prices are free, which is correct because there are no cross effects.
- **`compensated_law_aggDemand`: OK.** Each consumer is compensated individually (as in MWG 4.C), and the result is the sum of the individual inequalities.
- **`integral_share` / `integral_shareDemand`: OK.** Exchangeability plus `Σ σ = 1` gives `E σ i = 1/n`. `cdDemand (fun _ => 1) p w i = w/(n p i)` matches, including the junk value when `p i = 0`. Empty `ι` makes `hs` unsatisfiable under a probability measure, so that case is vacuous rather than false.
- **Empty population: OK.** `hW` fails, so the population theorems are vacuous there, and the two compensated / strict theorems are trivially or correctly handled.

## Verdict
No statement is mathematically wrong, no hypothesis is vacuous, and Frozen matches exactly. One WRONG-level docstring issue (W1): the deterministic share-rule consumers are Cobb–Douglas-rational, so the "irrational / nothing maximized" framing is an overclaim for every result except the random-consumer pair. Four MINOR points (M1–M4).

## Round 2

# Adversarial review, round 2: `out2/Becker.lean` (statements only)

Scope: statements, definitions and docstrings in `out2/Becker.lean`, checked against Becker (1962), MWG ch. 2 (Prop. 2.F.1, Slutsky compensation) and MWG Ex. 3.D.1. Proofs are `sorry` and were not judged.

## Frozen.lean consistency: OK
All 13 frozen statements match the library token for token: the 4 definitional equations and the 9 headlines, including the new `integral_shareDemand_family`. Binder order, hypothesis names and instance arguments all agree. The `omit [Fintype ι]` on `aggDemand_strictAnti` is mirrored by declaring only `[Fintype A]`.

## Own findings (formed before reading round 1)

### Statements: all OK
- **`compensated_law_shareDemand` / `_aggDemand`: OK.**
  - The compensation is Slutsky-style, `w' = p'·x(p,w)`, as in MWG 2.F.1, and the sign is right.
  - The expression reduces to `w(1 − (Σσr)(Σσ/r))`, so `hw : 0 ≤ w` is needed and present.
  - In the aggregate version each consumer is compensated individually.
- **`aggDemand_eq_cdDemand`, `demand_aggDemand`, `aggDemand_strictAnti`, `cost_shareDemand`: OK.** The reasons are unchanged from round 1. The junk values at `p i = 0` agree on both sides of each equation.
- **`integral_share` / `integral_shareDemand`: OK.**
  - The hypotheses are satisfiable: a Dirac measure at the uniform share vector, or Dirichlet(1,…,1).
  - `σ ∘ e` is measurable, so `hsym` is not vacuous through a junk `map = 0`.
  - For empty `ι`, `hs` cannot hold under a probability measure, so that case is vacuous.
- **`integral_shareDemand_family` (new): OK.**
  - It is the pointwise-in-`p` version of `integral_shareDemand`. It quantifies over all `p`, but the identity also holds at junk prices.
  - The "irrational" reading is legitimate. A price-dependent symmetric family can produce WARP violations, for example by putting the mass at `p` on permutations of a vector `v(p)`.
  - The docstring correctly says "need not".

### Docstrings / framing
- **MINOR N1: the "budget constraint alone" opening overstates what is formalized.** The header opens with Becker's thesis that downward slope "follows from the budget constraint alone". In the formalization, the symmetry hypothesis `hsym` does substantive behavioural work. Without it, a price-dependent `ν p` can tilt shares toward a good as its price rises. Example: a Dirac at `σ₁(p) = p₁²/100` (capped) makes expected demand `w p₁/100`, which rises in `p₁`. The header does mention the symmetry condition a few lines later, but it should say explicitly that symmetry, meaning no systematic price-driven bias, is the behavioural restriction that replaces rationality.
- **MINOR N2: the Scope paragraph is garbled and misattributes "impulsive".** It reads: "Fixed share rules shares do not depend on prices, which covers Becker's 'impulsive' consumers but not his 'inert' ones." Becker's impulsive households choose at random. They are modelled by the random section (`integral_shareDemand_family`, whose docstring itself says "impulsive"), not by fixed share rules, which are deterministic Cobb–Douglas. This sentence is a leftover of the round-1 framing and contradicts the corrected header. Suggested fix: "Random share draws model Becker's impulsive consumers; his inert consumers (who stay near past choices) are not modelled."
- **MINOR N3: the downward slope is claimed but not stated.** The docstring of `integral_shareDemand_family` says expected demand "falls in the own price". No theorem states this. It is trivial from `w/(n pᵢ)`, but it only holds for `w > 0` and `pᵢ > 0`, and the theorem allows any `w`. Either add the hypotheses to the docstring, or state a small anti-monotonicity corollary, which is the actual Becker headline.
- **MINOR N4: loose attribution.** `compensated_law_shareDemand` cites "(Becker 1962; …)". Becker's compensated-demand claim concerns the average behaviour of random households. The deterministic share-rule result is the Cobb–Douglas fact, so "cf. Becker 1962" or citing MWG alone would be more accurate.

## Round-1 points: status
- **W1 (WRONG, share-rule consumers are rational): FIXED.**
  - The header now says a fixed share rule "is behaviourally the Cobb–Douglas demand … so it is rationalizable", and that the fixed-rule results are classical Cobb–Douglas facts.
  - "Nothing is maximized" and "irrational individuals" are gone.
  - The irrational content is located in `integral_shareDemand_family`.
  - The only residue is the Scope sentence (N2).
- **M1 (weak compensated law): DISCLOSED.** Scope says "the strict form for `x' ≠ x` also holds but is not stated".
- **M2 (negative individual incomes): DISCLOSED.** Scope says only a positive total is required and the results "are meant for `w a ≥ 0`". This is acceptable, though adding `∀ a, 0 ≤ w a` would be cleaner.
- **M3 (`hpos` strict, `[Nonempty ι]` redundant): NOT ADDRESSED.** It is harmless and remains OK as is.
- **M4 (expectation vs. market; budget plane vs. budget set): DISCLOSED.**
  - "No law of large numbers … is formalized."
  - The budget-plane to simplex link is "not formalized".
  - The header now says "budget plane", which is correct. The uniform-on-the-whole-budget-set case, with mean `w/((n+1)pᵢ)`, is still not covered and not claimed.

## Verdict
No WRONG findings. The statements are mathematically sound, the hypotheses are satisfiable and Frozen matches exactly. W1 is fixed, and M1, M2 and M4 are disclosed. There are four new MINOR docstring issues: N2 is the one worth fixing (a garbled, contradictory Scope sentence), then N1 (symmetry is the real behavioural assumption) and N3 (stated slope needs `w > 0`), with N4 cosmetic.
