# Review: Hopenhayn–Prescott on the product space ℝ × Z (Macro/DP/MonotoneExistenceProd), batch B16

Disposition: two context-isolated adversarial rounds; no formal statement WRONG and no must-fix in either round. Round 1 (pass with should-fix): order is componentwise, slice identities and the factor-2 slice bound re-derived, the rate (1−δ)^⌊n/N⌋ carries no |Z| factor, the income–wealth example (persistence 3/4, monotone coupling, splitting at (1/2, 0) with δ = 1/4) checked, frozen statements match. Should-fixes applied: splitting does not require bounded range (½δ₀ + ½N(x,1) splits; it rules out drifting laws such as a Gaussian AR(1)); "full Hopenhayn–Prescott theorem" replaced by the uniform-splitting (Bhattacharya–Lee) form, with HP's compact-box/weak-convergence statement marked not proved; redundancy of hcauU and huniv noted. Round 2 (pass with should-fix, docstring only): applied "main theorem" for "full theorem" in both files; the HP equivalence is stated for a kernel on [a, b] (or one that first clamps into it); the monotonicity remark now says it is a joint-law condition implying, not implied by, stochastically increasing marginals in the whole state (a, z); "measurable upper set" made consistent. Not done (optional): generalizing Z beyond a finite linear order.

Reverifiers: #print axioms standard only (9 frozen statements, all [propext, Classical.choice, Quot.sound]); leanchecker exit 0; nanoda clean (38177 decls). Full `lake build` clean (8966 jobs). Blueprint sec:hp_product builds, 0 undefined references, all \lean names checked.

## Round 1


**Verdict: PASS with should-fix.** All headline statements are correctly stated, non-vacuous, and agree with the uniform-splitting (Bhattacharya–Lee / Kamihigashi–Stachurski) form of the monotone-mixing theorem. The should-fix items are docstring wording: one claim is false ("splitting requires bounded transitions"), one overclaims ("full Hopenhayn–Prescott theorem"), and two hypotheses are redundant.

## Re-derivations

**Order.** Mathlib's `≤` on `ℝ × Z` is the componentwise `Prod` order. Lexicographic order needs the `Lex` synonym, which is not used. So `Iic c = Iic c.1 ×ˢ Iic c.2` and `Ici c = Ici c.1 ×ˢ Ici c.2`. Both are measurable because `Z` is finite and `MeasurableSingletonClass` holds.

**Slice identity.** Claim: `Iic x × {z} = {z ≤ z'} \ ({z < z'} ∪ Ioi x × {z})`.
- Take `(a, z')` in the right-hand side. Then `z ≤ z'` and not `z < z'`, so `z' = z`. Also `(a, z) ∉ Ioi x × {z}`, so `a ≤ x`.
- Conversely, `(a, z)` with `a ≤ x` lies in `{z ≤ ·}`, is not in `{z < ·}`, and is not in `Ioi x × {z}`.
- Similarly, `univ × {z} = {z ≤ z'} \ {z < z'}`.

**Upper sets.**
- `snd⁻¹ Ici z` and `snd⁻¹ Ioi z` are upper, because `(a, w) ≤ (b, w')` implies `w ≤ w'`.
- `snd⁻¹ Ioi z ∪ Ioi x × {z}` is upper. Take `(a, z)` with `a > x` and `(b, w) ≥ (a, z)`. Then `b > x` and `w ≥ z`. Either `w > z`, which puts it in the first part, or `w = z`, which puts it in the second.
- The subset relations are clear.
- `slice_bounds` follows: `|Δ(A \ B)| ≤ |ΔA| + |ΔB| ≤ 2D` for nested `B ⊆ A`. ✓
- Remark: none of this uses linearity of `Z`. In a partial order, `z ≤ w` and `w ≠ z` already give `z < w`.

**Existence sketch.**
- By `monotone_contraction` with `μ` and `μκᵏ`, the slice CDFs and slice masses are uniformly Cauchy at rate `2(1-δ)^⌊n/N⌋`. This tends to 0 because `N > 0`, which `hN` supplies. Note that `n / 0 = 0` in Lean, so the rate would be constant without `hN`.
- `exists_limit_finite` then gives limits `ρᶻ`, and we put `π = Σ ρᶻ ⊗ δ_z`.
- Each slice of an upper set is an upper set of ℝ. `Ioi b = univ \ Iic b`, so the `Ioi` bounds hold. `abs_finite_upperSet_le` and summing over `z` then give `μₙ → π` in the upper-set distance.
- The total mass of `π` is 1, as the limit of the slice masses.
- A monotone kernel is non-expansive in this distance. To see this, write `g = κ(·)(U)` as `∫₀¹ 1{g>t} dt`. Each `{g > t}` is a measurable upper set. Hence `κπ = π` on measurable upper sets.
- These sets form a π-system (closed under ∩). By `generateFrom_upperSets_prod` they generate the σ-algebra, so `κπ = π`. ✓

**Contraction.** Let `f` be monotone with values in [0,1]. Splitting gives `κᴺf(x) ≤ (1-δ) sup f + δ f(c)` and `κᴺf(y) ≥ (1-δ) inf f + δ f(c)`. So `osc(κᴺf) ≤ (1-δ) osc f`, which yields the rate `(1-δ)^⌊n/N⌋`. `δ ≤ 1` follows from the hypotheses. ✓

**`exists_limit_finite`.**
- Uniform Cauchy gives a uniform limit `F`. `F` is monotone and right-continuous, since it is a uniform limit of right-continuous functions.
- `F(-∞) = 0`, because `limsup_{x→-∞} |F| ≤ r_n` for every `n`.
- `F(+∞) = M := lim ρₙ(ℝ)`. The Stieltjes measure of `F` is finite with mass `M`.
- Letting `k → ∞` in the Cauchy bounds gives the stated rate `r n`.
- `0 ≤ r n` follows from `k = 0`. ✓

**`abs_finite_upperSet_le`.**
- The upper sets of ℝ are `∅`, `ℝ`, `Ioi a` and `Ici a`.
- `∅` gives 0 ≤ ε, which uses `hε`.
- `Ici a = ⋂ Ioi (a - 1/n)`, so continuity from above for finite measures transfers the bound.
- Upper sets of ℝ are automatically measurable, so the lemma needs no measurability hypothesis. ✓

**Example `incomeWealth`.** `p(z) = P(z' = 0 | z)`, with `p(0) = 3/4` and `p(1) = 1/4`, so income stays the same with probability 3/4.
- *Monotone.* Represent the next state as `lo(x)` if `u < p(z)` and `hi(x)` otherwise, with `u ~ U[0,1]`. Then:
  - `lo ≤ hi` componentwise (`clamp/2 ≤ (clamp+1)/2` and `0 ≤ 1`);
  - `lo` and `hi` are monotone in `x`, because `clamp01` is;
  - `p` is antitone.

  So for each `u` the map is monotone in `x`. This is a monotone coupling, so the kernel is stochastically increasing for the componentwise order. ✓
- *Splitting at `c = (1/2, 0)` with `δ = 1/4`.* `Iic c = {a ≤ 1/2, z = 0}` contains `lo(x) = (clamp/2, 0)`, which has probability `p(z) ≥ 1/4`. `Ici c = {a ≥ 1/2}` contains `hi(x)`, which has probability `1 - p(z) ≥ 1/4`. ✓
- *Rate.* `N = 1`, so the rate is `(1 - 1/4)^(n/1) = (3/4)^n`. ✓
- *Docstring.* "Wealth' = (clamp₀₁(a) + z')/2, increasing in today's wealth and tomorrow's income" is accurate. Today's income enters only through the law of `z'`. ✓

## Must-fix

None.

## Should-fix

1. **False necessity claim about bounded transitions.** The Scope section of `MonotoneExistenceProd` says "the splitting condition is uniform in the initial state, so it requires bounded transitions". `MonotoneExistence` repeats this as "it needs transitions with bounded range", in both the Scope section and the `hopenhayn_prescott` docstring. This is false as stated.
   - Counterexample on ℝ: `κ(x) = ½δ₀ + ½N(x,1)`. It is stochastically monotone and satisfies splitting at `c = 0` with `δ = 1/2`, yet its range is unbounded.
   - What uniform splitting actually rules out is drift that carries the whole mass away as the state grows (e.g. Gaussian AR(1)).
   - Suggested rewording: "it fails for models whose transition law drifts with the state, such as a Gaussian AR(1); it is typically ensured by bounding the state (e.g. clamping wealth)".
2. **"The full Hopenhayn–Prescott theorem" overclaims.** This phrase appears in the module docstring and in the `Results` bullet. HP (1992, Thm 2) is stated on a compact box with least and greatest elements, assumes mixing only between the extreme points, and concludes weak convergence. What is proved here is the uniform-splitting (Bhattacharya–Lee) form: existence, uniqueness, and geometric upper-set convergence. That conclusion is stronger, since it implies uniform convergence of the slice CDFs and hence weak convergence on ℝ × Z for finite Z. But the hypothesis is stated differently, and the link is not formalized.
   - Suggest: "the uniform-splitting form of Hopenhayn–Prescott's theorem". The theorem docstring already says "(uniform-splitting form …)", so the module docstring should match it.
   - Suggest adding one sentence, as the ℝ file does: on `[a̲, ā] × Z`, which has least and greatest elements, HP's extreme-point mixing condition and uniform splitting are equivalent by monotonicity for a kernel on that set. This equivalence is not formalized.
3. **The equivalence remark in the ℝ file needs a qualifier.** It says that on `[a,b]`, mapped into itself, HP's condition is equivalent to uniform splitting. That holds only when the kernel lives on `[a,b]`, or is extended monotonically, e.g. by clamping. For `x < a` in ℝ, monotonicity bounds `κ(x)(Ici c)` from above, not from below. Suggest adding "for a kernel on [a, b] (or one that first clamps the state into [a, b])".
4. **Redundant hypotheses.** These are harmless and the statements stay true, but the docstrings imply the hypotheses are needed.
   - `hcauU` in `exists_limit_finite` follows from `hcau` by letting `x → +∞`: each `ρₙ(Iic x) → ρₙ(ℝ)` and the bound is uniform in `x`.
   - `huniv` in `abs_finite_upperSet_le` follows from `h` by letting `b → -∞`.
   - The fix is optional: either drop the hypotheses or note in the docstrings that they are redundant. They are already frozen, so leaving them is acceptable.
5. **Generality (optional).** `LinearOrder Z` is not needed for the slice decomposition. For finite `Z` and the discrete σ-algebra, `{z} = Ici z \ (Ici z \ {z})` with both sets upper, so a finite *partial* order would also work, e.g. multi-dimensional discrete shocks. The restriction comes only from `generateFrom_upperSets_prod`. A mention in Scope would be enough.

## Checked and found fine

- Componentwise `Prod` order. The definitions of `Iic c` and `Ici c` match the multidimensional splitting condition of Bhattacharya–Lee.
- `IsMonotoneKernel` (monotone over measurable upper sets) is standard first-order stochastic monotonicity.
- In `hopenhayn_prescott_prod`, uniqueness is quantified over all invariant probability measures. Convergence holds from every initial probability measure, on every measurable upper set, at rate `(1-δ)^⌊n/N⌋`.
- `δ ≤ 1` is implied and not assumed.
- `hN : 0 < N` is present, which avoids the `n / 0 = 0` junk value.
- No vacuity from an empty `Z`: the hypothesis `c : ℝ × Z` makes `Z` nonempty.
- The hypotheses are satisfiable, as `incomeWealth` shows (2-state income, `N = 1`, `δ = 1/4`).
- `.real` values are taken only of finite measures. The `MeasurableSet U` hypotheses are harmless, since every upper set of ℝ × finite `Z` is in fact measurable.
- `slice`, `sliceSet`, `real_eq_sum_slice` and `slice_bounds` are correct, including the factor 2 in `slice_bounds`.
- `exists_limit_finite` is correct, with the same rate in the conclusion.
- `abs_finite_upperSet_le` is correct and needs `hε` for `U = ∅`.
- In the example: `lowProb_mem`, `lowProb_anti`, the Markov property, monotonicity, splitting, and the rate `(3/4)^n` all check out. The docstrings are accurate.
- Attribution: the paper and theorem numbers cited are plausible (HP 1992 Thm 2; Bhattacharya–Lee 1988; SLP 12.4; Kamihigashi–Stachurski 2014). The ℝ file correctly credits the completeness/CDF-limit existence argument to Dubins–Freedman and Bhattacharya–Lee rather than to HP.
- `Frozen.lean`:
  - Each frozen statement matches its source verbatim, including the typeclass context. `slice_bounds` uses `[Finite Z]` and the section variables `[Fintype Z] [LinearOrder Z] [MeasurableSingletonClass Z]`.
  - The definition pins (`slice`, `sliceSet`, `lowProb`, `loNext`, `hiNext`, `incomeWealth`) match the source definitions.

## Round 2

**Verdict: PASS with should-fix**

The statements in `MonotoneExistenceProd.lean` are correct and non-vacuous. Round-1 items 1–4 have been addressed, mostly fully. What remains is minor docstring wording, and nothing must be fixed.

## Round-1 items

1. **"Splitting requires bounded transitions."** FIXED.
   - Prod Scope (lines 46–50) now says that uniform splitting rules out laws that drift without bound, such as a Gaussian AR(1). It calls clamping the typical case and gives `½δ₀ + ½N(x,1)` as a kernel that splits without a bounded range.
   - ℝ Scope (lines 52–55) and the `hopenhayn_prescott` docstring were reworded the same way. "Bounded range is necessary" no longer appears anywhere.
2. **"Full Hopenhayn–Prescott" overclaim.** MOSTLY FIXED.
   - The module header (lines 10–13) now says "uniform-splitting (Bhattacharya–Lee) form" and states that HP's own statement (compact box, extreme-point mixing, weak convergence) is not proved.
   - Scope (lines 52–53) says that weak convergence and the relation to the compact-box condition are not formalized.
   - Remnant: the Results bullet still reads "`hopenhayn_prescott_prod`: the full theorem on ℝ × Z" (line 23). The ℝ file has the same phrase at line 27. In context "full" now means existence + uniqueness + convergence, but "the main theorem" would remove the ambiguity. This is a should-fix, not a must-fix.
3. **Equivalence qualifier (ℝ file).** PARTIALLY FIXED.
   - It now reads "on a compact interval [a, b] that the kernel maps into itself, … equivalent to uniform splitting". That is still slightly loose. A kernel on ℝ that maps [a,b] into itself places no constraint on states x ∉ [a,b], so uniform splitting over all of ℝ does not follow.
   - The equivalence holds for the kernel restricted to [a,b], or for one that first clamps into [a,b], which is what round 1 suggested. See should-fix 2.
4. **Redundant `hcauU` / `huniv`.** FIXED by documentation. Both docstrings now say the hypothesis follows from the others and is kept for convenience. I re-derived both:
   - Let x → ∞ in `hcau`. Continuity from below gives ρ(Iic x) → ρ(univ).
   - Let b → −∞ in `h`. That gives μ(Ioi b) → μ(univ).
5. **Partial-order generality (optional).** NOT ADDRESSED. This is acceptable because round 1 marked it optional. Linearity of Z is used only through `generateFrom_upperSets_prod`.

## Re-derivations

- **Order.** The order on `ℝ × Z` is Mathlib's componentwise `Prod` order. So `Iic c = Iic c.1 ×ˢ Iic c.2` and `Ici c` is the analogous product. This is the Bhattacharya–Lee multidimensional splitting condition. Both sets are measurable because `Z` is finite with `MeasurableSingletonClass`, so its σ-algebra is discrete.
- **`slice_sets`.**
  - Take `(a,w)` in `Ici-preimage \ (Ioi-preimage ∪ Ioi x × {z})`. Then `w ≥ z` and not `w > z`, so `w = z`, and `a ≤ x`. Conversely, every `(a,z)` with `a ≤ x` lies in that set.
  - `snd⁻¹ Ioi z ∪ Ioi x × {z}` is upper: if `(a,z)` has `a > x` and `(b,w) ≥ (a,z)`, then either `w > z`, or `w = z` and `b > x`.
  - `slice_bounds` then follows: for nested upper sets `B ⊆ A`, `|Δ(A\B)| ≤ |ΔA| + |ΔB| ≤ 2D`. ✓
- **`exists_limit_finite`.**
  - The uniform Cauchy condition gives a uniform limit F. F is monotone, right-continuous (as a uniform limit of right-continuous functions), satisfies F(−∞) = 0 because limsup|F| ≤ r n for every n, and satisfies F(+∞) = M.
  - The Stieltjes measure of F is finite. Letting k → ∞ in the Cauchy bounds gives the same rate. Taking k = 0 gives r n ≥ 0. True. ✓
- **`abs_finite_upperSet_le`.** The upper sets of ℝ are ∅, ℝ, Ioi a and Ici a.
  - The case ∅ needs `hε`, which is present.
  - The case Ici a follows from Ici a = ⋂ Ioi (a − 1/n) and continuity from above. True with no measurability hypothesis, since every upper set of ℝ is measurable. ✓
- **`hopenhayn_prescott_prod`.**
  - Existence uses the slice construction. The existence step on its own only gives a rate with a factor of 2|Z|.
  - The stated rate (1−δ)^⌊n/N⌋ then comes from `monotone_contraction` applied with ν = π invariant, so the absence of a |Z| factor is correct.
  - Uniqueness is quantified over all invariant probability measures. Measurable upper sets form a π-system that generates the σ-algebra (`generateFrom_upperSets_prod`).
  - `hN` blocks the junk value `n/0 = 0`. `δ ≤ 1` follows from `hlow` and the Markov property. `c : ℝ × Z` forces Z to be nonempty. ✓
- **`incomeWealth`.**
  - P(z'=0 | z=0) = 3/4 and P(z'=1 | z=1) = 3/4, so "stays with probability 3/4" is correct.
  - Monotone coupling: put u ~ U[0,1] and move to lo if u < p(z), else to hi.
    - p is antitone.
    - lo and hi are monotone in x, because `clamp01` is.
    - lo(x) ≤ hi(x') whenever x ≤ x'.
    - So the kernel is stochastically increasing for the componentwise order. ✓
  - Splitting at c = (1/2, 0):
    - lo ∈ Iic c, because clamp/2 ≤ 1/2 and z = 0. Its probability is p(z) ≥ 1/4.
    - hi ∈ Ici c, because (clamp+1)/2 ≥ 1/2 and 1 ≥ 0. Its probability is 1 − p(z) ≥ 1/4.
  - With N = 1 the rate is (3/4)^n. ✓
- **ℝ example `binaryShock`.** The state moves as x' = x/2 + B/2 with B a fair coin, starting on [0,1]. Its invariant law is Uniform[0,1] (binary expansion). The iterates from a point mass are discrete, so total-variation convergence fails. The docstring is accurate.
- **Attribution.** All checked and fine:
  - HP 1992 Thm 2 is the mixing/uniqueness/convergence result.
  - HP's existence argument is order-theoretic.
  - SLP Thm 12.12 uses the Feller property.
  - The completeness argument is credited to Dubins–Freedman / Bhattacharya–Lee.

## Must-fix

None.

## Should-fix

1. **"the full theorem".** Change "the full theorem on `ℝ × Z`" (Prod line 23) and "the full theorem on `ℝ`" (ℝ line 27) to "the main theorem (uniform-splitting form)", to match the module header.
2. **Equivalence qualifier (ℝ Scope, lines 47–50).** Replace "on a compact interval [a, b] that the kernel maps into itself" with "for a kernel on [a, b] (or one that first clamps the state into [a, b])". As written, a kernel on ℝ that maps [a,b] into itself places no constraint on states outside [a,b], and uniform splitting needs every x ∈ ℝ.
3. **New: Prod Scope, lines 50–52.** The text reads: "Monotonicity of the kernel requires income to be stochastically increasing in today's income and next period's wealth to be increasing in today's state."
   - These are necessary conditions, but they are worded imprecisely.
     - Monotonicity forces the law of z' to be stochastically increasing in the whole state (a, z), not only in z, because `snd⁻¹ Ici w` is an upper set.
     - It also forces the law of a' to be stochastically increasing, not a deterministic function that is increasing.
   - These marginal conditions are not sufficient, because joint monotonicity is stronger.
   - Suggest: "Monotonicity implies, in particular, that the laws of next period's income and wealth are each stochastically increasing in today's state (a, z)."
4. **Minor (ℝ Results, line 29).** The text says "on every upper set", while the statement says "every measurable upper set". The two are equivalent on ℝ, so this is harmless. It could be aligned for consistency.

## Frozen-file match

I compared the eight frozen theorem statements with their source statements after normalising whitespace:
- `abs_finite_upperSet_le`
- `exists_limit_finite`
- `slice_bounds`
- `exists_invariant_prod`
- `hopenhayn_prescott_prod`
- `incomeWealth_monotone`
- `incomeWealth_split`
- `incomeWealth_stationary`

All eight are identical.
- The typeclass contexts match. The section `[MeasurableSpace Z]` is present, `slice_bounds` takes `[LinearOrder Z] [MeasurableSingletonClass Z] [Finite Z]`, and the variables `[Fintype Z] [LinearOrder Z] [MeasurableSingletonClass Z]` come next in the same order.
- `frozen_mexp_defs` pins `slice`, `sliceSet`, `lowProb`, `loNext`, `hiNext` and `incomeWealth`. Each pin is `rfl` against the source definitions, which match textually.
