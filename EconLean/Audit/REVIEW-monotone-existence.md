# Review: existence of the stationary distribution for monotone processes (Macro/DP/MonotoneExistence)

Disposition: two context-isolated adversarial rounds; no formal statement WRONG. Round 1 (FAIL on a docstring only): the exists_invariant_of_monotone_mixing docstring promised a convergence rate its statement does not give (trimmed; rate and uniqueness are hopenhayn_prescott); proof attributed to Dubins–Freedman and Bhattacharya–Lee instead of Hopenhayn–Prescott; Scope now explains the relation to HP's compact-box theorem, the bounded-range requirement of uniform splitting (fails for Gaussian AR(1)), and the uncovered product case (a, z); the binary-shock example's uniform invariant law is stated in prose (not formalized); stale cross-references in MonotoneConvergence and MonotoneMixing updated; pins for iterComp and IsMonotoneKernel added. Round 2 (pass, no must-fix): Kamihigashi–Stachurski attribution corrected (weaker conditions, no rate); compact-interval equivalence marked as not formalized with the invariance condition; weak convergence and the redundant δ ≤ 1 noted. Not done: hopenhayn_prescott_Icc corollary, the uniform-law identification, and dropping the redundant hypotheses hδ1/hε.

Reverifiers: #print axioms standard only (23 frozen; 2 rfl pins axiom-free); leanchecker exit 0; nanoda clean (38104 decls). Blueprint sec:monotone_existence builds, 0 undefined references, all 21 \lean names checked.

## Round 1
# Review: MonotoneExistence.lean (+ Frozen.lean)

Context-isolated adversarial review, statements only (no compile). Context read:
MonotoneConvergence.lean, MonotoneMixing.lean, iterComp-def.txt, Frozen.lean.

## Verdict

**FAIL (docstring-only must-fix; all formal statements are mathematically sound and
non-vacuous).** One docstring, and the module header, say more than the theorem
states. The fix is to change the text, or optionally to strengthen the
statement. After that the file is PASS with should-fix.

## Summary of the mathematics

- Splitting condition: `∀ x, δ ≤ (κ^N x)(Iic c)` and `∀ x, δ ≤ (κ^N x)(Ici c)`.
  Both inequalities are inclusive (`≤ c` with prob ≥ δ, `≥ c` with prob ≥ δ).
  This is the Bhattacharya–Lee splitting condition and the HP/SLP
  "monotone mixing" condition (SLP Assumption 12.1). Correct.
- `hopenhayn_prescott` gives existence, uniqueness among probability measures, and
  `sup_U |μκⁿ(U) − π(U)| ≤ (1−δ)^⌊n/N⌋` over measurable upper sets. On ℝ this is
  the Kolmogorov distance. It implies uniform CDF convergence and hence weak
  convergence, so the conclusion is **stronger** than HP/SLP's weak convergence.
- Hypotheses: `0 < N` and `0 < δ` are both needed (for N = 0, Lean's `n/0 = 0`
  makes the bound trivial). `δ ≤ 1` follows from `hlow`. The inequality direction
  is correct. Quantifiers are correct: `∃ π` comes first, uniqueness is `∀ π'`,
  and the rate holds `∀ μ n U`. The rate constant does not depend on μ, which is
  right because the contraction is uniform.
- Satisfiability: uniform splitting over **all of ℝ** is strong. It fails for
  every unbounded linear model, e.g. AR(1) `x' = ρx + ε` with Gaussian ε, because
  `κ^N(x, Iic c) → 0` as `x → ∞`. In practice it needs a transition whose range
  is uniformly bounded, such as a kernel on a compact interval extended to ℝ by
  clamping. That is exactly HP's setting (compact box). So the hypothesis is
  satisfiable by economically meaningful kernels (Aiyagari/Huggett wealth
  policies on `[0, ā]`), but the docstrings should say this.
- Example `binaryShock`: `x' = clamp01(x)/2 + ξ/2`, ξ ∈ {0,1} fair. The splitting
  at c = 1/2 with δ = 1/2 and N = 1 is correct: the low atom lies in [0, 1/2] and
  the high atom in [1/2, 1]. The example is **genuinely non-trivial**. Its
  invariant law is Uniform[0,1] (binary expansion). That law is non-atomic, the
  iterates from a point mass are finitely supported, and so TV convergence fails.
  The example therefore shows why the upper-set metric is needed. Rate `(1/2)^n`
  = `(1−δ)^(n/1)`. Correct.
- On the name "Hopenhayn–Prescott": HP (1992) Thm 2 works on a compact box in
  ℝⁿ with a monotone kernel and the mixing condition, and concludes unique
  invariant + weak convergence. As far as I recall, HP's original theorem does
  **not** assume Feller continuity; SLP Thm 12.12 does. On a compact interval
  [a,b], monotonicity turns HP's endpoint mixing condition into the uniform
  condition used here. So the theorem here is (i) restricted to dimension 1,
  (ii) under an equivalent-on-compacta uniform splitting hypothesis,
  (iii) with a stronger conclusion. It is most accurately the
  **Bhattacharya–Lee (1988) splitting theorem on ℝ**, which implies HP Thm 2 for
  a compact interval state space. The name is acceptable only with the
  "(on ℝ, uniform-splitting form)" qualifier that the docstring already has. The
  docstring should also add the sentence in should-fix 2.

## Per-statement table

| Name | Status | Note |
|---|---|---|
| `iterComp_add` | OK | Semigroup law for `iterComp`; correct by induction on n. |
| `iterComp_of_invariant` | OK | `Kernel.Invariant κ π` ⇒ fixed for all n. |
| `upperDist_iterComp_le₂` | OK | One-step splitting (N = 1) two-measure contraction. `hδ1` is redundant but harmless. |
| `monotone_contraction` | OK | Two-measure version. N = 0 or δ ≤ 0 gives a bound ≥ 1, so the statement is trivially true and not misleading. On a coarse preorder the content is weak (same caveat as `tendsto_of_monotone_mixing`). |
| `upperSet_Ioi_sInf_subset_subset_Ici` | OK | Correct: U ≠ univ ⇒ bounded below, so `sInf` is meaningful. |
| `abs_real_Ici_le` | OK | Limit `Ioi (a − 1/k) ↓ Ici a`; finite measures suffice. |
| `abs_real_upperSet_le` | OK | The bound holds over **all** upper sets (measurability is automatic on ℝ). `hε` is redundant (it follows from `h`) but harmless. |
| `real_Iic_eq` | OK | Complement identity. |
| `eq_of_real_Ioi` | OK | CDF determines a probability measure on ℝ. |
| `exists_invariant_of_monotone_mixing` | **ISSUE** | The statement gives existence only. The docstring also claims "from every μ, within (1−δ)^⌊n/N⌋ of π on every measurable upper set", and the module bullet claims "iterates converge to it". Neither is in this statement. |
| `hopenhayn_prescott` | OK (name caveat) | Existence + uniqueness + geometric Kolmogorov rate; hypotheses minimal and correctly signed. Docstring should state the relationship to HP (see should-fix 2). |
| `clamp01` (def) | OK | `max 0 (min 1 x)`; pinned by `rfl`. |
| `monotone_clamp01`, `measurable_clamp01`, `clamp01_mem` | OK | Elementary. |
| `binaryShock` (def) | OK | Pinned via `binaryShock_apply` (the whole `toFun`). |
| `binaryShock_apply` | OK | Unfolding lemma; serves as the definitional pin. |
| `binaryShock_real` | OK | Correct indicator form for measurable U. |
| `IsMarkovKernel binaryShock` (instance) | OK | Mass ½ + ½ = 1. Not pinned, which is acceptable (it is a Prop instance). |
| `binaryShock_monotone` | OK | Both atoms increase in x, so the probability of each upper set increases. |
| `binaryShock_split` | OK | Witnesses N = 1, c = ½, δ = ½. Shows hypotheses of the main theorem are jointly satisfiable. |
| `binaryShock_stationary` | OK | Correct instantiation (`(1−½)^(n/1) = (½)^n`). π is not identified (see should-fix 4). |
| Frozen.lean | OK | All 21 theorem statements match the library verbatim (mechanical whitespace-normalised diff plus visual check of `iterComp_add`). `clamp01` is pinned by `rfl`. Each pin is closed by the library term with explicit types, so a changed library statement breaks the build. |

## Must-fix

1. **`exists_invariant_of_monotone_mixing`: docstring overclaims.** Choose one:
   - (a) Trim the docstring to: "…has an invariant probability distribution `π`.
     Uniqueness and the geometric rate are in `hopenhayn_prescott`." Also change
     the module-header bullet "and the iterates from any initial distribution
     converge to it" to "(convergence and uniqueness: `hopenhayn_prescott`)".
     Update Frozen's pin comment (if any) accordingly.
   - (b) Strengthen the statement so it matches the docstring:
     ```lean
     ∃ π : Measure ℝ, IsProbabilityMeasure π ∧ Kernel.Invariant κ π ∧
       ∀ μ : Measure ℝ, IsProbabilityMeasure μ → ∀ n U, IsUpperSet U → MeasurableSet U →
         |(iterComp κ μ n).real U - π.real U| ≤ (1 - δ) ^ (n / N)
     ```
     and re-pin in Frozen.lean.
   (a) is simpler, since `hopenhayn_prescott` already carries (b).

## Should-fix

1. **Proof attribution.** The module docstring says the construction via
   completeness of the upper-set (Kolmogorov) distance is "as in
   Hopenhayn–Prescott's own proof". HP's existence argument (Thm 1) is
   order-theoretic: monotone iterates from the least/greatest element of the
   compact box. SLP 12.12 uses Feller continuity and weak compactness. The
   completeness/contraction route is Dubins–Freedman (1966) and
   Bhattacharya–Lee (1988); see also Bhattacharya–Majumdar's *Random Dynamical
   Systems* (2007), splitting theorem. Suggested text: "as in the splitting
   theorem of Dubins–Freedman (1966) and Bhattacharya–Lee (1988)".
2. **`hopenhayn_prescott` docstring: state the relation to HP explicitly.** Add:
   "HP (1992, Thm 2) work on a compact box in ℝⁿ, assume monotone mixing only
   between the extreme points, and conclude weak convergence. On a compact
   interval, monotonicity makes their condition equivalent to the uniform
   splitting condition here. This theorem is one-dimensional, and its conclusion
   (geometric convergence in Kolmogorov distance) is stronger. It is the
   Bhattacharya–Lee splitting theorem on ℝ." Also correct the claim that HP need
   Feller continuity, if that claim appears anywhere (SLP 12.12 needs it; HP's
   original does not, as far as I recall).
3. **Satisfiability caveat in docstrings.** Add to `exists_invariant…` and
   `hopenhayn_prescott`: "Splitting is required uniformly over all `x ∈ ℝ`.
   It fails for unbounded linear models such as Gaussian AR(1), and holds
   typically when transitions have uniformly bounded range, e.g. a kernel on a
   compact interval extended by clamping (cf. `binaryShock`)."
4. **Identify the example's stationary law** to strengthen non-vacuity and
   economic content:
   ```lean
   theorem binaryShock_invariant_uniform :
       Kernel.Invariant binaryShock (volume.restrict (Icc (0:ℝ) 1))
   ```
   Or add a docstring remark that π = Uniform[0,1], and that TV convergence fails
   from any point mass, which is why the upper-set metric is needed.
5. **HP-form corollary (compact interval, endpoint mixing).** A referee would
   expect the textbook hypothesis form:
   ```lean
   theorem hopenhayn_prescott_Icc (hmono : IsMonotoneKernel κ) {a b c : ℝ} {N : ℕ} {δ : ℝ}
       (hN : 0 < N) (hδ : 0 < δ) (hsupp : ∀ x, κ x (Icc a b)ᶜ = 0)
       (hlow : δ ≤ ((κ ^ N) b).real (Iic c)) (hup : δ ≤ ((κ ^ N) a).real (Ici c)) :
       ∃ π, (IsProbabilityMeasure π ∧ Kernel.Invariant κ π) ∧ (uniqueness) ∧
         ∀ μ, IsProbabilityMeasure μ → ∀ n U, IsUpperSet U → MeasurableSet U →
           |(iterComp κ μ n).real U - π.real U| ≤ (1 - δ) ^ (n / (N + 1))
   ```
   Use N + 1 steps: the first step lands in [a,b], and then monotonicity
   propagates the endpoint bounds. This turns the "HP theorem" name into a
   literal statement of HP's hypotheses in dimension 1.
6. **Stale cross-file docs.** MonotoneConvergence.lean, Scope paragraph, says
   existence "via completeness of the upper-set metric, which is not
   formalized". MonotoneMixing.lean says "existence comes from compactness
   elsewhere". Both should now point to `MonotoneExistence` (on ℝ).
7. **Weak-convergence corollary (optional).** HP's conclusion is weak
   convergence. A one-line corollary would make the comparison explicit:
   `Tendsto (fun n => ∫ f ∂(iterComp κ μ n)) atTop (𝓝 (∫ f ∂π))` for bounded
   continuous f, or `Tendsto … (𝓝 π)` in `ProbabilityMeasure ℝ`. Kolmogorov
   convergence on ℝ implies it. At minimum, cite
   `tendsto_of_monotone_mixing` for bounded increasing f.
8. **Redundant hypotheses (cosmetic).** `hδ1` in `upperDist_iterComp_le₂` and
   `monotone_contraction`, and `hε` in `abs_real_upperSet_le`, are implied by the
   other hypotheses. Keep them if dropping them is inconvenient, but a comment
   would help.
9. **Coverage gap to state in Scope.** The economically central case, the state
   `(a, z)` in a product order for Aiyagari/Huggett, is not covered by the
   existence result. Only uniqueness and convergence (given existence) hold
   there, via `MonotoneMixing`/`MonotoneConvergence` with
   `generateFrom_upperSets_prod`. Say so explicitly in the Scope paragraph.
10. **Frozen coverage.** Frozen pins `clamp01` by `rfl`, but not the definitions
    `iterComp` and `IsMonotoneKernel`, which carry the meaning of every
    statement. If those are not already pinned by the frozen files of
    MonotoneConvergence/MonotoneMixing, add `rfl` pins:
    `iterComp κ μ (n+1) = κ ∘ₘ iterComp κ μ n`, and
    `IsMonotoneKernel κ ↔ ∀ U, IsUpperSet U → MeasurableSet U → Monotone fun x => (κ x).real U`.

## Round 2
# Review (round 2): MonotoneExistence.lean (+ Frozen.lean)

This is a context-isolated adversarial review of the statements only. Nothing was compiled.

Files read:
- `out/MonotoneExistence.lean` (proofs stripped)
- `out/Frozen.lean`
- `out/MonotoneConvergence.lean` and `out/MonotoneMixing.lean` (context)
- `out/iterComp-def.txt`
- `REVIEW-round1.md`

## Verdict

**PASS with should-fix.**

- The round-1 must-fix is resolved.
- Every formal statement is mathematically correct, has correctly signed hypotheses, and uses the right quantifiers.
- The hypotheses are jointly satisfiable, as `binaryShock_split` shows.
- Frozen.lean matches the library statement for statement. Its new definition pins are faithful.
- What remains is wording: attribution, and saying plainly what is prose rather than Lean.

## Round-1 items

| # | Round-1 item | Status | Note |
|---|---|---|---|
| MF1 | `exists_invariant_of_monotone_mixing` docstring overclaims | **Resolved** (option a) | The docstring now claims existence only and points to `hopenhayn_prescott` for uniqueness and the rate. The module bullet (l. 24–26) was changed the same way. |
| SF1 | Proof attribution ("as in HP's own proof") | **Fixed** | l. 12–15 now say: Dubins–Freedman (1966) and Bhattacharya–Lee (1988); HP's own proof is order-theoretic; SLP 12.12 uses Feller continuity. All three are correct. |
| SF2 | Relation to HP stated explicitly | **Fixed** (in module Scope) | l. 46–51 cover: compact box in ℝⁿ, endpoint mixing, weak convergence, equivalence in 1-D, and a stronger conclusion. The `hopenhayn_prescott` docstring points to this. HP is no longer said to need Feller continuity. |
| SF3 | Satisfiability caveat (uniform over all of ℝ, fails for Gaussian AR(1)) | **Fixed** (in module Scope, l. 51–53) | The caveat is not repeated in the theorem docstrings. That is acceptable because the docstring points to the module text. |
| SF4 | Identify the example's invariant law | **Acknowledged** | l. 32–35 say the invariant law is Uniform[0,1], that this is "not formalized here", and that TV convergence fails from a point mass. All three statements are true: if x ~ U[0,1], then x/2 + ξ/2 ~ U[0,1]. |
| SF5 | HP-form corollary (compact interval, endpoint mixing) | **Prose only, not marked as unformalized** | l. 48–49 say that "on a compact interval monotonicity makes their condition equivalent to uniform splitting". This is true when the kernel keeps [a,b] invariant. But no Lean statement backs it, and unlike SF4 the text does not say so. See should-fix 1. |
| SF6 | Stale cross-file docs | **Fixed** | MonotoneConvergence (Scope, l. 42–44) and MonotoneMixing (l. 40–42) now point to `MonotoneExistence` for existence on ℝ. |
| SF7 | Weak-convergence corollary | **Not added; partly acknowledged** | `hopenhayn_prescott` says "in particular its CDF converges uniformly", and Scope says the conclusion is "stronger (uniform CDF, geometric)". Weak convergence is never named as an unformalized consequence. Cosmetic; see should-fix 4. |
| SF8 | Redundant hypotheses `hδ1`, `hε` | **Kept, no comment** | They are harmless. `hδ1` follows from `hlow` together with the existence of a probability measure μ. `hε` follows from `h`. See should-fix 3. |
| SF9 | Product-space coverage gap | **Fixed** | l. 53–56 say the `(a, z)` Aiyagari–Huggett case is not covered, and that existence there comes from `StationaryDist`. This matches the MonotoneConvergence text. |
| SF10 | Pin `iterComp` and `IsMonotoneKernel` | **Fixed** | `frozen_mex_iterComp_def` pins both equations by `rfl` (`0 ↦ μ`, `n+1 ↦ K ∘ₘ iterComp K μ n`), matching `iterComp-def.txt`. `frozen_mex_isMonotoneKernel_def` (`Iff.rfl`) matches `MonotoneMixing` l. 115–116 exactly. |

## Round-2 checks

- **Frozen ↔ library.** I parsed both files mechanically and compared each statement after normalising whitespace. All 19 library theorems match their `frozen_mex_*` pins exactly. There are three definition pins in addition: `clamp01` (`rfl`), `iterComp` (`rfl`) and `IsMonotoneKernel` (`Iff.rfl`). The `binaryShock` definition is pinned extensionally through `binaryShock_apply`, which fixes every value `binaryShock x`. That is enough.
- **`hopenhayn_prescott`.**
  - Hypotheses: `0 < N`, `0 < δ`, and the two inclusive splitting inequalities for all x. All are needed and correctly signed. `hIic` is dropped correctly, since Iic is measurable on ℝ.
  - Conclusion: ∃π that is a probability measure and invariant; uniqueness ∀π′ among probability measures; the rate ∀μ n U. The quantifier order is right, and the rate does not depend on μ.
  - Docstring clause "in particular its CDF converges uniformly": correct, because Iic x is the complement of the upper set Ioi x.
- **`exists_invariant_of_monotone_mixing`.** The docstring now matches the statement. The informal splitting description ("≤ c w.p. ≥ δ and ≥ c w.p. ≥ δ, after N ≥ 1 steps") matches `hlow`/`hup`.
- **`monotone_contraction` / `upperDist_iterComp_le₂`.** The docstrings are accurate.
  - With N = 0 or δ ≤ 0 the bound is at least 1, so the statement is trivially true and not misleading.
  - Bullet l. 18 says "any preordered space"; the statement also needs `MeasurableSet (Iic c)`. Negligible.
- **Real-line lemmas.** The upper sets of ℝ are exactly ∅, ℝ, Ioi a and Ici a (l. 22–23), because ℝ is conditionally complete. The `sInf` lemma, `abs_real_Ici_le` (finite measures suffice), `real_Iic_eq` and `eq_of_real_Ioi` are all correct.
- **Proof sketch (l. 37–44).**
  - A uniform limit of right-continuous CDFs, each with limits 0 and 1, is again such a CDF.
  - A monotone kernel does not expand the upper-set distance, so κπ = π follows.
  - Correct.
- **Example.**
  - The kernel is x′ = clamp01(x)/2 + ξ/2 with ξ ∈ {0, 1}, each with probability ½. This matches the prose "half of today's state plus ½ w.p. ½".
  - Splitting holds at c = ½ with δ = ½ and N = 1.
  - `binaryShock ^ 1` is κ.
  - The rate (1 − ½)^(n/1) = (½)^n is tight. From δ₀ the n-step law is uniform on a dyadic grid, and its Kolmogorov distance to U[0,1] is 2⁻ⁿ.
  - The "wealth depreciates by half plus income 0 or ½" reading is fine.
- **Citations.**
  - HP (1992) Theorem 2 and SLP §12.4 / Thm 12.12 (Feller) are correct.
  - Dubins–Freedman (1966) is the right source for completeness in the Kolmogorov metric.
  - Bhattacharya–Lee (1988) is stated for i.i.d. random monotone maps rather than kernels. On ℝ a monotone kernel has a monotone quantile representation, and pathwise splitting is equivalent to the per-x kernel condition: the events {γ(x) ≤ c} decrease in x, so continuity from above applies. The identification is therefore fair.
  - Kamihigashi–Stachurski (2014) is the weak point; see should-fix 2.
- **Vacuity.** No hypothesis set is unsatisfiable. The example witnesses all hypotheses of the main theorem at once. No hypothesis makes a conclusion trivially true, apart from the documented N = 0 or δ ≤ 0 cases of `monotone_contraction`.

## Must-fix

None.

## Should-fix

1. **Mark the compact-interval HP equivalence as prose only (or formalize it).**
   - Scope l. 48–49 claims that on a compact interval, under monotonicity, HP's endpoint condition is equivalent to uniform splitting. This is true when `κ x` is supported in [a,b] for x ∈ [a,b]. Monotonicity then gives P^N(x, Ici c) ≥ P^N(a, Ici c) and P^N(x, Iic c) ≥ P^N(b, Iic c).
   - No Lean statement backs the claim.
   - Fix: add "(not formalized here)", as l. 33 does for the Uniform law. Alternatively, add `hopenhayn_prescott_Icc` (round-1 SF5) with N + 1 steps for a kernel clamped to [a,b].
   - Also say explicitly that the equivalence needs [a,b] to be invariant under the kernel, or the kernel to be extended to ℝ by clamping the input.
2. **Kamihigashi–Stachurski attribution.**
   - The `hopenhayn_prescott` docstring (l. 156–158) calls this "the uniform-splitting form of Bhattacharya–Lee (1988) and Kamihigashi–Stachurski (2014)". The MonotoneConvergence header (l. 5–7) says the same.
   - KS (2014, *TE*) assume *order mixing* plus boundedness in probability. That condition is strictly weaker than uniform splitting: splitting implies order mixing, but it covers unbounded models. Their conclusion is convergence, not a geometric Kolmogorov rate.
   - Suggested text: "in the uniform-splitting form of Bhattacharya–Lee (1988); Kamihigashi–Stachurski (2014) weaken splitting to order mixing".
3. **Redundant hypotheses are uncommented.**
   - `hδ1` in `upperDist_iterComp_le₂` and `monotone_contraction` follows from `hlow`, since there is a probability measure μ on X.
   - `hε` in `abs_real_upperSet_le` follows from `h`.
   - Both were kept, which is fine, but add a one-line note, e.g. "(`hδ1` is implied by `hlow`; kept for the proof)". Cosmetic.
4. **Name weak convergence as an unformalized corollary.**
   - Scope says the conclusion is "stronger" than HP's weak convergence but never says that weak convergence itself is not stated in Lean.
   - Fix: add "(this implies weak convergence; that corollary is not formalized; for bounded increasing `f` see `tendsto_of_monotone_mixing`)". Cosmetic.
5. **Audit record path.** The Frozen.lean header cites `Audit/REVIEW-monotone-existence.md`. Make sure this round-2 review (or round 1 + round 2) is committed at that path, so the reference does not dangle.
6. **(Optional) Restate the bounded-range caveat in theorem docstrings.**
   - The Gaussian-AR(1) or bounded-range caveat appears only in the module Scope.
   - `exists_invariant_of_monotone_mixing` and `hopenhayn_prescott` are the two statements a reader is most likely to look up directly. A half-sentence in each ("splitting is uniform over all x ∈ ℝ, so transitions must have bounded range") would make each docstring self-contained.
