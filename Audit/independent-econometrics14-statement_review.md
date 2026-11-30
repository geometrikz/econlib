# Independent statement review: `Econometrics/NormalLinear.lean` (econometrics batch 14)

Reviewer: context-isolated adversarial statement check (proofs not evaluated; they are machine-checked).
File: `EconLean/Econometrics/NormalLinear.lean` (421 lines). Dependencies checked: `chiSq`, `map_quadForm_idempotent` in `Econometrics/Asymptotics/ChiSquared.lean`.
References: Hayashi (2000) §1.4; Greene ch. 5; Davidson–MacKinnon (2004) §4.4; standard constructive definitions of Student t and Snedecor F.

## Setup check

- Sample space: `EuclideanSpace ℝ (Fin n)` with `stdGaussian`, `ε(ω) = ω`. `map_ofLp_stdG` confirms that the coordinate law is `Measure.pi (gaussianReal 0 1)`, which is N(0, Iₙ). OK.
- Model: `y = Xβ + σε`, fixed design. This is Hayashi's model conditional on X (Assumptions 1.1–1.5 given X); stating it with X fixed is the standard equivalent.
- Full column rank is encoded as `IsUnit (Xᵀ * X).det`. Over ℝ this is equivalent to rank X = k, and the file proves that it forces `k ≤ n` (`le_of_isUnit_gram`). So every `n - k` (ℕ subtraction) used under `hX` does **not** truncate.
- `chiSq r` = law of `∑_{i<r} Zᵢ²` with Zᵢ iid N(0,1). This is the standard constructive definition. `chiSq 0 = dirac 0`, consistent with SSR ≡ 0 when n = k.

## Per-declaration verdicts

| Declaration | Verdict | Reasoning |
|---|---|---|
| `stdG` | OK | Standard Gaussian on ℝⁿ. |
| `dot_ofLp_eq_inner` | OK | Bookkeeping identity. |
| `cov_dot_stdGaussian` | OK | Cov(aᵀε, bᵀε) = aᵀb for ε ∼ N(0, I). Correct. |
| `map_dot_stdGaussian` | OK | aᵀε ∼ N(0, aᵀa). `toNNReal` is harmless because aᵀa ≥ 0 always. Covers a = 0 (dirac 0) correctly. |
| `indepFun_mulVec_stdGaussian` | OK | ABᵀ = 0 ⇒ Aε ⫫ Bε. This is the correct sufficient condition, because Cov(Aε, Bε) = ABᵀ and the two are jointly Gaussian. No superfluous hypotheses. |
| `map_ofLp_stdG` | OK | Identifies the coordinate law as an iid N(0,1) product. |
| `yObs` | OK | `Xβ + σε`. |
| `olsCoef` | OK | `(XᵀX)⁻¹Xᵀy`. Junk (0) if XᵀX is singular, but every theorem assumes `hX`. |
| `resid`, `ssr` | OK | `e = y − Xβ̂`, `SSR = eᵀe`. |
| `olsMat`, `residMaker` | OK | A = (XᵀX)⁻¹Xᵀ, M = I − X(XᵀX)⁻¹Xᵀ. |
| `gram_transpose`, `gramInv_transpose` | OK | Symmetry. The second needs no `hX` because Mathlib's `nonsing_inv` commutes with transpose unconditionally. |
| `olsMat_mul_self`, `olsMat_mul_transpose`, `olsMat_mul_residMaker`, `residMaker_idem`, `residMaker_transpose` | OK | AX = I, AAᵀ = (XᵀX)⁻¹, AM = 0, M² = M, Mᵀ = M. Each is guarded by `hX` where it is needed. |
| `le_of_isUnit_gram` | OK | k ≤ n. This is what makes `n - k` safe. |
| `trace_residMaker` | OK | tr M = n − k with a real-valued cast of the ℕ difference. Correct given k ≤ n. |
| `olsCoef_yObs` | OK | β̂ = β + σAε (the module doc calls this `ols_sub_eq`; see defect D1). |
| `resid_yObs` | OK | e = σMε (the module doc calls this `resid_eq`; see D1). |
| `ssr_yObs` | OK | SSR = σ² εᵀMε. |
| `map_ssr_div` | OK | SSR/σ² ∼ χ²(n − k) under full rank and σ ≠ 0. Hayashi Prop 1.3 / Greene. Degrees of freedom are correct. σ ≠ 0 is necessary (σ = 0 gives 0/0 = 0). The case n = k gives χ²(0) = δ₀, which is true. |
| `indepFun_ols_ssr` | OK | β̂ ⫫ SSR. No σ hypothesis is needed (with σ = 0 SSR is constant, so the claim holds trivially). Correct. |
| `measurable_olsCoef_yObs`, `measurable_ssr_yObs` | OK | Auxiliary. |
| `map_ols_dot` | OK | rᵀ(β̂ − β)/(σ√(rᵀ(XᵀX)⁻¹r)) ∼ N(0,1). The hypothesis `hv : 0 < rᵀ(XᵀX)⁻¹r` is equivalent to r ≠ 0 under `hX` (positive-definite inverse). It is satisfiable and rules out the `sqrt 0`/`x/0` junk. Allowing σ < 0 is fine, because N(0,1) is symmetric. |
| `studentT` | OK (caveat) | The law of Z/√(C/m) for independent Z ∼ N(0,1), C ∼ χ²(m), built with the product measure. This is the textbook constructive definition, and the division by `m : ℕ` is cast to ℝ. For m = 0 it is the junk value δ₀ (Z/√(0/0) = Z/0 = 0). No density or CDF characterization is given (see caveats). |
| `tStatNL` | OK | (rᵀβ̂ − c)/√(s²·rᵀ(XᵀX)⁻¹r), s² = SSR/(n − k). This matches Hayashi (1.4.5)/(1.4.6) and Greene's t-ratio for a linear combination. ℕ subtraction is safe under `hX`. |
| `map_tStatNL` | OK (minor concern) | Under H₀ : rᵀβ = c with full rank, σ > 0 and hv, t ∼ t(n − k). The degrees of freedom are correct and the hypotheses are consistent and non-vacuous. Two minor points: (i) it needs `0 < σ`, while the sibling theorems need only `σ ≠ 0`. This is harmless (the model takes σ > 0, and t is symmetric anyway). (ii) When n = k the theorem says the statistic (which is 0) has law `studentT 0` = δ₀. That is true but meaningless, and the docstring does not mention that n > k is needed for a real t distribution. |
| `fisherF` | OK (caveat) | The law of (C₁/q)/(C₂/m) for independent χ²'s. This is the standard constructive definition. q = 0 or m = 0 gives junk δ₀. |
| `fStatNL` | OK | [(Rβ̂ − c)ᵀ(R(XᵀX)⁻¹Rᵀ)⁻¹(Rβ̂ − c)/q]/s². This is the Wald form in Hayashi (1.4.9) / Greene (5-16). |
| `map_fStatNL` | OK | F ∼ F(q, n − k) under H₀ : Rβ = c, with full rank, σ ≠ 0, and R(XᵀX)⁻¹Rᵀ invertible. `hR` forces q ≤ k and rank R = q, so it is the standard full-row-rank assumption, not an extra one. σ ≠ 0 is necessary. q = 0 gives (0/0 = 0) ∼ δ₀, which is consistent junk. The degrees of freedom are correct. |
| `one_sample_witness` | OK | n = 3, X = 1₃, β = 0, σ = 1, r = 1, R = 1, c = 0. It proves the hypotheses (`hX`, `hv`, the nulls, `hR`) are jointly satisfiable, and its conclusions are the actual instantiated main results: SSR ∼ χ²(2), β̂ ⫫ SSR, t ∼ `studentT 2`, F ∼ `fisherF 1 2`. Since m = 2 > 0 and q = 1 > 0, the witness lands in the **non-degenerate** regime, not the δ₀ junk case. It is a genuine non-vacuity witness. Its scope is limited: k = 1, β = 0, σ = 1, c = 0 only, so it does not exercise σ ≠ 1, β ≠ 0 or k ≥ 2. That is acceptable because the main theorems are universally quantified. |

## Defects

- **D1 (documentation, minor): the module docstring names lemmas that do not exist.** Lines 11 and 16 cite `ols_sub_eq`, `resid_eq` and `map_tStat_eq_studentT`. The declarations are actually `olsCoef_yObs`, `resid_yObs` and `map_tStatNL`. (`resid_eq` exists only in an unrelated file, `Asymptotics/JTest.lean`, with a different meaning.) This misleads readers and search, but it does not affect any formal statement. Fix: rename the references in the header.

No statement-level (mathematical) defects were found. The definitions of the t and F statistics, their distributions, and all degrees of freedom match the canonical results. No hypothesis is vacuous or contradictory. The Lean junk conventions (ℕ subtraction, `x/0`, `Real.sqrt` of negatives, the singular-matrix inverse) are each either ruled out by the hypotheses or occur only in degenerate edge cases where the stated equality is still true.

## Caveats

1. **n = k and q = 0 edge cases.** `studentT 0`, `fisherF q 0` and `fisherF 0 m` are δ₀ junk measures. The main theorems hold there for junk reasons. Adding `k < n` (and `0 < q`) to the docstrings, or as hypotheses, would make the intended content explicit. Not a defect, because the witness shows the non-degenerate case is covered.
2. **`studentT`/`fisherF` are defined constructively, as laws of ratios.** This is a legitimate textbook definition (e.g. Hayashi p. 36, Greene App. B). However, nothing in the file connects them to the standard densities or CDFs, so they cannot yet be checked against critical values or p-values.
3. **σ hypotheses are inconsistent:** `0 < σ` in `map_tStatNL` but `σ ≠ 0` elsewhere. This is harmless.
4. The design is fixed. Hayashi's version conditions on a random X. The two are equivalent under strict exogeneity plus conditional normality, but the unconditional (marginal-over-X) statement is not formalized.

## Missing results (relative to Hayashi §1.4 / Greene ch. 5)

- The full vector law β̂ ∼ N(β, σ²(XᵀX)⁻¹). Only scalar projections (`map_ols_dot`) are given.
- E[s²] = σ² (unbiasedness of s²), although `integral_chiSq` would give it in one line.
- F = t² when q = 1 (the link between `fisherF 1 m` and `studentT m`).
- The F statistic in the restricted-versus-unrestricted SSR form, `((SSR_R − SSR_U)/q)/(SSR_U/(n−k))`, and its equality with the Wald form.
- Distributions under alternatives (noncentral t/F), confidence intervals and coverage, and the densities or symmetry of `studentT`.
