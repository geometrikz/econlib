# Independent statement review: `EconLean/Econometrics/CramerRaoVariance.lean`

Reviewer scope: theorem STATEMENTS only (proofs are machine-checked). The review compares them with Casella–Berger Thm 7.3.9 / Cor 7.3.10 and Lehmann–Casella §2.5 (the information inequality), in the setting of i.i.d. N(μ, v) data with known μ, I_n(v) = n/(2v²) and bound 2v²/n. The file reuses `hcr_of_change_of_measure` from `CramerRaoSample.lean` (lines 135–139).

## Verdict

**No defects found.** The statements are correct and non-trivial, and they mean what the docstrings say. There are three NITs (findings 9, 11 and 12). Findings 9 and 12 are about the witness and the docstrings and do not affect correctness. Finding 11 says the unbiasedness hypothesis is stronger than the proof needs.

## Findings

1. **OK — `varLR` formula (l. 93–94).**
   The definition is `√(v/w) · exp(−(x−μ)²/2 · (1/w − 1/v))`. By hand:
   - f_w/f_v = (2πw)^{-1/2} e^{−(x−μ)²/(2w)} / ((2πv)^{-1/2} e^{−(x−μ)²/(2v)}).
   - This equals √(v/w) · exp(−(x−μ)²/2 · (1/w − 1/v)), which matches the definition.

   Edge case: when w = 0, Lean gives v/0 = 0, so `varLR` is identically 0, which is not a likelihood ratio. Every lemma that treats `varLR` as an LR assumes `w ≠ 0`, so this junk value is never used.

2. **OK — `gaussianReal_var_eq_withDensity` (l. 119–120).**
   The statement N(μ,w) = N(μ,v).withDensity(ofReal ∘ varLR) under v, w ≠ 0 is correct. Both hypotheses are needed, because `gaussianReal μ 0` is a Dirac measure.

3. **OK — `integral_varLR_sq`: E_v[L²] = v/√(w(2v−w)) for 0 < w < 2v (l. 169–170). Checked by hand.**
   - f_v · L² = (2πv)^{-1/2} (v/w) exp(−(x−μ)² a), where a = 1/w − 1/(2v) = (2v−w)/(2vw). This matches the helper lemma at l. 129–132.
   - The integral of exp(−a y²) is √(π/a) = √(2πvw/(2v−w)).
   - The product is (v/w) · √(w/(2v−w)) = v/√(w(2v−w)). Correct.

   The condition w < 2v is exactly the integrability condition (a > 0). It is needed for a meaningful statement: when w ≥ 2v, the Bochner integral is a junk 0, and the right-hand side is also 0 because √(nonpositive) = 0 and v/0 = 0. The hypothesis rules this coincidence out, so the lemma does not hold vacuously.

   Plugging in w = v + h gives w(2v−w) = v² − h², so K = (v/√(v²−h²))ⁿ. Then K − 1 ~ n h²/(2v²), and h²/(K−1) → 2v²/n, the correct bound.

4. **OK — `pi_withDensity_of_eq_withDensity` (l. 38–42).**
   The hypotheses are enough for the claim (νⁿ = μⁿ.withDensity ∏ ofReal(ℓ(xᵢ))), and the claim is a genuine product-of-densities statement.
   - Assuming probability measures is stronger than needed (σ-finite would do), which only narrows the lemma. It is not a defect.
   - ℓ may take negative values, but `ofReal` is applied on both sides consistently, so the statement stays true.

5. **OK — `integral_pi_of_eq_withDensity` (l. 72–76).**
   The lemma holds for every F, with no integrability hypothesis. It remains true for non-integrable F: ν-integrability of F is equivalent to μ-integrability of (∏ℓ)·F, so both sides are 0 together.
   - The hypothesis `hℓ0 : 0 ≤ ℓ` is needed to replace `toReal ∘ ofReal` with ℓ, and it is present.
   - The lemma is meaningful.

6. **OK — `hcr_of_change_of_measure` (reused lemma).**
   The hypotheses are T, L ∈ L²(N), E L = 1, E L² = K > 1, E T = θ and E[L·T] = θ + h. The conclusion is h² ≤ Var(T)(K − 1). This is the standard Hammersley–Chapman–Robbins / Cauchy–Schwarz inequality, and its hypotheses are genuine, non-junk conditions.

7. **OK — main theorem `cramerRao_gaussian_variance` (l. 191–194). Quantifiers and the unbiasedness hypothesis.**
   - The binders are `{n} (hn : 0 < n) (hv : v ≠ 0) {T}`. T is a function of the sample only. It may depend on the known μ, which is correct for the known-mean model.
   - `hT : MemLp T 2 (N_v^n)` makes `Var[T; ·]` the genuine variance, not the junk `evariance.toReal`.
   - The canonical theorem is trivial when Var = ∞, so assuming L² loses nothing.
   - `hunb : ∀ w : ℝ≥0, w ≠ 0 → ∫ T d(N_w^n) = w`.
     - It quantifies over every positive parameter, which matches "T is unbiased for v" (Θ = (0, ∞)).
     - `w = 0`, the degenerate Dirac law, is correctly excluded.
     - **Junk-integral check:** if T were not integrable under some N_w^n, the Bochner integral would be 0 ≠ w. So `hunb` forces real integrability, and junk values cannot satisfy it.
   - **Conclusion:** `2 * (v:ℝ)^2 / n ≤ Var[T; N_v^n]`. The cast to ℝ is correct and n > 0, so there is no division by zero. This is exactly the CRLB 1/I_n(v) = 2v²/n.
   - **No regularity of T:** this is accurate. The bound is obtained as a limit of HCR bounds, so no differentiation under the integral sign is needed. The result is stronger than C–B 7.3.9 under that theorem's hypotheses.

8. **OK — Lean edge cases in the main theorem.**
   - **n = 0** is excluded by `hn`. In any case, a constant T on the singleton `Fin 0 → ℝ` could not be unbiased for every w.
   - **v = 0** is excluded.
   - **ℝ≥0 parameters:** these give positivity directly, with no hidden subtraction or truncation.
   - **Measurability of T:** this is only a.e. with respect to N_v^n, inside `MemLp`. That is enough because all the N_w^n are mutually absolutely continuous.
   - I found no case where the statement holds trivially.

9. **NIT — the non-vacuity witness `variance_witness_crlb` uses only μ = 0, v = 1.**
   For non-vacuity this is enough. It shows that, for every n ≥ 1, the full hypothesis set (L² at the true v and unbiasedness for every w > 0) can be satisfied, and that the bound is attained there.
   - Its unbiasedness conjunct is proved for every w, not just at v = 1, so the hypothesis `hunb` is shown to be satisfiable as written.
   - Location-scale invariance turns this into the general (μ, v) case, but the file does not state it. Attainment of 2v²/n by n⁻¹Σ(xᵢ−μ)² for general μ and v is not formalized.
   - The task brief and the efficiency statement in C–B/L–C both describe the general estimator n⁻¹Σ(xᵢ−μ)². The witness establishes efficiency only at one parameter point.
   - The third conjunct (`2·1²/n ≤ Var`) is redundant: it is implied by the fourth (`Var = 2/n`) and is only the main theorem applied. It is harmless.

10. **OK — "unbiased for every v > 0" in the docstring versus a local neighbourhood.**
    See finding 11.

11. **NIT — the proof needs less than the stated unbiasedness hypothesis.**
    The proof uses unbiasedness only at w ∈ (0, 2v); in fact only at w near v plus v itself. The stated hypothesis (all w > 0) is the textbook one, so this is not a misstatement. A local version would be a strictly stronger theorem. This is a note, not a defect.

12. **NIT — the docstrings mention Fisher information, but Lean does not define it.**
    The module header and the main docstring say "the inverse Fisher information" and "I = n/(2v²)". No Fisher information is defined or computed in Lean: 2v²/n is written literally.
    - This is accurate commentary, but a reader should not take the file as formalizing I(v).
    - The citations are appropriate: L–C 2nd ed. §2.5 is "The information inequality", and C–B Thm 7.3.9 / Cor 7.3.10 cover the i.i.d. CRLB.
    - `varLR`'s docstring does not mention that the definition is junk at w = 0 (see finding 1).

13. **OK — other docstrings.**
    - The module header bullets (l. 10–18) match the formal statements: the LR formula, E[L²] with its 0 < w < 2v condition, and "unbiased for every v > 0 and in L² at the true v".
    - The witness description matches: "unbiased for every w, square-integrable, variance exactly 2/n".
    - Nothing is overstated.
