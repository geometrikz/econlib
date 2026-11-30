# Statement review: `EconLean/Econometrics/CramerRaoSample.lean`

Independent adversarial review of the theorem statements only. Proofs are machine-checked and were not reviewed. Dependencies checked: `gaussLR` and `tendsto_hcr_bound` in `EconLean/Econometrics/CramerRaoGaussian.lean`.

## Verdict

**No defects found.** Every statement is mathematically correct and non-vacuous, and it says what the canonical results say. There are four NITs: one hypothesis is stronger than it needs to be, one hypothesis set is more restrictive than necessary, one witness statement leaves its non-vacuity claim to the proof, and one textbook citation is probably wrong.

## Findings

1. **OK: `gaussLR` formula.** `gaussLR θ h v x = exp((h(x−θ) − h²/2)/v)`. The ratio of the N(θ+h, v) density to the N(θ, v) density is exp([(x−θ)² − (x−θ−h)²]/(2v)) = exp((2h(x−θ) − h²)/(2v)), which is the same expression. `v` is the variance, matching Mathlib's `gaussianReal μ v`. `integral_gaussLR_sq` gives E[L²] = exp(h²/v), the correct χ²+1 for a Gaussian shift.

2. **OK: `gaussianReal_shift_eq_withDensity`.** This states N(θ+h, v) = N(θ, v).withDensity(ofReal ∘ L_h), which is correct. The hypothesis `v ≠ 0` is necessary, because with v = 0 the measures are Dirac masses and are mutually singular.

3. **OK: `sampleLR`, `pi_gaussianReal_shift`, `integral_pi_gaussianReal_shift`.**
   - The product likelihood ratio is ∏ᵢ L_h(xᵢ), which is correct for i.i.d. draws.
   - The change-of-measure identity is stated for every `F`, including non-integrable ones. This is not a loophole. Integrability of F under P_{θ+h} is equivalent to integrability of Λ·F under P_θ, so when F is not integrable both Bochner integrals are 0 and the identity holds. Conversely, the identity cannot hide anything.
   - For n = 0, both sides are integrals over a one-point space with Λ = 1 (empty product), which is consistent.

4. **OK: `integral_sampleLR`, `integral_sampleLR_sq`, `memLp_sampleLR`.** These give E_θ[Λ] = 1 and E_θ[Λ²] = exp(h²/v)^n = exp(n h²/v), the correct χ²-divergence for n i.i.d. shifts. They hold for every n, including n = 0, where Λ = 1 and both values are 1.

5. **OK: `hcr_of_change_of_measure` (abstract HCR).**
   - **Hypotheses:** T, L ∈ L²(N), N a probability measure, E[L] = 1, E[L²] = K, E[T] = θ, E[LT] = θ + h.
   - **Conclusion:** h² ≤ Var(T)·(K − 1).
   - This is Cauchy–Schwarz applied to Cov(T, L−1) = h and Var(L) = K − 1. It is exactly the Lehmann–Casella HCR inequality [g(θ+h) − g(θ)]² ≤ Var_θ(T)·E_θ[(L−1)²] with g = id.
   - The hypotheses are consistent. The Gaussian Λ satisfies them, so they are not vacuous.
   - The MemLp hypotheses rule out the Bochner convention (an integral of 0 for a non-integrable function) and the variance convention (0 for a non-L² function), so `Var[T; N]` is the genuine variance.
   - L is not required to be nonnegative or to be an actual likelihood ratio. This is a harmless generalization: the result is pure Cauchy–Schwarz.

6. **NIT: `hcr_of_change_of_measure`, the hypothesis `hK : 1 < K` is stronger than needed.**
   - E[L] = 1 implies K = E[L²] ≥ 1 automatically.
   - If K = 1, then L = 1 a.s., so E[LT] = θ, which forces h = 0, and the conclusion 0 ≤ 0 holds.
   - So the inequality holds without `hK`. This does no harm: it only makes the lemma slightly less general. The downstream use always has K = exp(n h²/v) > 1 for h ≠ 0.

7. **OK: `cramerRao_gaussian_sample` (main theorem).**
   - **Hypotheses:** n ≥ 1; v ≠ 0 (known variance); T is any function of the whole sample (it does not depend on θ); T ∈ L²(P_θ) at the true θ; and ∀ t, ∫ T dP_t = t.
   - **Conclusion:** v/n ≤ Var_θ(T). This is the correct inverse Fisher information, since I_n(θ) = n/v.
   - **Edge cases checked:**
     - (a) Bochner convention in `hunb`. "∫ T dP_t = t" is weaker than "T is integrable and unbiased at t", because a non-integrable T would satisfy it only at t = 0. It cannot be exploited, though. T ∈ L²(P_θ) and Λ ∈ L²(P_θ) give integrability of T under every P_{θ+h}, so `hunb` is genuine unbiasedness everywhere.
     - (b) Variance convention. `hT` ensures `Var` is not the junk value 0. `hT` is genuinely required: without it, a non-L² unbiased estimator would have `Var = 0` in Lean and the bound would fail.
     - (c) n = 0 is excluded by `hn`. With n = 0 the conclusion would read 0 ≤ Var under the 1/0 = 0 convention, and `hunb` would be unsatisfiable anyway.
     - (d) v : ℝ≥0 with v ≠ 0 means v > 0, as stated in the docstring.
     - (e) `Measure.pi` over `Fin n → ℝ` is the correct i.i.d. law.
     - (f) Measurability. `MemLp` gives a.e.-strong measurability only under P_θ, which suffices because all P_t are mutually absolutely continuous.
   - **Quantifiers:** `θ` and `v` are fixed and `t` is universal. This is the standard notion of a uniformly unbiased estimator in a known-variance model.
   - No regularity of T (differentiability under the integral) is assumed, which is stronger than Casella–Berger Thm 7.3.9 and in line with the HCR approach of Lehmann–Casella.

8. **NIT: `cramerRao_gaussian_sample`, unbiasedness for all t is more than needed.**
   - The HCR limit only uses unbiasedness at θ and at θ + h for h in a punctured neighbourhood of 0. Even weaker, it only needs t ↦ E_t[T] to have derivative 1 at θ.
   - Requiring unbiasedness for every t ∈ ℝ is the textbook hypothesis, so this is not a defect. It only means the theorem is less general than the proof technique allows.

9. **NIT: `sampleMean_witness`, the statement does not certify non-vacuity by itself.**
   - The statement is `v/n ≤ Var(sampleMean) ∧ Var(sampleMean) = v/n`. The first conjunct follows trivially from the second.
   - The docstring says the sample mean "satisfies every hypothesis of `cramerRao_gaussian_sample`". That fact (`MemLp` at θ, and unbiasedness for all t) is established only inside the proof, not in the statement.
   - A statement-only reviewer therefore cannot see that the main theorem's hypotheses are satisfiable. The witness does in fact satisfy them: the proof builds `hT` and `hunb` and applies the main theorem.
   - **Suggested fix:** state `MemLp (sampleMean n) 2 P_θ ∧ (∀ t, ∫ sampleMean n ∂P_t = t) ∧ Var = v/n`.
   - The same pattern occurs in `cramerRao_witness` in `CramerRaoGaussian.lean`.
   - **Mathematical check:** the sample mean is non-degenerate, is unbiased, and has variance v/n. This is correct, and it shows the bound is sharp (efficiency of the sample mean).
   - `sampleMean` with n = 0 is 0/0 = 0, but the witness assumes `hn`, so this does not matter.

10. **NIT: citations.**
    - In Casella–Berger (2nd ed.), Thm 7.3.9 is the general Cramér–Rao inequality. The i.i.d. case is Corollary 7.3.10. As far as I recall, Example 7.3.12 is the continuation of the Poisson example, not the normal mean. Please verify the example number; Cor 7.3.10 may be the better citation for the i.i.d. sample form.
    - The Lehmann–Casella §2.5 (information inequality, including HCR) citation is appropriate.
    - The phrase "special case τ(θ) = θ" is accurate.

11. **OK: dependency `tendsto_hcr_bound`.** It states h²/(exp(h²/v) − 1) → v as h → 0 with h ≠ 0. This is correct, since e^u − 1 ~ u. The main theorem applies it with v/n in place of v, using exp(h²/v)^n = exp(h²/(v/n)). The supremum of the HCR bound is therefore the CR bound v/n, which is the correct limit.

12. **OK: docstrings generally.** The module header and theorem docstrings match their statements. The claim "No regularity of T" is accurate apart from the a.e.-strong measurability built into `MemLp`, which is implicit.
