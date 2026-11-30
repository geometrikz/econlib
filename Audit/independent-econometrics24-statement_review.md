# Independent statement review: `EconLean/Econometrics/CramerRaoGaussian.lean`

Reviewer: independent adversarial statement audit (proofs ignored; the file builds).
Reference points: Lehmann–Casella, *TPE* 2nd ed. §2.5 (HCR inequality, information inequality); Casella–Berger Thm 7.3.9.

## Verdict

**No defects found.** All statements are mathematically correct, the hypotheses are satisfiable and not vacuous, and the Lean junk-value conventions (Bochner integral = 0 off L¹, `variance` = 0 off L²) do not make any statement trivial or change what it means. There are four NITs, all about docstrings or scope.

## Findings

1. **OK: `gaussLR` (likelihood ratio formula).**
   ((x−θ)² − (x−θ−h)²)/(2v) = (2h(x−θ) − h²)/(2v) = (h(x−θ) − h²/2)/v. This matches dN(θ+h,v)/dN(θ,v). The value at `v = 0` is junk (division by zero gives 0, so L = exp(−0) … = 1), but every use of it is guarded by `hv : v ≠ 0`.

2. **OK: `integral_gaussianReal_shift`.**
   The statement covers *every* `f : ℝ → ℝ` with no integrability hypothesis. That is still correct: both sides are Lebesgue integrals of the same function, pdf(θ+h)·f = pdf(θ)·L·f, so they agree whether or not that function is integrable (both are 0 when it is not). There is no junk-value loophole.

3. **OK: `integral_gaussLR` and `integral_gaussLR_sq`.**
   E_θ[L] = 1 and E_θ[L²] = exp(h²/v) are correct. This is the χ²-divergence identity χ²(N(θ+h,v) ‖ N(θ,v)) = exp(h²/v) − 1.

4. **OK: `hcr_gaussian` (formula and quantifiers).**
   The conclusion is h² ≤ Var_θ(T)·(exp(h²/v) − 1). This is the Lehmann–Casella HCR bound Var_θ(δ) ≥ [g(θ+Δ) − g(θ)]² / E_θ[(p_{θ+Δ}/p_θ − 1)²] with g = id. Written in multiplied form, it stays meaningful when h = 0 (it reads 0 ≤ 0).
   The hypotheses match the textbook: finite variance at θ, plus unbiasedness at θ and at θ+h only. The textbook support condition holds automatically for Gaussians.
   - *Junk-integral check on `hh`.* If T were not integrable under N(θ+h, v), the Bochner integral would be 0, and `hh` would become the accidental equation 0 = θ+h. That cannot happen here. T ∈ L²(N(θ,v)) and L ∈ L²(N(θ,v)) (`memLp_gaussLR`) give L·T ∈ L¹(N(θ,v)), so by item 2, T ∈ L¹(N(θ+h,v)). So `hh` is always a genuine unbiasedness equation.
   - *Junk-integral check on `h0`.* L² implies L¹ for a probability measure, so `h0` is genuine.
   - *Junk-variance check.* `hT` rules out the case where `Var` silently equals 0. Without `hT`, the conclusion could fail for an unbiased T with infinite variance (Var would read as 0). So the hypothesis is needed, and it matches the textbook "finite variance" assumption.
   - *Necessity of `hv`.* If v = 0, N(θ,0) is the Dirac measure at θ. Then T(x) = x is unbiased everywhere, yet the conclusion would read h² ≤ 0·(exp 0 − 1) = 0, which is false for h ≠ 0. So `hv` is necessary and not decorative.

5. **OK: `cramerRao_gaussian` (formula, quantifier, Lean edge cases).**
   The conclusion is v ≤ Var_θ(T), where v = 1/I(θ) and I(θ) = 1/v is the Fisher information of N(θ,v). This is correct.
   - Requiring unbiasedness for all t ∈ ℝ is the standard definition of an unbiased estimator (Casella–Berger, Lehmann–Casella), so the quantifier is right.
   - Bochner junk: for t ≠ 0, a non-integrable T would make `hunb t` the false statement 0 = t. As shown in item 4, T is in fact integrable under every N(t,v), so `hunb` means what it says. (At t = 0 a junk 0 = 0 would have been harmless anyway.)
   - Requiring L² only at the true θ is the textbook requirement.
   - The bound is non-vacuous: see item 7.

6. **NIT: `cramerRao_gaussian`'s unbiasedness hypothesis is stronger than the proof uses.**
   The proof uses `hunb` only at θ and at θ+h for h near 0. The theorem could therefore assume `∀ᶠ t in 𝓝 θ, ∫ T dN(t,v) = t`, which is the local form that matches the information inequality's local nature. Keeping the global form is a defensible choice, because it is the textbook definition of unbiasedness. This is an optional generalization, not an error.

7. **OK: `cramerRao_witness` (non-degenerate).**
   `T = id` with any `v ≠ 0` satisfies `hT` and `hunb`, and its variance equals v exactly, so the bound is attained. This shows that the hypothesis set of `cramerRao_gaussian` is satisfiable and that the bound is sharp. The first conjunct follows from the second. It is still useful, because it shows the theorem's hypotheses are dischargeable for this T.
   - Minor point: there is no separate witness for `hcr_gaussian`. Its hypotheses are the same instances (T = id, unbiased at θ and θ+h), so non-vacuity is clear. The HCR bound is strict for h ≠ 0, since h² < v(exp(h²/v) − 1), which is the expected behaviour.

8. **NIT: "1/I(θ)" and "inverse Fisher information" are informal glosses.**
   The file never defines Fisher information. The phrase "Var_θ(T) ≥ v = 1/I(θ)" is a correct mathematical remark, but it is not part of any formal statement. A reader should not take the file as formalizing the general information inequality Var ≥ (ψ′)²/I(θ). Only its Gaussian-location, g = id instance is formalized here.

9. **NIT: The scope is narrower than Casella–Berger 7.3.9.**
   CB 7.3.9 bounds Var W ≥ (d/dθ E_θ W)² / I(θ) for estimators with any expectation, under regularity conditions. The file covers only unbiased estimators of θ itself. The header says "unbiased for every θ", so the docstrings are honest. Calling it "Casella–Berger Thm 7.3.9" without the word "specialization" slightly overstates the coverage.

10. **OK, with a minor NIT: the scope note on n samples.**
    The note says that for n i.i.d. draws one can apply the result to x̄ ∼ N(θ, v/n), which covers estimators that are functions of x̄, and that the general n-sample bound over all estimators is not formalized. That is accurate and appropriately hedged. Mathematically, the general case does follow, because x̄ is sufficient and Rao–Blackwell lets any unbiased estimator be replaced by a function of x̄ without raising its variance. The note could mention this route, but it makes no false claim.
    "Equivalently, any one-dimensional Gaussian location model" is accurate.

11. **NIT, unverified: the theorem numbers cited from Lehmann–Casella.**
    The header cites "Thm 5.10 and Ex. 5.12" for HCR and "Thm 5.15" for the information inequality in L–C 2nd ed. §2.5. I am fairly confident that Thm 5.15 is the information inequality. I could not confirm the HCR numbering from memory, so it should be checked against the book. Casella–Berger Thm 7.3.9 as the Cramér–Rao inequality is correct.

12. **OK: the header's "no differentiability or regularity of T" claim for HCR.**
    This is accurate. The only assumptions are L² at θ and the two unbiasedness equations, which is exactly the selling point of HCR over Cramér–Rao.

## Summary

Verdict: **no DEFECTs.**
NITs:
- (6) The unbiasedness hypothesis could be weakened to a neighbourhood of θ.
- (8) Fisher information appears only in docstrings and is never defined.
- (9) The result is a specialization of CB 7.3.9 to g = id.
- (10) The scope note could mention the sufficiency/Rao–Blackwell route.
- (11) The L–C theorem numbers should be checked.

The Bochner and variance junk-value edge cases were checked and are harmless. Integrability of T under every shifted measure follows from `hT` together with L ∈ L².
