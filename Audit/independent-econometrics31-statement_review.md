# Independent statement review: Econometrics/TimeSeries/PsiARMA.lean

Reviewer scope: theorem statements only; proofs are machine-checked and were not reviewed. Context definitions read: `psiW`, `psiW_eq`, `psiW_unique`, `psiW_powerSeries`, `psi_ma_isARMA` (PsiWeights.lean); `delta0`, `summable_psiW_ar_of_roots`, `psi_summable_witness`, `psiW_arma11_summable` (PsiSummable.lean); `IsARMA`, `lagPoly` (ARMA.lean).

## Verdict

**No defects found.** The statements correctly formalize the existence direction of the causal ARMA representation (Hamilton 1994 §3.5; Brockwell–Davis Thm 3.1.1), restricted to bounded noise paths as the scope note says. Four NITs below concern documentation precision and how strong the witness is. None of them changes what is proved.

## Findings

1. **OK: `shiftBy` definition and ℕ subtraction.** `shiftBy m f j = if m ≤ j then f (j - m) else 0`. Truncated subtraction is only reached when `m ≤ j`, so it is guarded, and the value is 0 before lag m. This is the standard lag operator on one-sided sequences.

2. **OK: linearity (`psiW_add`, `psiW_mul`, `psiW_zero`, `psiW_finsetSum`).** These are pointwise function equalities in θ with φ fixed. They hold because the recursion `ψ_j = θ_j + Σ_k φ_k ψ_{j-1-k}` (with the `k+1 ≤ j` guard) is linear in θ. All quantifiers are universal, with no side conditions that could make them vacuous.

3. **OK: shift equivariance (`psiW_shiftBy`).** `psiW φ (shiftBy m θ) = shiftBy m (psiW φ θ)`, i.e. ψ(Lᵐθ) = Lᵐψ(θ). This is correct because the recursion is causal: the input is zero before m, so the output is zero before m and then repeats the unshifted recursion. The statement matches the docstring.

4. **OK: finite-MA decomposition (`finite_ma_decomp`, `psiW_finite_ma`).**
   - The hypothesis `∀ j, q < j → θ j = 0` is exactly "θ has order ≤ q".
   - The formula `ψ_j = Σ_{m ≤ q} θ_m · (Lᵐ ψ^AR)_j = Σ_{m ≤ min(q,j)} θ_m ψ^AR_{j−m}` is the convolution θ * ψ^AR. This equals the coefficients of θ(z)·(1/φ(z)), with `ψ^AR = psiW φ δ₀` the coefficients of 1/φ(z). It matches Hamilton [3.5.x] and Brockwell–Davis (3.1.7) (the ψ-weights of θ(z)/φ(z)).
   - `psiW_powerSeries` in PsiWeights.lean independently confirms `ψ(z)φ(z) = θ(z)` with `lagPS φ = 1 − Σ φ_k z^{k+1}`.

5. **OK: root condition (`summable_psiW_of_roots`).**
   - `lagPoly φ z = 1 − Σ_j φ_j z^{j+1}`, so the hypothesis "every complex zero has ‖z‖ > 1" is exactly φ(z) ≠ 0 for |z| ≤ 1 (Brockwell–Davis 3.1.1).
   - The condition is not contradictory. `psi_summable_witness` shows that φ = (1/2) satisfies it.
   - φ ≡ 0 satisfies it vacuously, because lagPoly is then the constant 1. That gives the pure MA(q) case with ψ = θ, which is a correct degenerate case and not a trivialization.
   - The conclusion is absolute summability of `|psiW φ θ j|`. This is the substantive ℓ¹ claim.
   - The common-zeros condition of Brockwell–Davis is needed only for the converse, which is out of scope.

6. **NIT: `arma_ma_isARMA_of_roots` allows θ₀ ≠ 1.**
   - The conclusion `IsARMA 0 φ w x` with `w t = Σ' j, θ j * ε (t - j)` unfolds to `x_t = Σ_k φ_k x_{t−1−k} + Σ_{j ≤ q} θ_j ε_{t−j}`.
   - The tsum is a genuine finite sum, because θ has finite support by `hq`, so `tsum_eq_sum` applies. The tsum-of-non-summable = 0 convention cannot be reached on the MA side.
   - θ₀ is not normalized to 1. This is a harmless generalization:
     - with θ₀ = 1 it is exactly the textbook ARMA(p+1, q);
     - with θ₀ ≠ 0 it is the textbook model driven by θ₀ε;
     - with θ₀ = 0 it is the same model with a relabelled MA polynomial.
     The textbook case is included, and nothing false is asserted.
   - Precision issue: neither the docstring nor the header says that θ₀ is free. ψ₀ = θ₀ rather than 1, which differs from the usual "ψ₀ = 1" convention. A one-line remark would help readers.
   - c = 0 (mean-zero, no intercept) is fixed. This is consistent with the docstring.

7. **OK: the tsum edge case does not trivialize the AR side.**
   - `x t = Σ' j, psiW φ θ j * ε (t - j)` is summable for every t, from `summable_psiW_of_roots` and `|ε| ≤ K`, so the tsum is a genuine series value and not the junk value 0.
   - The equation is then a real identity between convergent series. It is not trivially true: a nonzero ε with θ₀ ≠ 0 forces x ≠ 0.
   - `hε` requires K to exist. K ≥ 0 follows automatically, and the hypothesis is satisfiable (ε = 0, or any bounded path).

8. **NIT: the ARMA orders are upper bounds.** "ARMA(p+1, q)" in the docstrings means "AR order ≤ p+1, MA order ≤ q". φ_p = 0 and θ_q = 0 are allowed, and the witness itself has p = 0, i.e. AR(1). This is standard and harmless, but the docstrings read as exact orders.

9. **NIT: the witness is weak relative to the headline theorem.**
   - `arma11_witness` does use the general theorem: it calls `summable_psiW_of_roots` with q = 1 and a genuinely nonzero MA part for b ≠ 0, with b universally quantified. That shows the finite-MA hypothesis is satisfiable with q > 0.
   - It does not instantiate `arma_ma_isARMA_of_roots` (the representation/equation result), only the summability lemma. The final theorem's hypotheses are jointly satisfiable, since the same roots fact plus any bounded ε works, but no explicit instance is stated.
   - Its conclusion is a special case (a = 1/2) of the already existing `psiW_arma11_summable` (any |a| < 1, proved directly). The new witness adds no mathematical content beyond confirming that the general theorem applies. As a non-vacuity check it is adequate.

10. **NIT: the header formula differs syntactically from the Lean statement.** The module header writes `Σ_{j ≤ q} θⱼ ε_{t−j}`, while the Lean statement uses `∑' j : ℕ`. These are equal under `hq` (finding 6), so this is cosmetic.

11. **OK: the scope note is honest.**
    - "Existence only, pathwise for bounded ε (excludes Gaussian noise); the L² theory, uniqueness and the converse of Brockwell–Davis Thm 3.1.1 are not stated." This is accurate.
    - i.i.d. Gaussian paths are a.s. unbounded, so the exclusion is correctly flagged.
    - `psiW_unique` is uniqueness of the recursion's solution, not uniqueness of the stationary ARMA solution. The note does not conflate the two.

12. **OK: citations.**
    - Hamilton (1994) §3.5 is "Mixed Autoregressive Moving Average Processes". It discusses ψ(L) = θ(L)/φ(L) under the root condition.
    - Brockwell–Davis (1991) Thm 3.1.1 is the causality theorem with ψ(z) = θ(z)/φ(z), and the file labels its "existence direction" correctly.
    - Neither citation is misleading.

13. **OK: no contradictory or vacuous hypotheses.** Every hypothesis in every theorem is satisfiable simultaneously: φ = (1/2), finite θ, ε = 0 or any bounded path, any K ≥ sup|ε|. No hypothesis smuggles in the conclusion: summability of ψ is derived, not assumed, in `arma_ma_isARMA_of_roots`.
