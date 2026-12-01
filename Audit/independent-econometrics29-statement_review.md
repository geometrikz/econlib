# Independent statement review: `Econometrics/TimeSeries/PsiWeights.lean`

Reviewed: `/home/user/work/EconLean/Econometrics/TimeSeries/PsiWeights.lean`, with `IsARMA`, `lagPoly` and the module docstring of `/home/user/work/EconLean/Econometrics/TimeSeries/ARMA.lean`. Only the statements were checked; the proofs are machine-checked.

## Verdict

**No defects.** Every statement matches the canonical results it cites (Hamilton 1994 §3.4–3.7; Brockwell–Davis §3.3, eq. 3.3.3). No Lean edge case makes any statement trivial. There are three minor NITs, all about documentation.

## Findings

1. **OK: the recursion `psiW` / `psiW_eq` and its indexing.**
   - The definition gives `ψ_j = θ_j + Σ_{k : Fin (p+1), k+1 ≤ j} φ_k ψ_{j−(k+1)}`.
   - In the file, `φ_k` is the coefficient on lag `k+1`. In Brockwell–Davis 0-based notation this reads `ψ_j = θ_j + Σ_{1≤m≤min(j,p+1)} φ_m ψ_{j−m}`, which is B–D (3.3.3) with the convention θ_0 = 1 left free.
   - The natural subtraction `j − (k+1)` only appears inside the guard `k+1 ≤ j`. It never truncates, so the `j < k+1` terms are really zero and are not a wrapped-around `ψ_0`.
   - `psiW_eq` turns the `dite` into an `ite` with the same content.
   - θ_0 is not forced to be 1, so ψ_0 = θ_0. This is more general than the textbook, not wrong.

2. **OK: `psiW_unique`.** It is a genuine uniqueness statement: any `ψ` that satisfies the same recursion for every `j` equals `psiW`. The hypothesis is not trivial.

3. **OK: `lagPS` and `psiW_powerSeries`.**
   - `lagPS φ = 1 − Σ_k C(φ_k) X^{k+1}` is the same sign and index convention as `lagPoly` in `ARMA.lean`, `φ(z) = 1 − Σ φ_j z^{j+1}`.
   - The conclusion `mk ψ * lagPS φ = mk θ` is exactly `ψ(z)φ(z) = θ(z)` in `ℝ⟦X⟧`.
   - The constant term of `lagPS` is 1, so `lagPS` is a unit, and this is equivalent to `ψ = θ/φ` as formal power series (Hamilton's ψ(L) = θ(L)/φ(L)). No analytic convergence is claimed, and none is needed.

4. **OK: `psiW_ar1`.** With `p = 0`, `φ_0 = a` and `θ = δ_0`, the model is `x_t = a x_{t−1} + ε_t`, and the statement says `ψ_j = a^j` for every `j`. The case `a` with `|a| ≥ 1` is included, which is correct for the formal recursion.

5. **OK: `psiW_arma11`.**
   - The coefficients are θ_0 = 1, θ_1 = b and θ_j = 0 for j ≥ 2, with φ_0 = a.
   - The statement gives `ψ_0 = 1` and `ψ_{j+1} = a^j (a+b)`. This is the canonical ARMA(1,1) result `ψ_j = a^{j−1}(a+b)` for `j ≥ 1` (Hamilton §3.5; B–D Example 3.3.1).
   - Writing `j+1` avoids the `j−1` natural-subtraction problem at j = 0.

6. **OK: `psi_ma_isARMA` expresses the ARMA equation.**
   - Unfolding `IsARMA 0 φ w x` gives `x_t = 0 + Σ_{j<p+1} φ_j x_{t−1−j} + w_t`.
   - Here `w_t = Σ'_j θ_j ε_{t−j}` and `x_t = Σ'_j ψ_j ε_{t−j}`. Together this is `φ(L)x_t = θ(L)ε_t` with lag polynomial `1 − Σ φ_k L^{k+1}`.
   - The ℤ/ℕ casts are correct. `t − j` is `t − (↑j : ℤ)` because `ε : ℤ → ℝ` and `t : ℤ`. `IsARMA` uses `t − 1 − ↑j` with `j : Fin (p+1)`.
   - A zero intercept is the canonical mean-zero ARMA. A non-zero mean is a trivial shift and its absence is not a gap.
   - Allowing θ to have infinite support (θ : ℕ → ℝ) generalises ARMA(p+1, q).

7. **OK: the `tsum` junk-value edge case does not make `psi_ma_isARMA` trivial.**
   - There is no summability hypothesis on θ, so the `w_t` series could in principle silently become 0.
   - It cannot here. From `θ_j = ψ_j − Σ_k φ_k ψ_{j−k−1}` with `Σ|ψ| < ∞` and finitely many `φ_k`, it follows that `Σ|θ_j| < ∞`, so `θ_j ε_{t−j}` is summable whenever ε is bounded. The `x_t` series is summable by the hypotheses directly.
   - Both `tsum`s are therefore genuine sums, and the equation is the real identity rather than a `0 = 0` artefact. The proof (`hpt`, `Summable.tsum_sub`) confirms this.

8. **OK: the hypotheses are neither vacuous nor too strong.**
   - Bounded ε (`|ε t| ≤ K`) together with `Σ|ψ_j| < ∞` is the natural pathwise setting. A series `Σ ψ_j ε_{t−j}` converges absolutely for every bounded ε only when ψ ∈ ℓ¹, so absolute summability is essentially the right condition and is not overkill.
   - The hypothesis is weaker than the root condition, and that is an advantage. Example: if `φ(z) = 1 − 2z` and `θ(z) = 1 − 2z`, then `ψ = δ_0` is summable even though the AR root lies inside the unit circle. The conclusion `x = ε` still correctly solves `x_t = 2x_{t−1} + ε_t − 2ε_{t−1}`.
   - The hypotheses can be satisfied: see the witness in finding 9, plus any bounded ε such as ε = 0.

9. **OK: the witness `psi_ar1_witness` is non-degenerate.**
   - For `a = 1/2`, it shows the ψ-weights equal `(1/2)^j`. These are non-zero, and their absolute values are summable.
   - So `psi_ma_isARMA` applies with non-trivial weights to every bounded ε.

10. **OK: the scope note is honest.**
    - It says "summability of ψ is assumed, not derived from the root condition of `stable_iff_roots_outside`", and that is accurate: there is no theorem linking `stable_iff_roots_outside` to `Summable |psiW|`.
    - It says "pathwise for bounded ε", matching `ARMA.lean`. That file's docstring already says this rules out Gaussian (a.s. unbounded) noise and that the L² theory is not stated.

11. **NIT: the witness covers only the pure AR case.**
    - `psi_ar1_witness` uses θ = δ_0. No witness has a non-trivial MA part, for example ARMA(1,1) with `b ≠ 0`, where `ψ_{j+1} = (1/2)^j(1/2+b)` is clearly summable.
    - This does not affect correctness, because the theorem does not depend on θ's shape. It would only show off the MA side.

12. **NIT: the θ-indexing convention differs between files.**
    - `ARMA.lean` writes the MA part as `w_t = ε_t + Σ θ_k ε_{t−1−k}`, where θ_k is the coefficient on lag k+1 and θ_0 = 1 is implicit.
    - `PsiWeights.lean` uses θ_j for lag j, with θ_0 = 1 as a normalisation that is not enforced.
    - Each file is internally consistent, and `PsiWeights` states its own convention, but a reader moving between the files could misalign θ by one lag. A one-line cross-note would help.
    - Also, the `ARMA.lean` scope note says "the ψ-weights θ(z)/φ(z) are not computed". That is now stale at the project level and could point to `PsiWeights.lean`.

13. **NIT: some citations are loose.**
    - Lütkepohl (2005) §2.1.2 is the MA representation of a *VAR* (matrix-valued Φ_i). It is relevant by analogy but is not a scalar ARMA ψ-weight source.
    - The Hamilton equation number [3.7.11] could not be checked against the text here. The substantive Hamilton content (ψ(L) = θ(L)/φ(L), ARMA(1,1) weights) is in §3.5, which the docstring also cites.
    - Brockwell–Davis §3.3 (3.3.3) matches the recursion.
    - None of this affects the mathematics.

14. **OK: the docstrings match the statements.** The module bullets and each theorem's docstring describe what is actually proved. Examples: "`ψ₀ = 1`, `ψ_{j+1} = aʲ(a + b)`" and "IsARMA with zero intercept". Nothing promises uniqueness or boundedness of the MA(∞) solution, and those are not proved here.
