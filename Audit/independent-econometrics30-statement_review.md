# Independent statement review: `Econometrics/TimeSeries/PsiSummable.lean`

Reviewer: adversarial statement audit (proofs ignored; the file builds).
Context read: `psiW`, `psiW_eq`, `psiW_unique`, `psiW_arma11`, `psi_ma_isARMA` (PsiWeights.lean);
`companion`, `lagPoly`, `compCLM`, `e0`, `IsARMA`, `stable_iff_roots_outside`,
`companion_mulVec_zero/succ` (ARMA.lean); `VAR.Stable` (VAR.lean).
References: Hamilton (1994) §1.2 (companion form F, dynamic multiplier `ψⱼ = f₁₁^{(j)}`), §3.4;
Brockwell–Davis (1991) Thm 3.1.1.

## Verdict

**No defects found.** All statements say what they claim and match the canonical results in
their stated (narrower) scope. Four NITs concern documentation/citation precision and one
concerns how much the ARMA(1,1) "witness" actually exercises.

## Findings

1. **OK — `psiW_ar_eq_companion`: ψⱼ = (Cʲ e₀)₀.**
   `companion φ` has row 0 equal to `φ` and ones on the subdiagonal (`(j : ℕ) + 1 = i`), which is
   Hamilton's F (eq. 1.2.3) with 0-based indices. `compIter φ j = (compCLM φ ^ j) (e0 1) = Cʲ e₀`,
   and coordinate 0 of it is `(Cʲ)₀₀ = f₁₁^{(j)}`. `delta0` is θ(L) = 1, so `psiW φ delta0` is the
   pure-AR ψ recursion `ψⱼ = 1{j=0} + Σₖ φₖ ψ_{j−1−k}` (guarded by `k+1 ≤ j`, so no truncated-ℕ
   subtraction leak). For AR(1) this gives aʲ, consistent with `psiW_ar1`. Correct.

2. **OK — `compIter_apply`.** `(Cʲe₀)ᵢ = (C^{j−i}e₀)₀` if `i ≤ j`, else 0. The ℕ subtraction
   `j - i` is guarded by `i ≤ j`, and the `else 0` branch is the true value (the shift structure
   pushes e₀ down one slot per step). Correct, not trivialised.

3. **OK — `abs_psiW_ar_le`, `summable_psiW_ar`.** `|ψⱼ| ≤ ‖Cʲ‖` (operator norm for the sup norm,
   and `‖e₀‖ = 1`), and `VAR.Stable A := Summable (‖Aʲ‖)`, so the comparison gives
   `Summable |ψⱼ|`. The conclusion is a `Summable` statement, not a `tsum`, so no junk-value issue.

4. **OK — root condition encoding (`summable_psiW_ar_of_roots`).**
   `lagPoly φ z = 1 − Σⱼ φⱼ z^{j+1}` = Hamilton's `1 − φ₁z − … − φ_{p+1}z^{p+1}` after the index
   shift; the hypothesis `∀ z : ℂ, lagPoly (φ : ℂ) z = 0 → 1 < ‖z‖` is "all (complex) roots strictly
   outside the unit circle", the B–D/Hamilton condition. It is not vacuous (`psi_summable_witness`
   discharges it for φ = 1/2) and not contradictory. The degenerate φ = 0 case (no roots, condition
   vacuously true) correctly yields ψ = δ₀, which is summable, so it is not a hole.

5. **OK — `ar_ma_isARMA_of_roots` expresses the causal AR equation.**
   `IsARMA 0 φ ε x` unfolds to `∀ t, x t = 0 + Σⱼ φⱼ x(t−1−j) + ε t`, i.e.
   `x_t = Σₖ φₖ x_{t−1−k} + ε_t` with zero intercept, and `x t = Σ' j, ψⱼ ε(t−j)` is a one-sided
   (causal) filter of current/past ε. Tsum edge case: the series converges absolutely (summable |ψ|,
   bounded ε), and in any case the conclusion is an identity that would be *false* for generic ε if
   the tsums were junk 0 (it would force ε ≡ 0), so the statement cannot be satisfied trivially. The
   bound `hε : ∀ t, |ε t| ≤ K` is a genuine restriction (for K < 0 it is unsatisfiable, which only
   makes the theorem vacuous in that instance, not misleading). The `t - j` cast (ℕ→ℤ) is
   integer subtraction, no truncation.

6. **NIT — the theorem is existence only, but is labelled "Causal AR(p+1) representation" and the
   file cites B–D Thm 3.1.1.** B–D 3.1.1 is (i) in L² for white noise, (ii) an iff (causal ⇔ φ(z) ≠ 0
   on |z| ≤ 1), and (iii) includes uniqueness of the stationary solution. Here: pathwise bounded ε
   only, one direction only, and no uniqueness in this file (uniqueness among bounded solutions is
   `arma_unique` in ARMA.lean, not cited here). The module docstring does say "for every bounded ε",
   but it should add the explicit caveat already present in ARMA.lean's scope note: pathwise,
   bounded noise only, which excludes i.i.d. Gaussian noise (a.s. unbounded paths), and the L²
   result of B–D 3.1.1 is not stated. The conclusion also does not record that the solution is
   bounded or that the series converges; both are true but have to be recovered from
   `psi_ma_isARMA`'s hypotheses.

7. **NIT — the scope note is honest about "pure AR" but incomplete.** "Scope: the companion argument
   covers pure AR …" is accurate (`delta0` is hard-wired into every summability theorem). It omits
   the pathwise/bounded-ε restriction (see 6), and it does not say that the converse
   (summable ψ ⇒ root condition) is not stated, even though `stable_iff_roots_outside` is an iff and
   B–D 3.1.1 is an iff.

8. **NIT — `psiW_arma11_summable` is a weak "witness with a nontrivial MA part".**
   The statement is correct: θ = (1, b, 0, …), φ = a, and `ψ₀ = 1`, `ψ_{j+1} = aʲ(a+b)` (from
   `psiW_arma11`) is summable for |a| < 1; |a| < 1 is exactly the root condition for 1 − az. But it
   is proved from the closed form, not from the root condition or from any general ARMA summability
   theorem (none exists in the file), so it witnesses no general result and is not linked to
   `lagPoly`/`stable_iff_roots_outside`. Listing it in the module header next to the AR theorems may
   suggest more ARMA coverage than exists; the header should say it is a standalone special case.
   (It also stops at summability; the ARMA(1,1) recursion itself would follow from `psi_ma_isARMA`
   but is not stated.)

9. **NIT — citation granularity.** "Hamilton §1.2 (… `ψⱼ = (Fʲ)₁₁`)" is right (Hamilton writes it as
   the dynamic multiplier `∂y_{t+j}/∂w_t = f₁₁^{(j)}`, eq. 1.2.28 area); "§3.4" (AR(p) processes) is
   appropriate. Nothing is miscited, but neither Hamilton nor B–D proves summability via the operator
   norm of Cʲ; the docstrings do not claim that, so this is fine as is.

10. **OK — `psi_summable_witness`.** It proves the root hypothesis for φ = 1/2 (only root z = 2) and
    derives summability *through* `summable_psiW_ar_of_roots`, so the main hypothesis is shown
    satisfiable. Non-vacuity holds. (Only p = 0 is exercised; a p ≥ 1 instance would be a stronger
    sanity check, but nothing in the statements depends on p = 0.)

11. **OK — no contradictory or vacuous hypotheses; no Lean edge-case trivialisation found.**
    All ℕ subtractions are guarded (`compIter_apply`, `psiW`); `Fin (p+1)` forces AR order ≥ 1 with
    φ_p = 0 allowed (documented in ARMA.lean), so every AR order ≥ 1 is covered; `tsum` appears only
    in the `ar_ma_isARMA_of_roots` conclusion, where junk values cannot make it true (finding 5).
