# Independent statement review: ARMASpectralInversion.lean

Scope: theorem statements only (proofs compile). Checked against Hamilton (1994) §6.1 and Brockwell & Davis (1991) §4.3,
the dependencies (`specOf`, `linAutocov`, `ar1_causal_witness`, `arma11_linAutocov_succ`, `arma11_specOf`,
`integral_cos_mul_cos`) and the blueprint section "Spectral inversion for AR(1) and ARMA(1,1)" in `econometrics5.tex`.

## Verdict

**No DEFECTs found.** All statements are correct, have satisfiable non-vacuous hypotheses, use the right constants
(the 1/(2π) normalisation in `specOf` and the 2π in the Poisson-kernel integral), and match the blueprint. 6 NITs are listed below.

## Independent numerical verification (python, periodic trapezoid rule with N = 20000, which is spectrally accurate)

| Claim | Grid | Max abs error |
|---|---|---|
| ∫_{−π}^{π} cos(kω)/(1−2a cos ω+a²) dω = 2π a^k/(1−a²) | a ∈ {−0.9,−0.5,0,0.3,0.5,0.8,0.95}, k = 0..6 | 8.4e−13 |
| ARMA(1,1): ∫ s = σ²(1+2ab+b²)/(1−a²); ∫ s·cos((n+1)ω) = σ² aⁿ(a+b)(1+ab)/(1−a²) | a ∈ {−0.8,−0.3,0.5,0.9}, b ∈ {−2,−0.5,0,0.4,1.5}, σ² ∈ {1,2.5}, n = 0..5 | 1.4e−13 |
| These closed forms agree with σ² Σ_j ψ_j ψ_{j+h} computed directly from ψ₀=1, ψ_j=a^{j−1}(a+b) (3000 terms) | same grid | (included above) |
| Witness: ∫ cos(kω)/(2π(5/4−cos ω)) dω = (4/3)(1/2)^k | k = 0..4 | exact to 1e−16; k=1 gives 2/3 |

Also checked by hand: 5/4 − cos ω = 1 − 2(1/2)cos ω + (1/2)²; σ²=1 with a=1/2 gives γ(k) = (1/(3/4))(1/2)^k = (4/3)(1/2)^k.

## Statement-by-statement

- `integral_cos_succ_mul_cos (n k : ℕ)`: ∫ cos((n+1)ω)cos(kω) = π·[n+1=k]. Correct: the h=−k term of
  `integral_cos_mul_cos` cannot fire because n+1 ≥ 1 and k ≥ 0. OK.
- `specOf_inversion`: the hypothesis is `Summable |γ(h+1)|`, which is Σ_{h≥1}|γ(h)| < ∞, exactly the absolute-summability
  hypothesis of B&D Cor. 4.3.2. The conclusion ∫ specOf γ · cos(kω) = γ(k) holds for all k ∈ ℕ, so both k = 0
  (giving (1/2π)·γ(0)·2π) and k ≥ 1 (giving (1/2π)·2·γ(k)·π) are covered. The statement does not assume that γ is even or
  positive definite. That is harmless and in fact stronger, because `specOf` reads only nonnegative lags; the docstring says so. OK.
- `ar1_summable` and `arma11_summable`: these are side lemmas. The hypotheses are |a|<1, which is satisfiable. OK.
- `ar1_inversion`: ∫ σ²/(2π(1−2a cos ω+a²))·cos(kω) = σ² a^k/(1−a²), which is the causal AR(1) γ(k) (Hamilton (3.4.5) form). Verified. OK.
- `integral_cos_div_poisson`: the classical Poisson-kernel integral, with the 2π factor present. Verified numerically. OK.
- `arma11_inversion`: both conjuncts were verified (k=0, and k=n+1 for every n), so together they cover all k ≥ 0. The MA sign convention is +b,
  i.e. x_t = a x_{t−1} + ε_t + b ε_{t−1}, as in Hamilton. The numerator 1+2b cos ω+b² = |1+be^{−iω}|². OK.
- `ar1_inversion_witness`: the witness is a real process. It uses the 5th conjunct of `ar1_causal_witness` (the `Autocov` of the
  causal linear process driven by Rademacher noise on `coins ℤ`), and it ties the integral to the same `linAutocov` that
  conjunct asserts is the autocovariance. The function is not a trivial or constant one: it is (4/3)(1/2)^k, nonzero for all k. OK.

## Findings

1. **NIT (citation/scope)**: The module header cites Hamilton eq. 6.1.15 in its complex form ∫ s(ω)e^{iωk}dω = γ_k,
   but only the cosine form is stated. The sine part vanishes trivially because `specOf γ` is even in ω, but nothing in this
   file says so. `MASpectralInversion.lean` contains an explicit caveat to this effect, and this file does not.
   Suggest adding the same one-line caveat, or citing the cosine form (Hamilton 6.1.16 style).
2. **NIT (wording)**: The module title says "absolutely summable *autocovariance*", but `specOf_inversion` applies to any
   γ : ℤ → ℝ with a summable tail. It does not require positive definiteness, and the result says nothing about γ(−k) for non-even γ.
   This is accurate as stated in the bullet, but the title slightly overclaims what is being assumed.
3. **NIT (no ARMA(1,1) process witness)**: `arma11_inversion` is a purely analytic identity about the closed-form
   spectrum. Only the AR(1) case receives a process-level inversion witness. The link to an actual ARMA(1,1) process exists
   only indirectly, through `arma11_spec_witness`/`arma11_causal_witness` in other files. This does not make the statement vacuous
   (|a|<1 is satisfiable), but a b ≠ 0 witness (for example a=1/2, b=1, where ∫ s cos ω = (4/3)(3/2)(3/2) = 3, checked numerically) would match the AR(1) treatment.
4. **NIT (blueprint)**: In `thm:arma11-inversion`, the blueprint says "the spectrum s(ω)=…" without restating the ARMA(1,1)
   convention (+b) or referring back to `thm:arma11-spectrum` in the statement text. The convention appears only in `\uses`.
5. **NIT (blueprint)**: `thm:specof-inversion` lists `integral_cos_succ_mul_cos` in `\lean{}`, but the
   orthogonality fact π·1[h=k] appears only in the proof text. This is acceptable, but the statement block does not describe that lemma.
6. **NIT (citation precision)**: B&D Cor. 4.3.2 is a characterisation result (absolutely summable γ is an ACVF iff
   f ≥ 0, and then f is its spectral density). The formula ∫ e^{ihλ} f = γ(h) is part of it, so the citation is fine. The
   ARMA spectral-density formulas themselves are in B&D §4.4 (Thm 4.4.2), not §4.3, and the header could note this.

No vacuous hypotheses, wrong quantifiers, missing k-ranges, sign errors, missing 2π factors, definition mismatches or
misdescribing docstrings were found.
