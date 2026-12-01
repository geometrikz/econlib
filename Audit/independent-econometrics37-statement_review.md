# Independent statement review: MA(q) spectrum (econometrics batch 37)

Files reviewed (read only; no build run):
- `EconLean/Econometrics/TimeSeries/MASpectrum.lean`
- `EconLean/Econometrics/TimeSeries/MAAutocov.lean` (`IsWhiteNoise`, `maProc`, `maAutocov`, `ma_autocov`, `maAutocov_cutoff`, `ma1_witness`)
- `EconLean/Econometrics/TimeSeries/YuleWalker.lean` (`Autocov`)
- Blueprint `econometrics5.tex`, section `sec:ma-spectrum`

References: Hamilton (1994) §6.1, where s(ω) = (1/2π) Σ_j γ_j e^{−iωj}, the MA(q) spectrum is (σ²/2π) θ(e^{−iω}) θ(e^{iω}), and ∫_{−π}^{π} s = γ_0; Brockwell–Davis §4.3–4.4.

## Summary

No mathematical defects. Every Lean statement is correct against Hamilton and Brockwell–Davis: the 1/2π factor, the signs, the real form, the use of only |h| ≤ q under `hq`, and the ℤ/ℕ casts all check out. There are four nits about documentation and how the parts link up (N1–N4 below).

## Per-theorem verdicts

| Declaration | Verdict | Notes |
|---|---|---|
| `lagDouble` (def) | OK | D(h) = Σ_{j,k≤q} θ_j θ_k 1[k−j=h]. Casts `(k:ℤ) - j` are correct. |
| `lagDouble_natCast` | OK | Needs `hq` because the term k = j+n may fall outside range(q+1). `hq` is used, not vacuous. |
| `lagDouble_neg` | OK | D(−h) = D(h). No hypothesis needed (swap j and k). |
| `maAutocov_eq_double` | OK | γ(h) = σ² D(h) for all h ∈ ℤ. `hq` is needed: without it `maAutocov` picks up θ_{j+|h|} for j+|h| > q, but D does not. |
| `maSpec` (def) | OK (see N1) | (1/2π) Σ_{h∈[−q,q]} γ(h) cos(hω). Normalisation matches Hamilton 6.1.2. Because `maAutocov` uses `h.natAbs`, it is even by definition, and the index set is symmetric, so the cosine sum equals Σ γ(h) e^{−ihω}. The function is defined for every θ but only has a meaning under `hq`. |
| `sum_lagDouble_cos` | OK | Purely algebraic. The membership k−j ∈ [−q,q] for j,k ≤ q is correct. |
| `maSpec_eq` | OK (see N2) | (σ²/2π)[(Σθ_j cos jω)² + (Σθ_j sin jω)²]. Since θ(e^{−iω}) = Σθ_j cos jω − i Σθ_j sin jω, its squared modulus is C² + S², and for real θ this equals θ(e^{−iω})θ(e^{iω}). This is Hamilton's MA(q) formula. `hq` is assumed and needed. |
| `maSpec_nonneg` | OK | Hypotheses σ² ≥ 0 and `hq` can both be satisfied, and both are needed. Without `hq` the truncated sum can be negative, e.g. q = 1, θ = (1, 1, −M) gives γ(1) = 1 − M, which is large and negative against γ(0) = 2. |
| `integral_cos_int` | OK | ∫_{−π}^{π} cos(hω) dω = 2π·1[h=0] for h ∈ ℤ. Correct. |
| `integral_maSpec` | OK | ∫ s = γ(0). It does not assume `hq`, and it does not need it: only the h = 0 term survives, and maAutocov(0) = σ² Σ_{j≤q} θ_j², which is E[x_t²] for the truncated `maProc` whatever θ is beyond q. Dropping `hq` makes the statement strictly more general. When `hq` fails, `maSpec` is not a true spectrum, but the identity still holds. |
| `ma1_spec_witness` | OK (see N3) | θ = (1, b, 0, …), q = 1, σ² = 1. Then (1 + b cos ω)² + (b sin ω)² = 1 + b² + 2b cos ω, divided by 2π. The integral is 1 + b². The claim holds for every b ∈ ℝ, and for b ≠ 0 the spectrum depends on ω, so the example is non-trivial. |
| Blueprint `sec:ma-spectrum` | NIT (see N4) | The `\lean{}` and `\uses{}` targets exist (`def:ma-process`, `thm:ma1-witness`). The content matches the Lean. |

## Nits

**N1. `maSpec` is a formula in θ, not the spectrum of a process.** The theorems never mention a process; `maSpec` is defined through `maAutocov`. The link to a real process comes only from `ma_autocov` in MAAutocov.lean: under `IsWhiteNoise` and `hq`, `Autocov μ (maProc θ q ε) (maAutocov σ² θ q)`. That is a fair justification, since a spectrum depends only on γ. But no theorem packages it, for example: if `Autocov μ x γ` then s_x = maSpec. The truncation to |h| ≤ q is justified by `maAutocov_cutoff`, which requires `hq`. The file never proves that `maSpec` equals the full series Σ_{h∈ℤ}, even though that is a one-line consequence of `maAutocov_cutoff`. The module docstring states the truncated definition directly. It does not say that the truncation is exact only under `hq`, or that without `hq` `maSpec` is not a spectrum of anything.

**N2. No complex form is stated in Lean.** The docstring of `maSpec_eq` and the blueprint both say "|θ(e^{−iω})|²" and "θ(e^{−iω})θ(e^{iω})", but the Lean statement is only the real form C² + S². The identification is standard and correct, yet nothing in Lean checks it (no `Complex.normSq`/`Complex.exp` statement). The module docstring also says "(1/2π) Σ γ(h) e^{−ihω}". That equality follows from γ being even and is likewise not formalised.

**N3. The witness's link to a process is only cited.** The module docstring says "with Rademacher noise this is the spectrum of an actual stationary process (`ma1_witness`)". However, `ma1_spec_witness` only uses `(ma1_witness b).2.2.1`, the value γ(0) = 1 + b², and its statement does not contain the `Autocov` conjunct. The link holds because `ma1_witness` exists with the same θ and q, but the spectrum witness itself does not state it. This is acceptable; it could be strengthened by adding the `Autocov` conjunct.

**N4. Blueprint hypotheses are implicit.** In `thm:ma-spectrum`, the condition θ_j = 0 for j > q is stated in `lem:ma-autocov-double` but not repeated in the theorem. The theorem also calls s "the spectrum" without naming the process. `thm:ma-spectrum-integral` does not say that it holds without the support condition. Also, the Hamilton equation numbers in the Lean header (6.1.2 / 6.1.11–6.1.15) were not checked against the book; the formulas themselves are correct.

## Other checks (no issue)
- Normalisation: the 1/(2π) factor in `maSpec` is in the same place as σ²/(2π) in `maSpec_eq`, and the two agree.
- Sign convention: cos is even, so e^{−iωj} and e^{+iωj} give the same result. The sin term enters squared.
- Casts: `cos (h * ω)` with h : ℤ → ℝ, and `cos (j * ω)` with j : ℕ → ℝ. `((k:ℤ) − j : ℤ)` avoids ℕ truncated subtraction, which is correct.
- Hypotheses are consistent: `hq` holds for any finitely supported θ, as shown in the witness. `IsWhiteNoise` forces σ² = E[ε_t²] ≥ 0, so `hσ` in `maSpec_nonneg` matches genuine white noise.
- θ₀ is not normalised to 1. This is documented in MAAutocov.lean and makes the statement more general than Hamilton's, which is harmless.
- `Autocov` and `IsWhiteNoise` do not require μ to be a probability measure, so "autocovariance" means an uncentred second moment. This is documented in MAAutocov.lean and does not affect these statements.
