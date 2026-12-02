# Independent statement review: `PACFGeneral.lean`

File: `EconLean/Econometrics/TimeSeries/PACFGeneral.lean`
Blueprint: `blueprint/src/chapters/econometrics5.tex`, section "The partial autocorrelation function of any order" (`sec:pacf-general`)
References: Hamilton (1994) §4.8, eq. 4.8.6; Brockwell and Davis (1991) §3.4, Def. 3.4.2, §5.1–5.2.
Scope: statements, definitions, docstrings and blueprint text only. Proofs were not checked.

## Verdict

**No DEFECTs found.** The definitions and theorem statements match the textbook objects. The indexing is consistent: Lean index `m` is lag `m+1`, and the coefficient vector `Fin (p+1)` holds `p+1` lags. The numbers check out. All findings below are NITs.

## Definitions

| Item | Check | Result |
|---|---|---|
| `pacf γ m` | `((toeplitz (p:=m) γ)⁻¹ *ᵥ (i ↦ γ(i+1))) (Fin.last m)`. The matrix is `Γ_{m+1} = [γ(i−j)]_{i,j=0..m}`, the right-hand side is `(γ(1),…,γ(m+1))`, and the result is the last entry. This is Hamilton 4.8.6 (`α_{m+1}^{(m+1)}`) and B&D `φ_{hh}` with `h = m+1`. | OK |
| Singular case | Mathlib's `Matrix.inv` gives 0 for a singular matrix, so `pacf = 0` there. The module docstring and the blueprint both say this. Every theorem that uses the value either assumes invertibility or derives it. | OK |
| `padCoef` | Zero-extends `φ : Fin (p+1)` to `ℕ`. | OK |
| Dependencies | `toeplitz` is `γ(i−j)` (YuleWalker.lean:106). `acf γ h = γ h/γ 0`. `pacf2 = (ρ2−ρ1²)/(1−ρ1²)`. `dl21 = ρ1(1−α2)`. `lagPoly φ z = 1 − Σ φ_j z^{j+1}`. `linAutocov σ² ψ h = σ² Σ ψ_j ψ_{j+|h|}` is even by construction. `ar2φ = ![5/6, −1/6]`. | OK |

## Theorems

- **`pacf_of_solution`**: if `det Γ_{m+1}` is a unit and `Γ a = (γ(1..m+1))`, then `pacf γ m = a_last`. This is the correct characterisation. It needs no evenness hypothesis, because `toeplitz` uses `γ(i−j)` directly. OK.
- **`pacf_zero`**: `γ(0) ≠ 0 → pacf γ 0 = acf γ 1`, which is lag 1, `α(1) = ρ(1)` (B&D 3.4.2). The hypothesis is exactly the condition for `Γ_1` to be invertible. OK.
- **`pacf_one`**: `γ(−1) = γ(1)`, `γ(0) ≠ 0` and `ρ(1)² ≠ 1` give `pacf γ 1 = pacf2 γ`. Here `det Γ_2 = γ0²(1−ρ1²)`, so the hypotheses are exactly the conditions for invertibility. The evenness hypothesis is needed. Numerically, with a non-even γ (γ0=2, γ1=0.5, γ(−1)=0.9, γ2=0.3) the Toeplitz solve gives 0.0986 while `pacf2` gives 0.0933. OK.
- **`ar_causal_pacf`**: the hypotheses are the root condition (causality), white noise with variance `σ²`, `σ² > 0`, bounded noise on a finite measure, and `p ≤ m`. The conclusion is `pacf (linAutocov σ² ψ) m = if m = p then φ_last else 0`. With `p+1` coefficients, this is Hamilton's result in his own indexing: `α_k = 0` for `k > p+1` and `α_{p+1} = φ_{p+1}`. B&D §3.4 states the same. The hypotheses can be satisfied, as the Rademacher witness shows. `hσ` is needed for positive definiteness. The case p = 0 (AR(1)) gives `α_1 = φ_1`, which is correct. OK.
- **`ar2_pacf_witness`**: proves `IsAR ar2φ x ε` and `Autocov μ x γ` for the actual Rademacher-driven linear process, together with `pacf γ 0 = 5/7`, `pacf γ 1 = −1/6` and `∀ m ≥ 2, pacf γ m = 0` (lags ≥ 3). The witness is tied to a real process and is not trivial. OK.

## Numerical verification (numpy)

ψ weights for φ = (5/6, −1/6), truncated at 400 terms, σ² = 1:

- γ(0) = 2.1. This agrees with the closed form (1−φ2)/((1+φ2)((1−φ2)²−φ1²)) = 63/30. ρ(1) = 0.714286 = 5/7 and ρ(2) = 0.428571 = 3/7.
- Toeplitz solves of `Γ_{m+1} a = (γ(1..m+1))`, last entry:
  - m=0 (lag 1): 0.7142857 = 5/7
  - m=1 (lag 2): −0.1666667 = −1/6
  - m=2..7 (lags 3..8): |a_last| < 1e-15, so 0
  - The minimum eigenvalue of every Γ is at least 0.266, so every Γ is positive definite, which agrees with `toeplitz_posDef`.
- `pacf_one` against `pacf2`: on 5 random even γ, the 2×2 solve `(a1, a2)` equals `(dl21, pacf2)` to machine precision.

The claimed α1 = 5/7, α2 = −1/6 and αm = 0 for m ≥ 3 are confirmed.

## Blueprint

- Every `\uses` label in the section exists in `econometrics5.tex`: `def:pacf`, `thm:pacf2-yw`, `def:pacf3`, `thm:pacf-solution`, `thm:ar-causal-yule-walker`, `thm:ar-causal-pacf`, `thm:ar2-acf-witness`. `def:pacf3` is used because it carries `dl21`, and `thm:pacf2-yw` carries `pacf2`.
- The text of each definition and theorem matches the Lean statement, including the lag indexing.

## Findings

1. **NIT: "AR(p)" names a process with p+1 lags.** The module docstring (bullet for `ar_causal_pacf`), the blueprint title "PACF cutoff for a causal AR($p$)" and the `ar_causal_pacf` naming all call the process AR(p), but its coefficients are `φ_1..φ_{p+1}`. YuleWalker.lean calls the same object "AR(p+1)". The coefficients are listed explicitly, so the mathematics cannot be misread, but the name contradicts textbook usage and the sibling files. Suggestion: write "AR(p+1)", or "AR with p+1 lags".
2. **NIT: theorem names use the Lean index, not the lag.** `pacf_zero` is about lag 1 and `pacf_one` about lag 2. The docstrings ("Lag 1", "Lag 2") make this clear.
3. **NIT: blueprint dependency graph is incomplete.** `thm:ar-causal-pacf` does not list `thm:toeplitz-pd` in `\uses`, although its proof relies on it (that label is in econometrics7.tex and holds `toeplitz_posDef`). The proof cites B&D §5.1 instead. `def:pacf` also does not list `def:yule-walker` (econometrics6.tex), which defines `toeplitz`.
4. **NIT: bounded noise is stronger than the textbook.** `ar_causal_pacf` assumes `|ε_t| ≤ K` and a finite measure, which B&D do not require. The conclusion depends only on `ψ` (and `σ² > 0` through invertibility), and bounded white noise of any variance `σ² > 0` exists, so no generality is lost in the statement as stated. The restriction is a weaker presentation, not an error.
5. **NIT: `ar_causal_pacf` is stated for the formula `linAutocov σ² ψ`.** The conclusion is about this function and does not include `Autocov μ x γ` for the process. The link to the process comes from `ar_causal_yule_walker` (and is restated in the witness). A reader of this theorem alone has to know that.
6. **NIT: the witness drops the mean-zero conjunct.** `Autocov` holds uncentred second moments, and these equal Hamilton's γ only for a mean-zero process. `ar2_acf_witness` proves mean zero, but `ar2_pacf_witness` discards it (`obtain ⟨hAR, -, …⟩`). Keeping it would make the witness self-contained. The blueprint witness also says "has autocovariance γ" without saying which γ it means (`linAutocov 1 ψ`).
7. **NIT: the docstring of `pacf` says "the partial autocorrelation at lag m+1" without a caveat.** It does not repeat the singular-matrix caveat. The module docstring does state it, and so does the blueprint.

No vacuous hypotheses, off-by-one errors, wrong formulas, or trivial witnesses were found.
