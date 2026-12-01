# Independent statement review: econometrics38 (MA spectral inversion, lag-2 PACF)

Files reviewed (read-only, no build):
- `EconLean/Econometrics/TimeSeries/MASpectralInversion.lean`
- `EconLean/Econometrics/TimeSeries/PACF.lean`
- Definitions from `MASpectrum.lean`, `MAAutocov.lean`, `Autocorrelation.lean`,
  `ARYuleWalkerCausal.lean`, `LinearProcessAutocov.lean`, `YuleWalker.lean` (`IsAR`), `ARMA.lean` (`lagPoly`)
- Blueprint `sec:ma-spectral-inversion` and `sec:pacf2` in `blueprint/src/chapters/econometrics5.tex`

**Overall: no DEFECTs. Every theorem states the correct textbook result with the correct
normalisation and index convention. There are five NITs, all about docstrings, the blueprint
or redundant hypotheses.**

## Conventions checked

- `maAutocov σ² θ q h = σ² Σ_{j≤q} θⱼ θ_{j+|h|}`. This is Hamilton (3.3.12). `h.natAbs` makes it even in `h`.
- `maSpec σ² θ q ω = (1/2π) Σ_{|h|≤q} γ(h) cos(hω)`. This is Hamilton (6.1.2) for even `γ`.
  With this `1/2π` normalisation the inversion is `γ_k = ∫_{−π}^{π} s(ω) e^{iωk} dω`
  (Hamilton 6.1.15), with no further factor. The Lean result matches it.
- `acf γ h = γ h / γ 0`. `pacf2 γ = (ρ(2) − ρ(1)²)/(1 − ρ(1)²)`. This is Hamilton §4.8 /
  Brockwell–Davis §3.4 at m = 2 (Cramer's rule on the 2×2 Yule–Walker system).
- AR index convention: `IsAR φ` is `x_t = Σ_{j : Fin (p+1)} φ_j x_{t−1−j} + ε_t`, and `lagPoly φ z = 1 − Σ φ_j z^{j+1}`.
  So `φ 0 = φ₁` is the lag-1 coefficient and `φ 1 = φ₂` is the lag-2 coefficient.
  - `ar2φ = ![5/6, −1/6]` gives lag polynomial `1 − (5/6)z + (1/6)z² = (1 − z/2)(1 − z/3)`.
  - In `ar2_causal_pacf2`, `e1` at h = 1 unfolds to `ρ1 = φ 0·ρ0 + φ 1·ρ(−1)`,
    and `e2` at h = 2 unfolds to `ρ2 = φ 0·ρ1 + φ 1·ρ0`.
  - These are the AR(2) Yule–Walker equations with `φ₁ = φ 0` and `φ₂ = φ 1`. The conclusion `= φ 1` is `φ₂`. **Consistent.**

## MASpectralInversion.lean

| Theorem | Verdict | Notes |
|---|---|---|
| `integral_cos_mul_cos` | OK | `∫ cos(hω)cos(kω) = π([h=k] + [h=−k])` for h, k ∈ ℤ. This is correct in every case, including h = k = 0, where it gives 2π. The ℤ→ℝ casts are correct. |
| `maSpec_inversion` | OK (NIT on docstring) | `∫ s(ω) cos(kω) dω = γ(k)` for all k ∈ ℤ, under `θⱼ = 0` for j > q. The normalisation is right: the factor is (1/2π)·π·(γ(k) + γ(−k)) = γ(k). The hypothesis `hq` is needed: without it, `maAutocov … k` for \|k\| > q can be nonzero while `maSpec` sums only \|h\| ≤ q. It is easy to satisfy, so it is not vacuous. **NIT 1:** the module header says "Since s is even, this is ∫ s(ω) e^{iωk} dω = γ(k)". That complex form, and the vanishing sine part ∫ s(ω) sin(kω) dω = 0 behind it, are not stated in Lean. The step is trivial (s is even and sin is odd), but the claim is not backed. As with the other MASpectrum results, this is a statement about the formula `maSpec`; the link to the process is `ma_autocov`, which MASpectrum.lean documents. |
| `ma1_inversion_witness` | OK | MA(1) with θ = (1, b), σ² = 1: the integrals give `γ(1) = b` and `γ(2) = 0`. These are the right values. The witness is not trivial: it exercises both branches of the proof, \|k\| ≤ q and \|k\| > q (cutoff), for every b. Through `ma1_witness`, the same `maAutocov` is the autocovariance of an actual Rademacher-driven process. |

## PACF.lean

| Theorem | Verdict | Notes |
|---|---|---|
| `pacf2` (def) | OK | Matches α₂ = (ρ₂ − ρ₁²)/(1 − ρ₁²). Lean's x/0 = 0 means `pacf2` returns 0 in the degenerate cases γ(0) = 0 or ρ₁² = 1. Every theorem that depends on a nondegenerate value either assumes `ρ₁² ≠ 1` or proves it. |
| `pacf2_of_yw` | OK | The algebra is ρ₂ − ρ₁² = φ₁ρ₁ + φ₂ − ρ₁² = ρ₁²(1 − φ₂) + φ₂ − ρ₁² = φ₂(1 − ρ₁²), which is correct. `hne` is necessary for a purely algebraic statement. It is satisfiable, for example ρ₁ = 5/7 in the witness. It is not always true for arbitrary γ: ρ₁ = 1 is allowed by the equations when φ₁ + φ₂ = 1. So it is neither vacuous nor redundant here. |
| `ar2_causal_pacf2` | OK (NIT 2) | Causal AR(2) (`p := 1`, `Fin 2`), bounded white noise, σ² > 0: α₂ = `φ 1` = φ₂. The index convention is consistent (see above). σ² > 0 is used correctly to get γ(0) ≥ σ² > 0, so ρ(0) = 1. **NIT 2:** `hne : ρ(1)² ≠ 1` is redundant under the other hypotheses. For a causal AR with σ² > 0, the one-step prediction variance γ₀(1 − ρ₁²) ≥ σ² > 0, so ρ₁² < 1 always. The hypothesis is therefore not vacuous; it always holds. It could be derived, for example from `yule_walker_zero` and `acf_abs_le_one` plus a strictness argument. The docstring is honest ("given ρ(1)² ≠ 1"). The blueprint is not: it says "In particular this holds for the causal AR(2) with bounded white noise, σ² > 0", without the extra hypothesis that the Lean statement carries (see NIT 5). |
| `ar1_pacf2` | OK (NIT 3) | For `linAutocov σ² (a^j)` with \|a\| < 1, α₂ = 0. This is correct: ρ₂ = a² = ρ₁², so the numerator is 0. **NIT 3:** (a) `hσ : σ² ≠ 0` is redundant. If σ² = 0 then γ ≡ 0, ρ ≡ 0 under Lean division, and `pacf2 = 0/1 = 0`. (b) The docstring's "(the AR(1) PACF cuts off after lag 1)" overclaims. Only α₂ = 0 is proved, not α_m = 0 for m ≥ 3. The file header's Scope paragraph does say lag 2 only. (c) The statement is about the formula `linAutocov` with `ψ = aʲ`, not `psiW`. This is documented in Autocorrelation.lean. |
| `ma1_pacf2` | OK (NIT 4) | MA(1), θ₀ = 1, θ₁ = b, σ² = 1: α₂ = −b²/(1 + b² + b⁴). This matches Brockwell–Davis (3.4.x) and Hamilton: ρ₁ = b/(1 + b²) and ρ₂ = 0 give −ρ₁²/(1 − ρ₁²) = −b²/((1 + b²)² − b²). The sign and powers are correct. **NIT 4:** (a) The header and blueprint say "nonzero for b ≠ 0", but no Lean lemma states it. It is immediate, but not formalised. (b) The statement is only for σ² = 1. The ACF does not depend on σ² ≠ 0, so nothing is lost mathematically. |
| `ar2_pacf2_witness` | OK (nit) | φ = (5/6, −1/6), ρ₁ = 5/7, ρ₂ = 3/7. Then (3/7 − 25/49)/(24/49) = −4/24 = −1/6. This is correct, and ρ₁ = φ₁/(1 − φ₂) = (5/6)/(7/6) checks. The witness is not trivial (φ₂ ≠ 0, ρ₁ ≠ 0). Minor: the docstring says "both from the general theorem and from the explicit ρ…", but this theorem uses only the explicit values. The general route is the separate `ar2_pacf2_witness_general`. |
| `ar2_pacf2_witness_general` | OK | This instantiates `ar2_causal_pacf2` with real Rademacher white noise (σ² = 1 > 0, \|ε\| ≤ 1), the proved root condition `ar2_lagPoly_roots` (roots 2 and 3), and `hne` discharged from ρ₁ = 5/7. So every hypothesis of the main theorem is shown to be jointly satisfiable. The ρ₁ value comes from the same Yule–Walker machinery, but it is still a valid non-vacuity witness. |

## Blueprint (`sec:ma-spectral-inversion`, `sec:pacf2`)

- `thm:ma-spectral-inversion` and `thm:ma1-inversion-witness`: these faithfully reflect the Lean.
  The proof sketch is right: product-to-sum, then (1/2π)·π(γ(k) + γ(−k)), then cutoff.
- `thm:pacf2-yw`: **NIT 5.** "In particular this holds for the causal AR(2) …" leaves out that
  `ar2_causal_pacf2` additionally assumes `ρ(1)² ≠ 1`. This is mathematically true but not what Lean proves; see NIT 2.
  Also, `\uses{thm:acf-bound}` is listed, but `acf_abs_le_one` is not used by these proofs.
- `thm:pacf2-ar1-ma1`: "nonzero for b ≠ 0" is not formalised (NIT 4a). The rest is accurate.
- `thm:ar2-pacf2-witness`: accurate.

## Specific questions from the brief

- *Is `acf(1)² ≠ 1` always satisfiable or always true?*
  - In `pacf2_of_yw` (arbitrary γ) it is a genuine, satisfiable hypothesis. It is not automatic.
  - In `ar2_causal_pacf2` it is always true given causality and σ² > 0, so it is redundant but harmless (NIT 2).
  - It is never contradictory: the witness discharges it.
- *Wrong normalisation?* No. The 1/(2π) in `maSpec` and the inversion with no prefactor match Hamilton §6.1.
- *Trivial witnesses?* No. The MA(1) witness covers both branches for every b. The AR(2) witness has nonzero φ₂ and ρ₁.
- *Off-by-one, sign, ℤ/ℕ casts?* None found. `h.natAbs` evenness, `(k : ℤ)` casts in cos, and the lag shift `h − 1 − j` in the Yule–Walker recursion are all correct.
- *PACF index convention (φ 0 = φ₁, φ 1 = φ₂)?* Consistent across `IsAR`, `lagPoly`, `ar2φ`, `ar_causal_acf_rec` and the conclusion `= φ 1`.
