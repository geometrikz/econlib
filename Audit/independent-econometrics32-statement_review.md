# Independent statement review: `MAAutocov.lean` (sec:ma-autocov)

Files reviewed: `EconLean/Econometrics/TimeSeries/MAAutocov.lean`, `YuleWalker.lean` (`Autocov`),
`WhiteNoise.lean`, blueprint `econometrics5.tex` §`sec:ma-autocov` (plus the labels it `\uses`:
`def:yule-walker` in econometrics6.tex, `def:white-noise` in econometrics7.tex; both exist).
References: Hamilton (1994) §3.3 eq. 3.3.12–3.3.13; Brockwell–Davis §3.3.

**Overall: no DEFECTs. A few NITs.** Each statement matches the textbook result once the conventions below are taken into account.

## Definitions

| Item | Verdict | Notes |
|---|---|---|
| `IsWhiteNoise μ ε σ2` | OK (NIT) | L², ∫ε_t = 0, ∫ε_sε_t = σ²·[s=t]. This is the standard definition, and it is not vacuous (the Rademacher witness satisfies it). σ² ≥ 0 is not assumed, but it follows when μ ≠ 0. NIT: μ is not required to be a probability measure, or even finite, so "mean zero" and E[·] only mean "expectation" when μ is a probability measure. `ma_mean` assumes `IsFiniteMeasure`; the definition itself takes ∫ε_t of a function that may not be integrable when μ is infinite. Nothing is unsound, but the docstring's "mean-zero" is in the probabilistic sense only for a probability μ. |
| `maProc θ q ε t` | OK | Σ_{j=0}^{q} θ_j ε_{t−j}, with ℕ→ℤ casting correct. θ₀ is not normalised. The module docstring says so, and the textbook θ₀=1 is a special case, so this generalises Hamilton (it is also B–D's ψ form). |
| `maAutocov σ2 θ q h` | OK | σ² Σ_{j=0}^{q} θ_j θ_{j+|h|}. With θ₀=1 this is Hamilton 3.3.12 (γ_j = σ²(θ_j + θ_{j+1}θ_1 + … + θ_qθ_{q−j})), given θ_k = 0 for k>q. The index is correct: the partner is j+|h|, not j−|h|. The sum is even in h by construction. |
| `Autocov μ x γ` (YuleWalker) | OK | ∀ t s, ∫ x_t x_s = γ(t−s). This is an uncentred second moment that equals the autocovariance when the mean is zero, which `ma_mean` gives for finite μ. |

## Theorems

| Theorem | Verdict | Notes |
|---|---|---|
| `integrable_noise_mul`, `integrable_noise` | OK | Hölder; finite measure for the L¹ inclusion. |
| `ma_mean` | OK | E[x_t]=0 under `IsFiniteMeasure`, which is the needed and correct hypothesis. |
| `ma_integral_mul` | OK | E[x_t x_s] = Σ_i Σ_k θ_iθ_k σ²[t−i = s−k]. This is the correct general expansion. No hypothesis on θ is needed and none is imposed. |
| `double_sum_collapse` | OK | For s = t+n the indicator selects k=i+n. The hypothesis θ_j=0 for j>q handles i+n>q. It is correct and non-vacuous (the hypothesis holds for any truncated θ). |
| `ma_autocov` | OK (NIT) | Under θ_j = 0 for j>q, `Autocov μ (maProc θ q ε) (maAutocov σ2 θ q)`. The quantifiers are right (∀ t s), as is the sign/argument t−s with |h|. `hq` is needed for the closed form because `maAutocov` reads θ beyond q. It loses no generality, since `maProc` ignores those θ's anyway. NIT: the module docstring says "since the mean is zero these are covariances", but `ma_autocov` does not assume `IsFiniteMeasure`. The mean-zero claim (`ma_mean`) needs it, so the "covariance" reading needs a finite (probability) μ. The Lean statement itself is fine. |
| `maAutocov_zero` | OK | γ(0) = σ² Σ_{j≤q} θ_j², which is Hamilton 3.3.12 with j=0 (σ²(1+θ₁²+…+θ_q²) when θ₀=1). |
| `maAutocov_cutoff` | OK | γ(h)=0 for (q:ℤ) < |h|. This is the correct strict inequality: γ(±q) = σ²θ₀θ_q, which need not be 0, and the lemma rightly does not claim it is 0 (Hamilton 3.3.13). NIT (completeness, not a defect): nothing states that γ(q) = σ²θ₀θ_q ≠ 0 when θ₀θ_q ≠ 0, i.e. that the cutoff is sharp. |
| `ma1_witness` | OK | θ = (1, b, 0, …) and q=1 give x_t = ε_t + b ε_{t−1} with Rademacher noise on the probability space `coins ℤ` (σ²=1). It proves IsWhiteNoise (so the hypotheses are satisfiable), Autocov with maAutocov, γ(0)=1+b², γ(1)=γ(−1)=b, and γ(h)=0 for |h|≥2. This matches Hamilton's MA(1) (γ₀=(1+θ²)σ², γ₁=θσ²). b is arbitrary, so the witness is not degenerate (b=0 is allowed but not forced). The values are checked against the definition directly. They are not just restated: the `maAutocov` equalities are about the defined function, and `Autocov` ties that function to the actual process. |

## Blueprint vs Lean

- `def:ma-process`: matches `IsWhiteNoise`, `maProc` and `maAutocov`. NIT: the blueprint does not say that θ₀ is unnormalised, or that the base measure should be a probability measure.
- `lem:ma-expansion`: "E[x_t]=0" needs a finite measure in Lean (`ma_mean`). The blueprint implicitly assumes a probability space, so this is fine. The other claims match `ma_integral_mul` and `double_sum_collapse` exactly.
- `thm:ma-autocov`: matches `ma_autocov`, `maAutocov_zero` and `maAutocov_cutoff`. It correctly states the θ_j=0 (j>q) hypothesis and the strict |h|>q.
- `thm:ma1-witness`: matches `ma1_witness`. Its `\uses{def:white-noise}` refers to the Rademacher definition in econometrics7.tex, which exists.
- NIT (naming): `Econ.TimeSeries.MA.IsWhiteNoise` is a general predicate, and `WhiteNoise.lean` holds only the Rademacher construction. There is no clash, but the blueprint labels `def:white-noise` (Rademacher) and `def:ma-process` (the general white-noise predicate) could confuse a reader.

## Summary
- DEFECTs: none.
- NITs: (1) `IsWhiteNoise`, and the "covariance/mean-zero" wording around `ma_autocov`, are only probabilistically meaningful for a finite/probability μ, and `ma_autocov` does not assume one (harmless, because it is about uncentred moments). (2) There is no sharpness statement γ(q)=σ²θ₀θ_q. (3) The blueprint does not mention θ₀ being unnormalised. (4) Minor label/naming ambiguity between the general white-noise predicate and `def:white-noise` (Rademacher).
