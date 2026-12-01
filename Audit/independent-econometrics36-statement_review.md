# Independent statement review: `Econometrics/TimeSeries/Autocorrelation.lean` (blueprint `sec:acf`)

Reviewer: adversarial, context-isolated. I read the source only. I did not edit anything and did not run `lake build`.
I checked against Hamilton (1994) §3.1, §3.4 and §3.5.

Definitions used (I checked each one):
- `Autocov μ x γ := ∀ t s, ∫ x_t x_s dμ = γ(t − s)`. This is an **uncentred** second moment.
- `IsAR φ x ε := x_t = Σ_{j<p+1} φ_j x_{t−1−j} + ε_t`.
- `linAutocov σ² ψ h := σ² Σ_j ψ_j ψ_{j+|h|}`.
- `lagPoly φ z := 1 − Σ_j φ_j z^{j+1}`.
- `acf γ h := γ h / γ 0`. In Lean, division by zero gives 0.

## Verdicts

| Declaration | Verdict |
|---|---|
| `autocov_abs_le` | OK |
| `acf` (def) | OK (NIT on semantics) |
| `acf_abs_le_one` | OK |
| `acf_zero` | OK |
| `acf_neg` | OK |
| `linAutocov_zero_ge` | OK (NIT on docstring wording) |
| `ar1_acf` | OK (NIT on scope) |
| `arma11_acf_succ` | OK |
| `ar2φ` (def) | OK |
| `ar2_lagPoly_roots` | OK (NIT on docstring) |
| `ar2_acf_witness` | OK (NIT on the word "stationary") |
| Module header and blueprint `sec:acf` | NIT (no general AR(2) acf theorem, uncentred γ not flagged) |

**No DEFECTs found.**

## Details

### `autocov_abs_le`
The proof uses `0 ≤ ∫(x_h + c x_0)²` for `c = ±1`. It expands the integral by linearity, and that needs integrability of
`x_h x_h`, `x_h x_0` and `x_0 x_0`. These come from `hxx`, which asks for this for all `t, s`, slightly more than needed.
`hγ` then turns these into `2γ(0) ± 2γ(h) ≥ 0`.

What the theorem does **not** need:
- measurability;
- a finite or probability measure;
- mean zero.

`integral_nonneg` holds for any integrand. The hypotheses are honest, not vacuous, and not contradictory.

The integrability hypothesis is genuinely needed. Without it, the Bochner convention (a non-integrable function integrates
to 0) could make `γ(0) = 0` while `∫ x_1 x_0 ≠ 0`. Matches Hamilton §3.1 (Cauchy–Schwarz). OK.

### `acf`
- **Degenerate case.** When `γ 0 = 0`, `acf γ h = 0` for every `h`, including `h = 0`. Every theorem handles this
  correctly:
  - `acf_zero` assumes `γ 0 ≠ 0`.
  - `acf_abs_le_one` treats `γ 0 = 0` as a separate case, where the bound `0 ≤ 1` is trivial.
  - Nothing claims `ρ(0) = 1` without that hypothesis.
- **NIT (uncentred moments).** `Autocov` uses the uncentred second moment, so `acf` is `E[x_h x_0]/E[x_0²]`. This is
  Hamilton's `ρ_j` only for mean-zero processes. The module and the blueprint call it "the autocorrelation function"
  without saying so. `YuleWalker.lean` does note it in its header. The two coincide for every process that appears in
  the file.

### `acf_abs_le_one`, `acf_zero`, `acf_neg`
All three are correct.
- `acf_neg` needs only `Autocov` (through `autocov_neg`) and no integrability. It uses `γ(−h) = γ(h)`, which follows
  from `∫x_0 x_h = ∫x_h x_0`. OK.

### `linAutocov_zero_ge`
`σ²ψ₀² ≤ σ² Σψ_j²` holds when `σ² ≥ 0` and `Σ|ψ_j| < ∞`, because absolute summability implies square summability.
The statement is correct.

**NIT:** the statement is about the formula `linAutocov`, not about a process. The header says "for a linear process"; that
link comes only through `linProc_autocov` elsewhere.

### `ar1_acf`
`ar1_linAutocov` gives `γ(h) = σ² a^{|h|}/(1−a²)`, so `ρ(h) = a^{|h|}`. This is Hamilton's `φ^j`. The hypotheses
`σ² ≠ 0` and `|a| < 1` are needed and consistent. OK.

**NIT:** like the item above, the theorem is about the ψ-formula `ψ_j = a^j`, not about an `IsAR` process. The process link
is in other files.

### `arma11_acf_succ`
The convention is `x_t = a x_{t−1} + ε_t + b ε_{t−1}`, with `ψ₀ = 1` and `ψ_j = a^{j−1}(a+b)`. This is Hamilton's
`φ = a`, `θ = b` with the same signs.
- At `n = 0`: `ρ₁ = (a+b)(1+ab)/(1+2ab+b²)`. This matches Hamilton (3.5.x):
  `ρ₁ = (1+φθ)(φ+θ)/(1+θ²+2φθ)`.
- For `n ≥ 1`: `ρ_{n+1} = aⁿ ρ₁`, which matches Hamilton's `ρ_j = φ ρ_{j−1}` for `j ≥ 2`.
- The denominator is nonzero because `1+2ab+b² = (1−a²)+(a+b)² > 0`.

No off-by-one: `γ(n+1)` carries `aⁿ`, which is correct. The lemma covers only positive lags; lag 0 and negative lags follow
from `acf_zero` and the `natAbs` in `linAutocov`. OK.

### `ar2φ`, `ar2_lagPoly_roots`
- `ar2φ = (5/6, −1/6)`, which under `IsAR` means `x_t = (5/6)x_{t−1} − (1/6)x_{t−2} + ε_t`. Matches the description.
- With `p := 1`, `lagPoly` is `1 − (5/6)z + (1/6)z² = (1 − z/2)(1 − z/3)`, with roots 2 and 3. Both lie outside the unit
  circle. The step `6·lagPoly = z² − 5z + 6 = (z−2)(z−3)` checks out.
- The root condition matches the hypothesis form that `ar_causal_yule_walker` and `summable_psiW_ar_of_roots` expect.

**NIT:** the docstring says the polynomial "has roots 2 and 3". The theorem proves only that every root has `‖z‖ > 1`;
the proof shows the roots are contained in {2, 3}, but the statement does not record existence. This is harmless.

### `ar2_acf_witness`
Checking the numbers:
- Hamilton's `ρ₁ = φ₁/(1−φ₂) = (5/6)/(7/6) = 5/7`.
- `ρ₂ = φ₁ρ₁ + φ₂ = 25/42 − 7/42 = 18/42 = 3/7`.

Both are correct. For a cross-check, the closed form `γ₀ = σ²(1−φ₂)/[(1+φ₂)((1−φ₂)² − φ₁²)] = (7/6)/((5/6)(24/36)) = 2.1`
is ≥ 1, which agrees with the `1 ≤ γ 0` conjunct. That conjunct follows from `σ²ψ₀² ≤ γ(0)` with `ψ₀ = 1`
(`psiW_delta0_zero`).

The proof steps are correct:
- The Yule–Walker equation at `h = 1` reads `γ₁ = φ₀γ₀ + φ₁γ₋₁`.
- At `h = 2` it reads `γ₂ = φ₀γ₁ + φ₁γ₀`.
- The step `γ₋₁ = γ₁` follows from `natAbs`.

The conjuncts are nontrivial and tied to a concrete process on `coins ℤ` with `σ² = 1`. The process satisfies `IsAR` and
`Autocov` for `linAutocov 1 ψ`.

**NIT:** the docstring and blueprint say "stationary". The statement establishes only `Autocov`, which is second-moment
stationarity of uncentred moments. Mean zero is true for this process but is neither stated nor exported here, and the
innovation conjunct of `ar_causal_yule_walker` is discarded. This is acceptable for a non-vacuity witness.

### Header and blueprint claims
**NIT:** the header cites Hamilton §3.4, the general AR(2) formulas `ρ₁ = φ₁/(1−φ₂)` and `ρ_j = φ₁ρ_{j−1} + φ₂ρ_{j−2}`,
as sources. However:
- The Lean proves no general AR(2) or AR(p) acf theorem, only the single numeric instance.
- The blueprint does not claim the general formula, so nothing is mis-tagged.

Adding the general AR(p) result would be easy: divide `yule_walker` by `γ(0)` to get
`ρ(h) = Σ φ_j ρ(h−1−j)`. It would make the §3.4 citation fully backed.

Apart from the NITs above, every blueprint statement in `thm:acf-bound`, `thm:acf-ar1-arma11` and
`thm:ar2-acf-witness` is backed by the Lean, with matching hypotheses (`σ² ≠ 0`, `|a| < 1`, `γ(0) ≠ 0` for
`ρ(0) = 1`, integrable products).
