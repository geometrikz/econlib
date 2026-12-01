# Review: Werning's as-if result with positive liquidity (Bridges/Representative/WerningLiquidity) and the markup-network link (Bridges/Networks/MarkupNetworkLink), batch B14

Disposition: three context-isolated adversarial rounds. Round 1 (FAIL): `IsEulerEq` was unsatisfiable (positive consumption and the borrowing limit were required at every real wealth level, which contradict each other at very negative wealth), so the Werning theorems were vacuous; the algebra itself re-derived correctly. Fixed by restricting the borrowing-limit, Euler and slack conditions to the feasible domain `-φ t < a + Y t * s e` and adding the non-vacuity witness `exists_stationary` (one type, `R > 1`, discount `1/R`, natural limit, constant wealth `a₀ > 0`); should-fixes applied: `as_if_const_growth` docstring no longer claims a growth-invariant as-if Euler equation, `normDiscount_const_iff` disclosed as showing only non-stationarity, goods-market clearing and uniqueness disclosed as not covered, Baqaee–Farhi cited and labour normalization stated in the link file. Round 2 (FAIL, narrow): next-period states and the distribution's support could lie off the feasible domain, where the policy is arbitrary. Fixed with fields `next` (feasible states lead with positive probability only to feasible states) and `supp` (distribution on the feasible domain), both scaled in `scale_isEulerEq`, satisfied by the witness, and pinned; witness disclosed as degenerate; `β > 0`, `R > 0` disclosed as not imposed; subsidy scope note in the link file. Round 3 (PASS with should-fix, no must-fix): all round-2 items addressed; "every state" changed to "every feasible state". Not done: a section/proposition number for the Werning (2015) citation (the citation stays at the paper level to avoid guessing draft-specific numbering).

Reverifiers: #print axioms standard only (11 frozen WerningLiquidity + 5 frozen MarkupNetworkLink statements, all [propext, Classical.choice, Quot.sound]); leanchecker exit 0 on both modules; nanoda clean (17569 and 23754 decls). Blueprint sections thm:markup_network_link and sec:werning_liquidity build, 0 undefined references, all \lean names checked.

## Round 1

**Verdict: FAIL.** `IsEulerEq` cannot be satisfied when `E` is nonempty, so every Werning positive-liquidity theorem is vacuous. `MarkupNetworkLink` passes. It has only minor should-fix items.

---

## Re-derivations

### WerningLiquidity: scaling (`saving_scale`, `scale_isEulerEq`)

Set `γ_t = Y_{t+1}/Y_t > 0`, `ĉ = cn`, and `â = a/Y_t`. Define the policy `c_t(a,e) = Y_t ĉ_t(â,e)`.

* **Saving.** `a + Y_t s_e − Y_t ĉ_t(â,e) = Y_t (â + s_e − ĉ_t(â,e)) = Y_t ŝ_t(â,e)`. This is `saving_scale`. It needs `Y_t ≠ 0`.
* **Next-period wealth.** `a' = R_t Y_t ŝ`. Then `c_{t+1}(a',e') = Y_{t+1} ĉ_{t+1}(R_t Y_t ŝ / Y_{t+1}, e') = Y_{t+1} ĉ_{t+1}(R̂_t ŝ, e')` if and only if `R_t = R̂_t γ_t`. That is `hR`, and its scaling is correct.
* **Euler.** Start from `β R_t Σ T (Y_{t+1} ĉ')^{-σ} ≤ (Y_t ĉ)^{-σ}`. Both bases are positive, so the rpow splits. Divide by `Y_t^{-σ}` to get `β γ_t^{1−σ} R̂_t Σ T ĉ'^{-σ} ≤ ĉ^{-σ}`. So `β̂_t = β γ_t^{1−σ}`, which is `hβ` and is correct. The slack/equality case follows the same way.
* **Borrowing limit.** `Y_t ŝ ≥ −Y_t φ̂_t ⇔ ŝ ≥ −φ̂_t`. So `φ_t = Y_t φ̂_t` is correct.
* **Clearing.** `∫ Y_t ŝ_t(Y_t x/Y_t) dν_t = Y_t B̂_t`. So `B_t = Y_t B̂_t` is correct.
* **Motion.** The left side is `∫ν_{t+1} f(Y_{t+1}x,·) = ∫ν_t Σ T f(Y_{t+1} R̂_t ŝ, e')`. The right side is `∫ν_t Σ T f(R_t Y_t ŝ, e')`. These are equal because `Y_{t+1} R̂_t = R_t Y_t`.
* **Interest financing.** This is not modelled, but it is consistent. The government needs `R_t B_t − B_{t+1} = Y_{t+1}(R̄ − 1)B̂`, which is proportional to income. So a constant proportional tax finances it. That supports reading `s` as after-tax shares.

**As-if, log utility (`as_if_log`).** With `σ = 1`, `β̂_t = β γ^0 = β` for any path. Then:

* `C_t = Y_t Ĉ`.
* `C_{t+1}/C_t = γ_t` (needs `Ĉ ≠ 0`, which is `hC`).
* `(1/R̄) R_t = (1/R̄) R̄ γ_t = γ_t` (needs `R̄ ≠ 0`, which is `hRb`).

This is the representative-agent log Euler equation with `β̃ = 1/R̄`. The algebra is correct.

**Constant growth (`as_if_const_growth`).** Here `γ_t ≡ γ`, and `γ > 0` follows from `hY` and `hg`. So `β̂ = β γ^{1−σ}` is constant and the stationary construction applies with `R = R̄ γ`. The algebra is correct.

**`normDiscount_const_iff`.** For `γ > 0`, the map `γ ↦ γ^{1−σ}` is injective when `1 − σ ≠ 0`. With `β ≠ 0`, the result follows. It is correct, and both hypotheses are needed.

### MarkupNetworkLink

Definitions used: unit cost `log c_i = −log z_i + k_i + Σ ω_ij π_j`, with `k_i = −α_i log α_i − Σ ω log ω`. This is Cobb–Douglas without a normalizing constant, using `0·log 0 = 0`, which is the right convention. Real GDP is `Σβ log β + log E − Σ β π`, which equals `log Π c_i^{β_i}` with `c_i = β_i E/p_i`. This is consistent.

**Horizontal (`horizontal_logY`).**

* `Ω = 0` gives `α = 1` and `k = 0`, so `π_i = log μ_i − log A_i`.
* The goods equation gives `S_i = a_i E`.
* The labour equation gives `E Σ a_j/μ_j = 1`, so `E = 1/D` with `D = Σ a_j/μ_j`.
* Network: `logY = Σ a log a − Σ a log μ + Σ a log A − log D`.
* Hand-built: `Σ a_i log(A_i (a_i/μ_i)/D)` equals the same expression, using `Σ a = 1` and `a, A, μ > 0`.

The two sides agree.

**Vertical (`vertical_E`, `vertical_logY`).** Here `Ω_{10} = ω` and `β = (0,1)`.

* **Goods and labour.** `S_1 = E` and `S_0 = ω E/μ`. The labour equation is `ωE/μ + (1−ω)E/μ = E/μ = 1`, so `E = μ`.
* **Prices.** `π_0 = −log A₁` and `π_1 = log μ − log A₂ + k_1 − ω log A₁`, with `k_1 = −(1−ω)log(1−ω) − ω log ω`.
* **Network log GDP.** `logY = −π_1 + log μ = log A₂ + (1−ω)log(1−ω) + ω log ω + ω log A₁`.
* **Hand-built.** `vLogY = log A₂ + (1−ω)log(1−ω) + ω log(A₁ ω)`, which is equal when `A₁, ω > 0`.

The markup cancels, which is correct: a final-stage markup does not distort the labour split `(ω, 1−ω)`.

**Vertical weights (`vertical_shares`).**

* **Revenue-based.** `λ = β + Ω̃ᵀλ` with `Ω̃_{10} = ω/μ` gives `λ_1 = 1` and `λ_0 = ω/μ`. Hand-built: `vSales1/vGDP = ω/(μ(1−ω+ω)) = ω/μ`. These match.
* **Cost-based.** `λ_0 = ω`. Hand-built: `ω/(1−ω+ω) = ω`. These match.

These match the definitions of revenue-based and cost-based Domar weights in Baqaee–Farhi (2020). With Cobb–Douglas, `Ω` already holds cost shares, so the cost-based Leontief inverse is `(I − Ω)⁻¹`.

**Non-vacuity.** Every link hypothesis can be satisfied: use the explicit `p, S, E` above, with `μ > 0` (horizontal) and `μ ≥ 1` (vertical).

---

## Must-fix

### M1. `IsEulerEq` is unsatisfiable for nonempty `E`, so all of WerningLiquidity is vacuous

The structure requires both of these for **every** `a : ℝ`:

```lean
pos   : ∀ t a e, 0 < c t a e
limit : ∀ t a e, -φ t ≤ saving Y s c t a e     -- saving = a + Y t * s e - c t a e
```

Take `a := -φ t - Y t * s e - 1`. Then `saving = -φ t - 1 - c t a e < -φ t`, which contradicts `limit`. A household whose wealth is below the natural borrowing limit cannot both consume a positive amount and respect the limit.

The consequences:

* **Nonempty `E`.** `IsEulerEq …` is `False`, so `IsStationary …` is `False`. The hypotheses `h` of `scale_isEulerEq`, `as_if_log` and `as_if_const_growth` can never hold. The conclusions are the same vacuous predicate.
* **Empty `E`.** `IsEulerEq` reduces to `∀ t, B t = 0`, because the finsupp over an empty type is 0. But then `aggC … = 0`, so `as_if_log`'s `hC` fails. The hypotheses of `as_if_log` are jointly unsatisfiable in every case.

The headline "Werning's as-if result with positive liquidity" therefore has no models.

The proofs only manipulate the conditions algebraically, which is why they still check, and the frozen copies preserve the defect. `aggC_scale`, `saving_scale`, `integral_scaleDist`, `scaleMap_injective` and `normDiscount_const_iff` are not affected, but they are only lemmas.

**Fix: restrict the household conditions to the feasible domain.** Use cash on hand strictly above the limit. This domain scales with `Y_t`: `-Y_t φ̂_t < a + Y_t s_e ⇔ -φ̂_t < a/Y_t + s_e`. So `scale_isEulerEq` survives unchanged in shape:

```lean
structure IsEulerEq ... : Prop where
  pos   : ∀ t a e, -φ t < a + Y t * s e → 0 < c t a e
  limit : ∀ t a e, -φ t < a + Y t * s e → -φ t ≤ saving Y s c t a e
  euler : ∀ t a e, -φ t < a + Y t * s e → β t * R t * ∑ e', T e e' * c (t+1) (R t * saving Y s c t a e) e' ^ (-σ) ≤ c t a e ^ (-σ)
  slack : ∀ t a e, -φ t < a + Y t * s e → -φ t < saving Y s c t a e → c t a e ^ (-σ) = ...
  clear : ...   -- unchanged
  motion : ...  -- unchanged
```

You could also add `supp : ∀ t x, x ∈ (μ t).support → -φ t < x.1 + Y t * s x.2`.

The alternative is to state the conditions only on `(μ t).support`. Either way, add a **non-vacuity witness theorem** (`∃ … , IsStationary …`) and pin it in `Frozen.lean`. A cheap witness that satisfies the fixed definition:

* `E = Unit`, `s = 1`, `T = 1`, any `σ`, `R̄ > 1`, `β = 1/R̄`.
* `φ̂ = 1/(R̄ − 1)`, the natural limit.
* `ĉ(a) = (R̄−1)a/R̄ + 1`.
* Saving is `a/R̄`, `a' = a`, and the Euler equation holds with equality.
* `ĉ > 0` holds exactly on the domain `a > −R̄/(R̄−1) = −φ̂ − 1`.
* Use a point mass at `a₀` with `B̂ = a₀/R̄`. If `a₀ > 0`, then `B̂ > 0` and liquidity is positive.

A heterogeneous-agent witness would be better, but even this one rules out vacuity.

When the next-period state can leave the domain, `c (t+1)` is evaluated off-domain, where the policy is junk. Either show that the domain is closed under the law of motion (`-R_t φ_t + Y_{t+1} s_{e'} ≥ -φ_{t+1}` is enough) or require it.

After the fix, update `frozen_wlq_defs` and the frozen statements. The Frozen header says the statements passed adversarial review. That record should be corrected.

---

## Should-fix

### S1. Docstring for general σ

The module docstring says: "`as_if_const_growth`: for general `σ`, the same holds along a constant-growth path." The theorem gives an equilibrium with `R = R̄(βγ^{1−σ}) γ`. It does **not** give the aggregate Euler equation with `β̃ = 1/R̄`. The CRRA analogue `γ^σ = β̃ R̄ γ` gives `β̃ = γ^{σ−1}/R̄`, and `R̄` itself depends on `γ` through the normalized discount. Along a single constant-growth path, any data fits a representative-agent Euler equation with some `β̃`, so that equation has no content there.

Suggested wording: "for general σ, along a constant-growth path the stationary equilibrium at normalized discount `βγ^{1−σ}` scales up, with `R = R̄ γ`. Here `R̄` depends on `γ`, so the effective `β̃` is not invariant to growth."

### S2. `normDiscount_const_iff` reading

"varying growth changes the normalized problem, and the as-if argument does not apply" is acceptable as stated about the *argument*. It should also say this is not a proof that the aggregate Euler equation fails. The scaling theorem still applies to the non-stationary normalized economy with time-varying `β̂_t`. What fails is the reduction to a single stationary equilibrium.

### S3. Goods-market clearing `C = Y`

`C = Y` is not imposed. Here `C_t = Y_t Ĉ`, with `Ĉ = R̄B̂ + Σμ s − B̂`. The docstring calls `C_t` "aggregate consumption", and Werning's as-if statement is about `C = Y`. Add one sentence: with the interest bill financed by a constant proportional tax (`(R̄−1)B̂` per unit of income, constant by the derivation above), interpret `s` as after-tax shares with `Ĉ = 1`; then `C = Y`. Better, add a lemma that `Ĉ = 1` holds under that normalization.

### S4. Existence, not uniqueness

`as_if_log` constructs *an* equilibrium for the path `Y`. Werning's statement concerns the equilibrium interest rate. Say "there is an equilibrium with `R_t = R̄ Y_{t+1}/Y_t`" and note that uniqueness is not claimed.

### S5. Attribution precision

Cite the section or proposition of Werning (2015) for the positive-liquidity / log-utility as-if result: the "liquidity proportional to income" case. As written, the reader cannot check which proposition is formalized. I could not verify the exact numbering from these files.

### S6. Model labels

`IsEulerEq` drops `T` stochasticity, nonnegative weights, `β > 0` and `R > 0`. This is disclosed and harmless for scaling. But `IsStationary` is used as "a stationary equilibrium of the no-growth economy". Either add these as fields in a separate `IsStationaryEquilibrium`, or rename the structure to `IsScalingConditions` so the name does not overclaim.

### S7. MarkupNetworkLink attribution and normalizations

* The module should cite Baqaee and Farhi (2020, QJE, "Productivity and Misallocation in General Equilibrium") for the revenue-based and cost-based Domar weights.
* `vertical_E`: "nominal GDP is the markup" uses both wage = 1 *and* labour supply = 1. Mention the labour normalization.
* `horizontal_logY` allows `0 < μ < 1` (subsidies). That is harmless, but worth one word.

---

## Checked and found fine

* **Frozen.lean.** Every frozen statement is textually identical, after whitespace normalization, to its source: 12/12 checked. `frozen_wlq_defs` pins `saving`, `integral`, all six fields of `IsEulerEq`, `aggC`, `scaleMap`, `scalePolicy`, `scaleDist` and `IsStationary` exactly as defined. `frozen_mnl_defs` pins `horizontal`'s `Ω` and `β`; `vertical` and `verticalMarkup` are stated to be pinned elsewhere.
* **Scaling exponents and rates.** `R = R̂γ`, `β̂ = βγ^{1−σ}`, `φ = Yφ̂`, `B = YB̂`, policy `Y ĉ(a/Y)`, distribution push-forward by `a ↦ Y_t a`, and the law-of-motion timing (end-of-period saving clears against `B_t`; `a' = R_t·saving`) are all correct. See the re-derivations.
* **Junk values.** Division by zero: `Y > 0`. rpow: bases `Y_t ĉ` with `ĉ > 0` from `pos`, and `γ > 0`. Log: `a, A, μ, ω, A₁ > 0` wherever a split is used. None of these is what makes a statement true. Apart from M1, no statement holds for the wrong reason.
* **`as_if_log`.** The ratio `C_{t+1}/C_t = (1/R̄) R_t` and `β̃ = 1/R̄` are correct. The parenthetical "`R̄ < 1/β` ⇒ `β̃ > β`, not proved" is correctly flagged as unproved.
* **Scope disclosure.** The docstring correctly says that `IsEulerEq` gives conditions, not optimality, and that transversality is not formalized. That disclosure is adequate *once M1 is fixed*.
* **`normDiscount_const_iff`.** Correct, with minimal hypotheses.
* **Zero-liquidity file (context).** `v_eq`, `as_if`, `betaHat_ge` (the max-share household has ratio ≤ 1 and `σ > 0`), `countercyclical_ge` (`q ≥ v(e₀) = max κ₀·qRA + βΣPm d`, and `β > 0`) and the KMS price selection all check out. The structure fields make `example₁` non-vacuous. The cross-reference to the positive-liquidity file is accurate.
* **MarkupNetworkLink.** All four statements re-derive by hand (see above), their hypotheses can be satisfied together, and they match their docstrings. The sector re-indexing (hand `1, 2` → network `0, 1`) is disclosed. Revenue-based weights `β'(I − diag(μ)⁻¹Ω)⁻¹` and cost-based weights `β'(I − Ω)⁻¹` match Baqaee–Farhi. "The markup cancels" in the vertical chain is economically right: a single downstream markup does not distort allocation when labour supply is inelastic.

## Round 2

**Verdict: FAIL (narrow).** The round-1 core defect is fixed: `IsEulerEq` is now satisfiable, the witness `exists_stationary` checks by hand, and the hypotheses of `as_if_log` hold together. One part of round-1 M1 is still open and undisclosed. Next-period states, and states in the support of the distribution, may fall outside the feasible domain, where the policy is unconstrained junk. That lets the predicate accept non-equilibria (example in M1). The fix is two extra fields. Both scale correctly and the witness satisfies both, so no theorem changes shape. `MarkupNetworkLink` passes.

---

## Round-1 items

| Item | Status | Notes |
|---|---|---|
| **M1** `IsEulerEq` unsatisfiable | **Partly fixed** | `limit`/`euler`/`slack` are now restricted to `-φ t < a + Y t * s e`. `pos` stays global. A non-vacuity witness was added and checks out (see Re-derivations). **Still open:** round 1 asked to "show that the domain is closed under the law of motion … or require it". Neither was done, and the docstrings do not mention it. The optional `supp` condition was also not added. See M1 below. |
| M1: update frozen pins | Fixed | `frozen_wlq_defs` pins the new six-field `IsEulerEq` exactly as the source has it, plus `witnessC`. All 14 frozen statements are textually identical to the source after whitespace normalization (checked by script). |
| M1: correct the review record | Not verifiable | The Frozen header still says the statements were "copied verbatim after the context-isolated adversarial review (record in `Audit/REVIEW-werning-liquidity.md`)". That record must reflect round 1's FAIL and this round. See S4. |
| S1 general-σ docstring | Fixed | Lines 48–52 say "R̄ itself depends on γ … a balanced-growth statement, not a growth-invariant as-if Euler equation." |
| S2 `normDiscount_const_iff` reading | Fixed | Lines 53–57 say "(This does not prove that an aggregate Euler equation fails.)" |
| S3 `C = Y` not imposed | Fixed (disclosed) | The Scope section discloses it and gives the proportional-tax normalization `Ĉ = 1` as not formalized. |
| S4 existence, not uniqueness | Fixed | Scope: "The results construct an equilibrium; they do not show it is the unique one." |
| S5 attribution precision | **Not fixed** | Still only "NBER WP 21448 (2015)". The sibling file cites "§3" for zero liquidity. Carried over as S2 below. |
| S6 model labels | Fixed in substance | Scope discloses that `T` need not be stochastic and weights need not be nonnegative. `β > 0` and `R > 0` are not mentioned (minor, S3 below). `IsStationary` is still documented as "A stationary equilibrium". That is acceptable once M1 is fixed. |
| S7 MarkupNetworkLink | Mostly fixed | QJE 135(1) is now cited. The labour normalization is in the module docstring ("wage `1` and one unit of labour"), but the docstring of `vertical_E` still says only "(wage `1`)". The `0 < μ < 1` subsidy case is not mentioned. Both are nits. |

---

## Re-derivations

### Witness `exists_stationary`

The witness: `E = Unit`, `Y ≡ 1`, `s ≡ 1`, `T ≡ 1`, `β = 1/R`, `φ = 1/(R−1)`, `B = a₀/R`, `Rb = R > 1`, policy `witnessC R`, and `ν = single (a₀, ()) 1`.

The domain test inside `IsStationary` is `-(1/(R−1)) < a + 1 * 1`. The test inside `witnessC` is `-(1/(R−1)) < a + 1`. These are the same set: `a > −R/(R−1)`.

* **`pos`.**
  * On the domain, `(R−1)a/R > −1`, so `c = (R−1)a/R + 1 > 0`.
  * Off the domain, `c = 1 > 0`.
  * Consumption reaches 0 exactly at the natural limit, which is what the natural limit should do.
* **`limit`.** Saving is `a + 1 − (R−1)a/R − 1 = a/R`, which is the content of `witness_saving`. Then `a/R ≥ −1/(R−1)` holds iff `a ≥ −R/(R−1)`, and this holds strictly on the domain.
* **`euler` and `slack`.**
  * Next-period wealth is `a' = R·(a/R) = a`, which is still in the domain. So `c' = c(a)`.
  * The left side is `(1/R)·R·1·c(a)^{−σ} = c(a)^{−σ}`. Equality holds for every `σ`, and the rpow base is positive.
* **`clear`.** `1 · saving(a₀) = a₀/R = B`. `a₀ > 0` is in the domain.
* **`motion`.** Both sides equal `f(a₀, ())`, because `R·(a₀/R) = a₀`.
* **Aggregate consumption.** `aggC = (R−1)a₀/R + 1 > 0`.
* **Natural limit.** The present value of income from next period on is `R/(R−1)`, measured in next-period wealth. Dividing by `R` gives `1/(R−1)` in end-of-period saving units. So `φ = 1/(R−1)` is the natural limit.

The witness is correct. Note that it is degenerate: one type, no risk, and `βR = 1` (see S1).

### Scaling under the domain restriction (`scale_isEulerEq`)

Here `γ = Y_{t+1}/Y_t`, `â = a/Y_t`, and `ŝ = saving_n(â)`.

* **Domain.** The level domain is `−Y_t φ̂_t < a + Y_t s_e`. Divide by `Y_t > 0`: `−φ̂_t < â + 1·s_e`. This is exactly the normalized domain, because the normalized economy has `Y ≡ 1`. So the domain maps onto itself correctly.
* **`pos`.** `Y_t ĉ(â) > 0`, and this holds everywhere.
* **`limit`.** By `saving_scale`, saving is `Y_t ŝ ≥ −Y_t φ̂_t`.
* **`slack` premise.** `−Y_t φ̂ < Y_t ŝ` iff `−φ̂ < ŝ`.
* **Euler.**
  * Next-period wealth is `a' = R_t Y_t ŝ`.
  * Next-period consumption is `c_{t+1}(a') = Y_{t+1} ĉ(R_t Y_t ŝ / Y_{t+1}) = Y_{t+1} ĉ(R̂_t ŝ)`, using `hR`. This is an exact real identity.
  * Both factors are positive, so `(Y_{t+1}ĉ')^{−σ} = Y_{t+1}^{−σ} ĉ'^{−σ}`.
  * Multiply both sides by `Y_t^{σ} > 0`. This is valid whatever the sign of `T`. It gives `β γ·γ^{−σ} R̂ Σ T ĉ'^{−σ} ≤ ĉ^{−σ}`, with `γ·γ^{−σ} = γ^{1−σ}` because `γ > 0`. That is `hβ`.
* **`clear` and `motion`.** These have no domain restriction and are unchanged from round 1. `clear` gives `Y_t B̂_t`. `motion` holds because `Y_{t+1} R̂_t = R_t Y_t`.

The theorem still holds as stated.

### Hypotheses of `as_if_log` are jointly satisfiable

Take the witness with `σ = 1`, `β = 1/R`, `Rb = R > 0`, and any `Y > 0`.

* `hC`: `aggC = (R−1)a₀/R + 1 ≠ 0`.
* `as_if_const_growth`: take the witness with `β := γ^{σ−1}/R`. Then `β·γ^{1−σ} = 1/R`, so it is satisfiable for any `γ > 0`.

### MarkupNetworkLink

The statements are unchanged from round 1, and the round-1 derivations still apply.

* Horizontal: `E = 1/Σ a/μ` and `logY = Σ a log(A a/μ) − log D`.
* Vertical: `E = μ`, `logY = log A₂ + (1−ω)log(1−ω) + ω log(A₁ω)`, `λ_rev = ω/μ`, `λ_cost = ω`.
* Definition files match.

---

## Must-fix

### M1. Off-domain next-period states and off-domain support are unconstrained (the rest of round-1 M1)

`limit`, `euler` and `slack` constrain `c t a e` only on the domain `-φ t < a + Y t * s e`. But two things are left unconstrained:

* **(a) The Euler condition can use junk values.** It evaluates `c (t+1)` at `R t * saving … + ·` paired with states `e'`. Nothing requires that next-period state to be in the `t+1` domain.
* **(b) Clearing and aggregates can use junk values.** `clear`, `motion` and `aggC` integrate the policy over `(μ t).support`. Nothing requires the support to lie in the domain.

Off the domain the policy can be any positive number. So the predicate accepts objects that are not equilibria. The docstrings do not disclose this. They say "the Kuhn–Tucker conditions" and "Kuhn–Tucker conditions for every state".

**Concrete failure.** Take a state with zero income, `s e' = 0` (unemployment), an ad hoc limit `φ = 0`, and a household that saves exactly at the limit, `saving = 0`.

* Next period, in state `e'`, its cash on hand is `0 = −φ`. That is outside the strict domain.
* So the Euler inequality at the binding state uses a free value `c (t+1) 0 e'`. Choose it large and the inequality holds trivially.
* In the true model, zero cash on hand forces `c' = 0`. Marginal utility is then infinite, so the household would never choose a binding limit. Under Inada conditions this limit never binds.
* The formalization accepts the binding policy anyway.

Separately, the definition allows mass at infeasible states, such as wealth below `−φ − Y s`, with arbitrary consumption. That consumption enters `B` and `aggC`, so a "stationary equilibrium" in `as_if_log` need not be an equilibrium.

None of this makes a theorem false or vacuous. The scaling theorems transport the same junk faithfully. But `IsEulerEq` / `IsStationary` overclaim "equilibrium". This is exactly the item round 1 required ("either show … or require it").

**Fix (preferred): add two fields.** Neither theorem needs to change shape.

```lean
  /-- Next-period states reachable with positive probability are feasible. -/
  next : ∀ t a e e', -φ t < a + Y t * s e → T e e' ≠ 0 →
    -φ (t + 1) < R t * saving Y s c t a e + Y (t + 1) * s e'
  /-- The distribution lives on the feasible domain. -/
  supp : ∀ t x, x ∈ (μ t).support → -φ t < x.1 + Y t * s x.2
```

Checks:

* **Scaling of `next`.** The level condition is `−Y_{t+1} φ̂_{t+1} < R_t Y_t ŝ + Y_{t+1} s_{e'}`. Divide by `Y_{t+1}` to get `−φ̂_{t+1} < R̂_t ŝ + s_{e'}`, which is the normalized `next` (using `hR`).
* **Scaling of `supp`.** `scaleDist` is `mapDomain` by an injective map, so its support is `Y_t •` the support of `ν`. Each support condition is the normalized one multiplied by `Y_t`.
* **Witness, `next`.** `a' = a`, and `a` is in the domain.
* **Witness, `supp`.** `a₀ + 1 > −1/(R−1)`.

Pin both fields in `frozen_wlq_defs` and extend the anonymous-constructor tuple.

Do not use a parameter-only closure condition such as `R φ_t < φ_{t+1} + Y_{t+1} s_{e'}`. It excludes the natural limit (equality) and so kills the witness.

**Minimum acceptable alternative.** Add a disclosed scope note to the `IsEulerEq` docstring and the module Scope section. It should say that the conditions do not require next-period states or the support of `μ` to lie in the feasible domain, so off-domain policy values are unrestricted and can make the Euler condition at a binding state hold vacuously. Also change "Kuhn–Tucker conditions for every state" (line 59–60) to "for every feasible state".

---

## Should-fix

* **S1. Witness disclosure.** `exists_stationary` is one type, no risk and `βR = 1`. That is the complete-markets knife-edge, not an Aiyagari–Huggett equilibrium. It sits next to the claim "In stationary Aiyagari–Huggett equilibria `R̄ < 1/β`". Add to its docstring: "degenerate (no idiosyncratic risk, `βR = 1`, `β̃ = β`); it shows only that the conditions are consistent, not that a heterogeneous-agent equilibrium exists (not formalized)."
* **S2. Attribution (round-1 S5, carried over).** Cite the section or proposition of Werning (2015) for the positive-liquidity / proportional-liquidity as-if result, the way the zero-liquidity file cites §3. I cannot verify the number from these files.
* **S3. Remaining disclosures.** Add `β > 0` and `R > 0` to the Scope list of conditions that are not imposed. `as_if_log` imposes `0 < Rb` itself, but `IsEulerEq` does not.
* **S4. Frozen header.** Make sure `Audit/REVIEW-werning-liquidity.md` records the round-1 FAIL and this round's outcome. Without that, the header's "copied verbatim after the … adversarial review" is misleading. Also update the review record if M1 adds fields.
* **S5. Nits (MarkupNetworkLink).**
  * `vertical_E` docstring: "(wage `1`, one unit of labour)".
  * `horizontal_logY` allows `0 < μ_i < 1` (subsidies). Say so, or require `1 ≤ μ`.

---

## Checked and found fine

* **Statement alignment.** `scale_isEulerEq`, `as_if_log`, `as_if_const_growth`, `aggC_scale`, `saving_scale`, `integral_scaleDist`, `scaleMap_injective` and `normDiscount_const_iff` are unchanged in shape. They are all correct under the domain restriction (re-derived above). The domain is the economically right one: cash on hand strictly above the borrowing limit. Keeping `pos` global is harmless.
* **`witnessC` / `witness_saving`.** The `if` test is the domain test exactly. `witness_saving` correctly assumes the domain (`hd`). `R > 1` excludes the junk `1/(R−1)` at `R = 1`.
* **Junk values.**
  * Divisions: by `Y t > 0`, `R > 1`, `Rb > 0`, and `Ĉ ≠ 0` (`hC`).
  * rpow bases: always policy values, which are positive by global `pos`, or `γ > 0`.
  * MarkupNetworkLink: logs taken only at positive arguments under the stated hypotheses.
  * No statement is true because of a junk value.
* **Frozen.lean.** 14/14 statements match the sources textually. `frozen_wlq_defs` matches the new definitions of `IsEulerEq` (six fields), `IsStationary`, `saving`, `integral`, `aggC`, `scaleMap`, `scalePolicy`, `scaleDist` and `witnessC`. `frozen_mnl_defs` pins `horizontal`.
* **Module docstring.** The S1–S4 rewordings are accurate. "C (t+1)/C t = (1/R̄) R t, β̃ = 1/R̄" is right for log utility.
* **Zero-liquidity context file.** Unchanged. The cross-reference is accurate.
* **MarkupNetworkLink.** All four statements re-derive, their hypotheses can be satisfied together, and the attribution is now present.

## Round 3

**Verdict: PASS with should-fix.** Round 2's must-fix (M1) is fully addressed. `IsEulerEq` now has the fields `next` and `supp`. Both are stated correctly, scale correctly under `scale_isEulerEq`, and hold for the witness. So the hypotheses of `as_if_log` and `as_if_const_growth` can still all hold at once. The fixes introduce no new defect. One should-fix carries over from earlier rounds: the attribution does not cite a section. There are two minor wording points.

---

## Round-2 items

| Item | Status | Notes |
|---|---|---|
| **M1** off-domain next states and support | **Fixed** | `next` and `supp` were added exactly as proposed (lines 121–126). The `IsEulerEq` docstring and the module docstring (lines 24–27) describe them. Both are pinned in `frozen_wlq_defs` as the 7th and 8th conjuncts, and the constructor tuple was extended to `h.1 … h.8`. Re-derived below. |
| S1 witness disclosure | Fixed | The module docstring (lines 51–53) says: "degenerate (one type, no risk, `β R = 1`); it shows the conditions are consistent, not that they hold in a genuine Aiyagari–Huggett economy." The theorem docstring itself says "no idiosyncratic risk" but not the consistency-only caveat. That is acceptable. |
| S2 attribution (section/proposition) | **Not fixed** | Line 4 still cites only "NBER WP 21448 (2015)". This is the third round it has been carried over. See S1 below. |
| S3 `β > 0`, `R > 0` disclosure | Fixed | Line 77: "neither are `β > 0` and `R > 0`". |
| S4 Frozen header / audit record | Not verifiable | `Audit/REVIEW-werning-liquidity.md` is outside my read set. The header text is unchanged. See S2 below. |
| S5 `vertical_E` docstring | Fixed | It now reads "(wage `1` and one unit of labour, so labour income is `1`)". |
| S5 subsidies `0 < μ < 1` | Fixed (disclosed) | Scope, lines 31–34: the horizontal link allows any positive markup, including subsidies; the vertical link uses `μ ≥ 1`. |

---

## Re-derivations

### (a) The new fields are stated correctly

* **`next`:** `∀ t a e e', -φ t < a + Y t * s e → T e e' ≠ 0 → -φ (t+1) < R t * saving … t a e + Y (t+1) * s e'`.
  * Next-period bonds are `a' = R_t · saving`.
  * Next-period cash on hand in state `e'` is `a' + Y_{t+1} s_{e'}`.
  * So the condition says that, from every feasible state, every transition with nonzero weight lands in the strict feasible domain at `t+1`. That is the right closure condition.
  * It closes the loophole: every term of the Euler sum with a nonzero coefficient evaluates `c (t+1)` at a point where `limit`, `euler` and `slack` constrain it. Terms with `T e e' = 0` carry the factor 0, so their junk values do not matter.
* **`supp`:** `∀ t x, x ∈ (μ t).support → -φ t < x.1 + Y t * s x.2`.
  * This keeps clearing, the motion integral and `aggC` on feasible states.
  * It agrees with `motion`, since `next` sends any mass reached with nonzero weight into the domain.
* **Economic check (round 2's counterexample).** Take an ad hoc limit `φ = 0` and a zero-income state `s e' = 0` with `T ≠ 0`. Then `next` requires `R·saving > 0`, so the limit cannot bind. This matches the Inada logic.
  * With a positive minimum income, `next` reduces to `-φ_{t+1} < -R_t φ_t + Y_{t+1} s_{e'}` when the limit binds.
  * For a constant ad hoc limit that is the usual condition, so binding is still allowed where it should be.
* **Does `next` exclude genuine equilibria?** No. It quantifies over the whole domain. It does not exclude genuine equilibria with the natural limit and strictly positive minimum income: under Inada conditions households never reach the limit, so next-period cash on hand stays strictly above it.

### (b) Scaling in `scale_isEulerEq`

The level economy has `φ_t = Y_t φ̂_t` and `c_t(a,e) = Y_t ĉ_t(a/Y_t, e)`. Write `â = a/Y_t` and `ŝ = saving_n(â)`. By `saving_scale`, level saving is `Y_t ŝ`.

* **Level domain hypothesis.** `-Y_t φ̂_t < a + Y_t s_e`. Divide by `Y_t > 0`: `-φ̂_t < â + 1·s_e`. This is the normalized domain at `â`.
* **Normalized `next`.** Here `Y ≡ 1` and `T` is unchanged, which gives `-φ̂_{t+1} < R̂_t ŝ + 1·s_{e'}`.
* **Level target.** `-Y_{t+1} φ̂_{t+1} < R_t Y_t ŝ + Y_{t+1} s_{e'}`.
  * By `hR`, `R_t Y_t = R̂_t (Y_{t+1}/Y_t) Y_t = R̂_t Y_{t+1}`.
  * So the right side is `Y_{t+1}(R̂_t ŝ + s_{e'})`.
  * The target is therefore the normalized inequality multiplied by `Y_{t+1} > 0`. ✓
* **`supp`.** `scaleDist Y ν t = mapDomain (scaleMap (Y t)) (ν t)`.
  * Its support is contained in the image of `supp ν t` under `x ↦ (Y_t x.1, x.2)`. Injectivity is not needed for this inclusion.
  * For `x̂` in that support, `-φ̂_t < x̂.1 + s x̂.2`. Multiply by `Y_t`: `-Y_t φ̂_t < Y_t x̂.1 + Y_t s x̂.2`. ✓
* **The other six fields** are unchanged from round 2, and that re-derivation still applies. The theorem holds as stated.

### (c) The witness `exists_stationary`

The witness: `Y ≡ 1`, `s ≡ 1`, `T ≡ 1`, `φ = 1/(R−1)`, `R > 1`, and `ν = single (a₀, ()) 1`.

* **`next`.** The policy does not depend on time, and on the domain saving is `a/R` (`witness_saving`). So the target is `-1/(R−1) < R·(a/R) + 1 = a + 1`, which is the domain hypothesis itself. ✓ (`T e e' = 1 ≠ 0`, so the premise is live, and the condition still holds.)
* **`supp`.** The support of `single (a₀,()) 1` is `{(a₀,())}`, because `1 ≠ 0`. And `-1/(R−1) < 0 < a₀ + 1`. ✓
* **The other fields** hold as in round 2.

### Joint satisfiability

* **`as_if_log`.** Take the witness with `σ = 1`, `β = 1/R`, `Rb = R > 0`, and any `Y > 0`. Then `hC` holds because `aggC = (R−1)a₀/R + 1 > 0`.
* **`as_if_const_growth`.** The witness at `β := γ^{σ−1}/R` makes `β γ^{1−σ} = 1/R`. Note that `γ > 0` follows from `hY` and `hg`.

### Frozen.lean

* A script check finds all 13 frozen theorem statements textually identical to their sources after whitespace normalization: 9 Werning, 4 MarkupNetworkLink.
* `frozen_wlq_defs`: the `IsEulerEq` iff lists the 8 conjuncts in field order (`pos`, `limit`, `euler`, `slack`, `clear`, `motion`, `next`, `supp`). Each matches the source text. The other definition pins (`saving`, `integral`, `aggC`, `scaleMap`, `scalePolicy`, `scaleDist`, `IsStationary`, `witnessC`) match.
* `frozen_mnl_defs` pins `horizontal` (`Ω = 0`, `β = a`), which matches the source.

---

## Must-fix

None.

---

## Should-fix

* **S1. Attribution (carried over since round 1).** Cite the section or proposition of Werning (2015) that gives the positive / proportional-liquidity as-if result. The zero-liquidity sibling cites §3. If the number cannot be checked, say "see the section on positive liquidity" rather than giving no locator.
* **S2. Audit record.** The Frozen headers say the statements were "copied verbatim after the context-isolated adversarial review (record in `Audit/REVIEW-werning-liquidity.md`)". Make sure that file records round 1 FAIL, round 2 FAIL (narrow) and this round. I could not check it.
* **S3. Wording nit.** Module Scope, line 65: "Kuhn–Tucker conditions for every state" should be "for every feasible state". The conditions are imposed only on the domain. Lines 76–77 also run three clauses together with semicolons ("…; these are not needed…; neither are…"). Consider splitting them.

---

## Checked and found fine

* The `next` and `supp` fields are economically appropriate, and the strict inequality is right. Round 2's concrete counterexample (binding at `φ = 0` with a zero-income state) is now excluded.
* `scale_isEulerEq`, `as_if_log`, `as_if_const_growth`, `aggC_scale`, `saving_scale`, `integral_scaleDist`, `scaleMap_injective` and `normDiscount_const_iff` are unchanged in shape and correct (re-derived above and in round 2).
* Junk values:
  * Divisions are by `Y t > 0`, `R > 1`, `Rb > 0` and `Ĉ ≠ 0`.
  * rpow bases are positive policy values or `γ > 0`.
  * The witness's off-domain branch (`c = 1`) is no longer reached by any Euler term with a nonzero coefficient, nor by the support.
* **Module docstring.** The equilibrium description (lines 18–27), the as-if claim for log utility, the balanced-growth caveat, the `normDiscount_const_iff` caveat and the non-uniqueness and `C = Y` disclosures are accurate.
* **MarkupNetworkLink.** The statements are unchanged and re-derive as in rounds 1–2:
  * Horizontal: `E = 1/Σ a/μ` and `logY = Σ a log(A a/μ) − log D`.
  * Vertical: `E = μ`, `logY = vLogY`, `λ_rev = ω/μ` and `λ_cost = ω`.
  * The definition files match. The scope note on subsidies (horizontal) and `μ ≥ 1` (vertical) is accurate: `horizontal_logY` never uses `withMarkups`, which needs `μ ≥ 1`.
