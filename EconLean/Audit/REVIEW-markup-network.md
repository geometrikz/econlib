# Review: Baqaee–Farhi markups on a production network (Bridges/Networks/MarkupNetwork)

Disposition: two context-isolated adversarial rounds; no formal statement WRONG and no must-fix in either round. Round 1 (pass with should-fix): added the vertical network example (`vertical`, `verticalMarkup`, `one_le_verticalMarkup`, `vertical_weights`) so `revDomar_lt_domar` and `hulten_sales_fails` are shown to fire; added income = expenditure (`income_eq`) and `laborShare_le_one`; added the full markup-change formula `logY_change` (BF 2020 Thm 1 as a difference); header wording fixed (understates the magnitude; cost-based weight of the buyer; S and E are productivity-free by construction); `Markups.lean` Scope now points here. Round 2 (pass with should-fix): Scope paragraph reworded (Hulten results hold markups fixed, `logY_change` does not); header now describes the horizontal example (weights coincide) and the vertical one (sales weights fail); `vertical` docstring softened to "network analogue, no formal link"; `IsPriceSystem` pinned and the `verticalMarkup` pin uses `μ`. Not done: the formal bridge `vertical_logY` to `NetMarkups.vLogY`, the horizontal analogue, and dropping the unneeded `hμ` in `income_eq`.

Reverifiers: #print axioms standard only (22 frozen statements, all [propext, Classical.choice, Quot.sound]); leanchecker exit 0; nanoda clean (23761 decls). Blueprint sec:markup_network builds, 0 undefined references, all 27 \lean names checked.

## Round 1

**Verdict: PASS with should-fix.** No must-fix items.

The model is the standard Cobb–Douglas network with one factor and fixed
sector-specific markups. Every statement agrees with an independent
re-derivation. The docstrings are accurate apart from two small wording points.
`Frozen.lean` matches the library statement for statement, and its definition
pins are faithful.

## 1. Independent re-derivation

Firm `i`: `y_i = z_i l_i^{α_i} Π_j x_ij^{ω_ij}`, wage 1, price `p_i = μ_i · MC_i`.
- **Prices.** `log MC_i = −log z_i + k_i + Σ_j ω_ij π_j`, with
  `k_i = −α_i log α_i − Σ ω_ij log ω_ij`. So
  `π_i = log μ_i − log z_i + k_i + Σ ω_ij π_j`, which is `IsMarkupPrice`.
  It is the competitive system at `z/μ` (`isMarkupPrice_iff`). ✓
- **Spending.** With CRS, cost is `S_i/μ_i`. Spending on `j` is
  `ω_ij S_i/μ_i` and on labour `α_i S_i/μ_i`. Goods clearing gives
  `S_i = β_i E + Σ_j (ω_ji/μ_j) S_j`, and labour clearing gives
  `Σ α_i S_i/μ_i = 1`. Both match `IsMarkupEq`. ✓
- **Is `E` nominal GDP?** Sum the goods equations over `i`:
  `ΣS = E + Σ_j (1−α_j) S_j/μ_j`, so `E = 1 + Σ_j (1 − 1/μ_j) S_j`.
  That is wages plus profits, which is household expenditure. Walras's law holds, so
  `E` is nominal GDP. This identity is true but **not stated** (S2). ✓
- **Real GDP.** The CD unit expenditure function is
  `log P = Σβ_iπ_i − Σβ_i log β_i`, so `log Y = log E − log P = logGDP π + log E`,
  which is `logY`. ✓
- **Equilibrium.** Writing `A = diag(μ)⁻¹Ω`, `S = E β'(I−A)⁻¹ = E·revDomar`.
  Labour clearing then gives `E·Σ α_i revDomar_i/μ_i = 1`, so `E = 1/laborShare`.
  `laborShare` is wages/E, which is labour's share of GDP. ✓
- **Hulten (BF Thm 1).** Since `log μ` is fixed, `Δπ = −(I−Ω)⁻¹ Δlog z`. `E` does
  not depend on `z`, so `Δlog Y = β'(I−Ω)⁻¹ Δlog z = λ̃'Δlog z`.
  BF's formula is `dlog Y = λ̃'dlog A − λ̃'dlog μ − Λ̃_L dlog Λ_L` with `Λ̃_L = 1`.
  With fixed μ, and Λ_L independent of z under CD, it reduces to the same
  expression. The cost-based matrix `Ω̃ = Ω` (CD exponents). ✓ The result is
  exact and global, which is stronger than BF's local version and correct under CD.
- **revDomar ≤ domar.** `0 ≤ Ω/μ ≤ Ω` entrywise, so by Neumann series
  `(I−Ω/μ)⁻¹ ≤ (I−Ω)⁻¹`, giving `revDomar ≤ domar`. The direction is correct.
- **Strictness.** Let `d = λ̃ − λ`. Then `d = (Ω/μ)'d + f` with
  `f_i = Σ_j Ω_ji (1 − 1/μ_j) λ̃_j ≥ 0`, so `d ≥ f`. `f_i > 0` exactly when some buyer `j`
  has `Ω_ji > 0`, `μ_j > 1` and `λ̃_j > 0`. These are precisely the hypotheses of
  `revDomar_lt_domar`, so they are the right ones (buyer's *cost-based* weight). ✓
- **Consistency with `Markups.lean`, checked by hand, not formalised:**
  - Horizontal economy (`Ω = 0`, `β = a`). Here `k_i = 0` and
    `E = 1/Σ a_i/μ_i`. Then `logY = Σa log a + Σa log A − Σa log μ − log Σa/μ`,
    which equals `NetMarkups.logY` with `l_i = (a_i/μ_i)/Σa/μ`. Also
    revDomar = domar = a. ✓
  - Vertical economy (sector 1 competitive, sector 2 with `Ω_21 = ω`,
    `β = (0,1)`, `μ = (1, μ)`). This gives `domar_1 = ω`, `revDomar_1 = ω/μ` and
    `E = 1/((ω+1−ω)/μ) = μ`. `logY` equals
    `log A₂ + (1−ω)log(1−ω) + ω log ω + ω log A₁ = vLogY`. ✓
  - Neither specialisation is proved in Lean (S1).

## 2. Per-statement table

| # | Statement | Faithful? | Notes |
|---|-----------|-----------|-------|
| D1 | `withMarkups` | ✓ | Revenue-based IO matrix `ω_ij/μ_i`, same β. `μ ≥ 1` guarantees row sums < 1. |
| D2 | `revDomar` | ✓ | `β'(I−Ω/μ)⁻¹`. |
| D3 | `laborShare` | ✓ | `Σ α_i revDomar_i/μ_i`, which is wages/GDP. |
| D4 | `IsMarkupPrice` | ✓ | Log markup pricing over CD unit cost. |
| D5 | `IsMarkupEq` | ✓ | Goods and labour clearing. Budget constraint is implied (Walras) but not stated. `E > 0` and `S ≥ 0` are not assumed and follow from the theorems. |
| D6 | `logY` | ✓ | `log E − log CPI`. |
| T1 | `withMarkups_Ω` | ✓ | Simp lemma. |
| T2 | `isMarkupPrice_iff` | ✓ | Positivity is needed for `log(z/μ)`. |
| T3 | `existsUnique_markupPrice` | ✓ | `hz`, `hμ` are stronger than needed (the system is linear in logs). Harmless. |
| T4 | `nonneg_of_eq_add` | ✓ | `S = f + Ω'S`, `f ≥ 0` ⇒ `S ≥ 0`. General `M`; true. |
| T5 | `revDomar_nonneg` | ✓ | |
| T6 | `laborShare_pos` | ✓ | |
| T7 | `markupEq_iff` | ✓ | Full characterisation (iff), the strongest form. |
| T8 | `existsUnique_markupEq` | ✓ | Ensures T11 and T14 are non-vacuous. |
| T9 | `salesShare_eq` | ✓ | `E ≠ 0` follows from T7 and T6. |
| T10 | `revDomar_le_domar` | ✓ | Correct direction. |
| T11 | `hulten_cost_based` | ✓ | Exact BF Thm 1 (CD, one factor, fixed μ). Hypotheses are jointly satisfiable (T3, T8). `S, S'` are only used to fix `E = E'`. |
| T12 | `revDomar_lt_domar` | ✓ | Sufficient condition, re-derived above. No concrete instance is given (S1). |
| T13 | `hulten_sales_fails` | ✓ | First conjunct is T11 specialised. Second uses injectivity of log on positives. Correct, and not trivial as stated. |
| T14 | `revDomar_one` | ✓ | μ = 1 recovers Hulten (sales = cost weights). |
| F | `Frozen.lean` | ✓ | All 14 theorems match verbatim, including the `omit` attributes (checked mechanically). `frozen_mkn_defs` pins D1–D6 faithfully: Ω and β of `withMarkups`, `revDomar`, `laborShare`, `IsMarkupPrice`, both fields of `IsMarkupEq`, and `logY`. |

## 3. Must-fix

None.

## 4. Should-fix

1. **Add a non-vacuity and bridge example: the vertical network from
   `Markups.lean`.** As it stands, `revDomar_lt_domar` and the second conjunct of
   `hulten_sales_fails` are never shown to fire, and the claimed consistency with
   the two earlier examples is not proved. Suggested statement:
   ```lean
   def vertical (ω : ℝ) (hω0 : 0 ≤ ω) (hω1 : ω < 1) : Network (Fin 2) :=
     { Ω := fun i j => if i = 1 ∧ j = 0 then ω else 0, β := ![0, 1], .. }
   theorem vertical_weights (hω0 : 0 < ω) (hω1 : ω < 1) (hμ : 1 ≤ μ) :
     (vertical ω _ _).domar 0 = ω ∧
     (vertical ω _ _).revDomar ![1, μ] _ 0 = ω / μ ∧
     (vertical ω _ _).laborShare ![1, μ] _ = 1 / μ
   theorem vertical_strict (hω0 : 0 < ω) (hμ : 1 < μ) :
     (vertical ω _ _).revDomar ![1, μ] _ 0 < (vertical ω _ _).domar 0
   ```
   Optionally add `logY = NetMarkups.vLogY ω A₁ A₂` at equilibrium, and the
   horizontal analogue (`Ω = 0`, `β = a`: `logY = NetMarkups.logY a A μ`).
   That would make the "proves it for every network" claim in the header
   verifiably a generalisation of `Markups.lean`.
2. **State income = expenditure (profits in GDP).** The header and docstrings call
   `E` "nominal GDP". This follows from the definitions but is never proved.
   Suggested statement:
   ```lean
   theorem markupEq_income (h : N.IsMarkupEq μ S E) :
     E = 1 + ∑ i, (1 - 1 / μ i) * S i
   theorem laborShare_le_one : N.laborShare μ hμ ≤ 1   -- profit share ≥ 0
   theorem laborShare_add_profitShare :
     N.laborShare μ hμ + ∑ i, (1 - 1/μ i) * N.revDomar μ hμ i = 1
   ```
   This is the labour-share and profit-share accounting a referee would check first.
3. **(Recommended) Exact BF formula with markup changes.** The model already
   implies a global closed form:
   `logY = C + Σ_i domar_i (log z_i − log μ_i) − log (laborShare μ)`
   with `C = Σβ log β − Σ_i domar_i k_i`. Differencing gives BF Theorem 1 in full:
   `Δlog Y = λ̃'Δlog z − λ̃'Δlog μ − Δlog Λ_L`. Suggested statement:
   ```lean
   theorem logY_closed_form (hz) (hμ) (hπ : N.IsMarkupPrice μ z π) (h : N.IsMarkupEq μ S E) :
     N.logY π E = ∑ i, N.β i * log (N.β i) - ∑ i, N.domar i * N.k i
       + ∑ i, N.domar i * (log (z i) - log (μ i)) - log (N.laborShare μ hμ)
   ```
   This removes the "fixed markups" scope restriction at little cost. If it is
   left out, the Scope paragraph should say that the markup term is omitted.
4. **Docstring wording.**
   - (a) Header: "sales-weighted Hulten **understates** the GDP response" holds
     only for `Δlog z_i > 0`. Change it to "understates the *magnitude* of the GDP
     response".
   - (b) Header: "a sector that sells to a sector with a markup above one (and
     positive cost weight)" should say "(whose cost-based Domar weight is positive)".
     As written it can be read as the seller's weight.
   - (c) "Neither `S` nor `E` depends on productivity" is true **by construction**:
     `IsMarkupEq` takes no `z`, because CD nominal spending shares are
     price-independent. Say so, rather than presenting it as a result of the
     listed theorems.
5. **Update `Markups.lean` Scope.** It still says "the general Baqaee–Farhi
   formula with cost-based Leontief inverses is not formalized". Point it to
   `MarkupNetwork.lean` instead. A minor point in the same file:
   `vSales_lt_elasticity` says "with a positive markup" for `μ > 1`. Change it to
   "with a markup above one".
6. **Frozen pins (minor).** `frozen_mkn_defs` relies on `domar`, `k`, `α` and
   `logGDP` from `ProductionNetworks`. Confirm these are pinned in that module's
   frozen file. If they are not, add `N.domar = N.β ᵥ* (1 - N.Ω)⁻¹` and
   `N.logGDP π = Σ β log β − Σ β π` here: `hulten_cost_based` means nothing
   without them. Also, pins closed by a library term only guarantee
   *definitional* equality of statements. That is acceptable here, but note it in
   the Frozen header.

## 5. Things checked and found fine

- The hypotheses are not vacuous. Every equilibrium hypothesis is jointly
  satisfiable through T3 and T8, and `Network` itself is inhabited
  (`symmetric`, `star`).
- Quantifiers: `hulten_cost_based` holds for all `z, z'`. `revDomar_lt_domar`
  takes an existential witness `j` as an implicit argument, which is fine.
  `existsUnique_*` use `∃!`, which is right.
- `hμ : 1 ≤ μ` versus `0 < μ`. Requiring `μ ≥ 1` is what `withMarkups` needs for row
  sums < 1 in general. The two `0 < μ` price lemmas are strictly more general.
  The two are consistent.
- `IsMarkupEq` parsing: `N.Ω j i / μ j * S j = (ω_ji/μ_j)·S_j` and
  `N.α i * S i / μ i = α_i S_i/μ_i`. ✓
- The names `domar` (cost-based once μ ≠ 1) and `revDomar` (sales) are used
  consistently with BF's `λ̃` and `λ`.

## Round 2

**Verdict: PASS with should-fix.** No must-fix items.

Every new statement (`income_eq`, `laborShare_le_one`, `logY_change`, `vertical`,
`verticalMarkup`, `one_le_verticalMarkup`, `vertical_weights`) agrees with an
independent re-derivation. All round-1 should-fix items are addressed, fully or
in substance. The remaining points are wording only. The worst is that the
**Scope** paragraph still says markups are held fixed, which `logY_change` now
contradicts.

## 1. Re-derivations of the new results

- **`income_eq`.** Sum the goods equations over `i`, using `Σβ = 1` and
  `Σ_i ω_ji = 1 − α_j`:
  `ΣS = E + Σ_j (1−α_j) S_j/μ_j = E + Σ S_j/μ_j − Σ α_j S_j/μ_j = E + Σ S_j/μ_j − 1`.
  So `E = 1 + Σ (1 − 1/μ_i) S_i`. ✓ The identity is purely algebraic.
  `hμ` is not needed, because Lean division makes `(1−α)/μ·S = S/μ − αS/μ`
  unconditional. It is harmless, and economically natural. Profits of `i` are
  `S_i − S_i/μ_i`, so the docstring is right.
- **`laborShare_le_one`.** `E·laborShare = 1` (`markupEq_iff`), `S ≥ 0`
  (`revDomar_nonneg`) and `μ ≥ 1` give `E ≥ 1`, so `laborShare = 1/E ≤ 1`. ✓
  This needs `μ ≥ 1`. With `μ < 1`, profits are negative and the bound fails, so the
  hypothesis is the right one.
- **`logY_change`.** `IsMarkupPrice` gives `π = L(log μ − log z + k)`, so
  `β'π = λ̃'(log μ − log z) + λ̃'k`. Then
  `logY = Σβ log β − λ̃'k + λ̃'(log z − log μ) + log E`, with `log E = −log laborShare`.
  Differencing gives `Δlog Y = Σ λ̃_i(Δlog z_i − Δlog μ_i) − Δlog laborShare`. ✓
  The Lean RHS matches this, including the signs and the bracketing
  `(log z' − log μ') − (log z − log μ)`. This is BF (2020) Thm 1,
  `dlog Y = λ̃'dlog A − λ̃'dlog μ − Λ̃_L dlog Λ_L`, with one factor (`Λ̃_L = 1`). It
  is exact and global because the economy is log-linear under CD. The labour share
  here is the revenue-based `Λ_L`, as in BF. ✓ `hz` and `hz'` are not used in
  substance (`log` is total), but they are the economic domain. Quantifiers: for all
  `μ, μ', z, z'` and all equilibria, which is correct.
- **`vertical`.** `Ω_10 = ω` (downstream sector 1 buys from upstream 0) and `β = (0,1)`.
  - `λ̃_1 = 1` and `λ̃_0 = ω·λ̃_1 = ω`. ✓
  - Revenue-based: `Ω_10/μ_1 = ω/μ`, so `λ_0 = ω/μ` and `λ_1 = 1`. ✓
  - `α_0 = 1` and `α_1 = 1−ω`, so `laborShare = 1·(ω/μ)/1 + (1−ω)·1/μ = 1/μ`. ✓
    (So `E = μ`, matching `NetMarkups.vEq_shares`.)
  - Strictness: `ω/μ < ω` iff `ω > 0 ∧ μ > 1`. ✓ This is a concrete instance where
    the hypotheses of `revDomar_lt_domar` hold (`μ_1 > 1`, `Ω_10 > 0`, `λ̃_1 = 1 > 0`).
    It therefore shows that theorem, and the second conjunct of
    `hulten_sales_fails`, are non-vacuous.
  - The index conventions (0 upstream, 1 downstream) match the docstring. The
    `verticalMarkup` docstring ("downstream only") is right.
    `vertical_weights` allows `ω = 0`, which is harmless.

## 2. Round-1 items

| # | Round-1 should-fix | Status | Notes |
|---|---|---|---|
| S1 | Vertical example / non-vacuity / bridge | **Addressed (core)** | `vertical`, `verticalMarkup`, `vertical_weights` give cost `ω`, sales `ω/μ`, labour share `1/μ` and strictness. The optional bridges were not added: `logY = NetMarkups.vLogY` at equilibrium, and the horizontal analogue. The link to `Markups.lean` is therefore asserted in docstrings but not proved (see S3 below). |
| S2 | Income = expenditure | **Addressed** | `income_eq`, `laborShare_le_one`. `laborShare_add_profitShare` was not added. It follows directly from `income_eq` divided by `E`, so its absence is acceptable. |
| S3 | Global markup-change formula | **Addressed** | `logY_change` (stated as a difference, not a closed form, which is equivalent and cleaner). The Scope paragraph was not updated to match (see should-fix 1 below). |
| S4a | "understates the magnitude" | **Fixed** | Header, lines 47–48. |
| S4b | "(whose cost weight is positive)" | **Fixed** | Header line 46 and the `revDomar_lt_domar` docstring both name the buyer's cost-based weight. |
| S4c | "does not depend on productivity" is by construction | **Fixed** | Line 32: "`IsMarkupEq` does not involve productivity, so neither does the equilibrium." |
| S5 | `Markups.lean` stale Scope; "positive markup" | **Fixed** | Scope now points to `Bridges/Networks/MarkupNetwork`. `vSales_lt_elasticity` now says "markup above one". |
| S6 | Frozen pins for PN defs; defeq note | **Fixed** | `frozen_mkn_pn_defs` pins `α`, `k`, `L`, `domar` and `logGDP`. The header says pins guarantee only unfolding to the same terms. |

## 3. Frozen.lean

- All 19 library theorems have a `frozen_mkn_*` counterpart. The statements were
  compared mechanically after whitespace normalisation (`hulten_cost_based` by
  eye, because a docstring confused the regex) and are identical. The `omit`
  attributes match (`withMarkups_Ω`, `isMarkupPrice_iff`, `nonneg_of_eq_add`,
  `income_eq`).
- `frozen_mkn_defs` is unchanged and faithful. `frozen_mkn_vertical_defs` pins
  `vertical.Ω`, `vertical.β` and `verticalMarkup`. They are faithful.
  Cosmetic: the `verticalMarkup` pin reuses the bound name `ω` for the markup
  (`verticalMarkup ω i = if i = 1 then ω else 1`). It is correct, but reads oddly.
- Nit: `IsPriceSystem` (on the RHS of `frozen_mkn_isMarkupPrice_iff`) is not
  pinned here. That is fine if the `ProductionNetworks` frozen file pins it.
  Otherwise add `N.IsPriceSystem z π ↔ ∀ i, π i = -log (z i) + N.k i + ∑ j, N.Ω i j * π j`
  to `frozen_mkn_pn_defs`.

## 4. Must-fix

None. I found no false statements, vacuous hypotheses or wrong quantifiers.

## 5. Should-fix

1. **Stale Scope paragraph (lines 53–57).** It still says "markups held fixed as
   productivity changes (so the allocative-efficiency terms of Baqaee–Farhi
   vanish)". `logY_change` now lets markups change, and then the terms
   `−λ̃'Δlog μ − Δlog Λ_L` do not vanish. Suggested rewording: "Markups are
   exogenous. `logY_change` allows them to change, and gives BF's markup and
   labour-share terms. The Hulten-type results (`hulten_cost_based`,
   `hulten_sales_fails`) hold markups fixed, where under Cobb–Douglas the labour
   share does not move and the allocative-efficiency terms vanish."
2. **Header overclaim about `Markups.lean` (lines 10–11).** "showed with two
   examples that with markups sales weights fail and cost weights work" is not
   accurate. In the horizontal example, sales weights *work*
   (`hulten_markups`), because with no intermediates they equal cost weights. Only
   the vertical example shows failure. Suggested rewording: "showed with two
   examples that markups break sales-weighted Hulten when there are intermediate
   inputs (vertical), but not without them (horizontal)".
3. **(Optional) Formal bridge to `NetMarkups`.** The `vertical` docstrings say it
   *is* the vertical economy of `Markups.lean`. Only shares are proved here.
   Adding the following would close the loop that round-1 S1 suggested:
   ```lean
   theorem vertical_logY (hω0 : 0 < ω) (hω1 : ω < 1) (hμ1 : 1 ≤ μ) (hA₁ hA₂ : 0 < _)
       (hπ : (vertical ω _ _).IsMarkupPrice (verticalMarkup μ) ![A₁, A₂] π)
       (h : (vertical ω _ _).IsMarkupEq (verticalMarkup μ) S E) :
       (vertical ω _ _).logY π E = NetMarkups.vLogY ω A₁ A₂
   ```
   It is true by the round-1 derivation (`E = μ`, and the `log μ` in `π_1` cancels).
   Without it, soften "the vertical economy of `Bridges/Networks/Markups`" to
   "the network analogue of the vertical economy in ...".
4. **(Nit) Frozen pins.** Pin `IsPriceSystem` if it is not pinned elsewhere (§3).
   Optionally rename the bound variable in the `verticalMarkup` pin to `μ`.

## 6. Checked and found fine

- `laborShare_le_one` needs `μ ≥ 1`. The hypothesis is present, and is genuinely
  needed.
- `logY_change` specialises to `hulten_cost_based` when `μ' = μ`, since the
  labour-share term cancels. The two statements are consistent.
- `vertical_weights`' strictness conjunct matches the general
  `revDomar_lt_domar` instance. Its `domar 1 = 1` conjunct supplies `hd`.
- Docstrings for `income_eq`, `laborShare_le_one`, `logY_change`, `vertical`,
  `verticalMarkup` and `vertical_weights` are accurate.
- The `Markups.lean` statements are unchanged apart from docstrings, and the
  updated text (`vCostShare1` = BF cost-based weight `ω`) agrees with
  `vertical_weights`.
