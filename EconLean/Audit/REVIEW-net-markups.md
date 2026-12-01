# Review: Hulten's theorem with markups (Bridges/Networks/Markups)

Disposition: three context-isolated adversarial rounds; no statement WRONG. Round 1 (pass with nits): allocations were closed-form definitions; added equilibrium predicates IsHEq / IsVEq with derived allocations (isHEq_labor, labor_isHEq, isVEq_labor), the cost-based weight vCostShare1, links to Macro/Hulten (logYEff_eq, logY_eq_log_output, vLogY_eq), vHulten2; header now says the vertical economy has no misallocation and the sales-weight failure comes from profits in GDP. Round 2 (pass with nits): added IsVEqGDP (markup pricing PY = μC), vEq_shares deriving GDP = μ, sales share ω/μ and cost share ω, vEq_closed_forms, vEq_exists; citations with titles. Round 3 (pass with nits): 24 theorems and all definitions match the frozen file; vEq_exists now carries 0 < ω < 1, μ > 0 and positivity of labour and GDP; docstring nits applied.

Reverifiers: #print axioms standard only (26 frozen); leanchecker exit 0; nanoda clean (17375 decls). Blueprint sec:net_markups builds, 0 undefined references, 36 \lean names checked. Full build 8614 jobs, warning-free.

## Round 1
# Referee report: `Markups.lean` (Hulten's theorem with markups, bridge B9)

**Verdict: PASS WITH NITS.** Every statement is economically correct and Frozen.lean matches the module.
No finding is blocking. The vertical half is close to tautological because the allocations, GDP and
log output are definitions, and two prose claims (cost-based Domar weight, "builds on Hulten.lean") are
not backed by Lean. Both should be fixed or softened before freezing.

## Economics re-derived independently
- **Horizontal economy.** CD final demand gives p_i x_i = a_i E. With p_i = μ_i/A_i and w = 1 this means μ_i l_i = a_i E.
  Labour clearing then gives E = 1/Σ a_j/μ_j and l_i = (a_i/μ_i)/Σ a_j/μ_j. `labor` is **correct**.
  E = 1 + Σ(μ_i−1) l_i = wages + profits, so Σ sales is nominal GDP. Sales shares are a_i (**correct**).
  l_i does not depend on A, so log Y is affine in log A with weights a_i, and `hulten_markups` is correct.
  It is also consistent with Baqaee–Farhi (2020) Thm 1. With no intermediates, the cost-based weights equal b_i = a_i, the sales weights.
  The labour share Σ a_j/μ_j is fixed when markups are fixed, so the allocative-efficiency term is zero.
- **Misallocation.** log Y − log Y_eff = Σ a_i log(l_i/a_i) is correct. It is ≤ 0 by Gibbs/Jensen because Σ l_i = 1.
  Equality holds iff l_i = a_i for all i. That holds iff μ_i equals the weighted harmonic mean for every i, which holds iff all μ_i are equal.
  So `misallocation_eq_iff` is **correct**, with the right quantifier (∀ i j).
- **Vertical economy.** The upstream firm is competitive, so p₁ = 1/A₁. Downstream cost minimisation gives l₂ = (1−ω)C and p₁x₁ = l₁ = ωC.
  Labour clearing gives C = 1, so l₁ = ω and l₂ = 1−ω, with no dependence on μ (**correct**). Final price P = μ·c, so P·Y = μC = μ.
  This equals final expenditure and value added (wages 1 + profits μ−1). `vGDP` is correct and does include profits.
  Upstream sales share = ω/μ, and d log Y/d log A₁ = ω (**correct**).
  The Baqaee–Farhi cost-based Domar weight is λ̃' = b'(I−Ω̃)⁻¹ with b = e₂ and Ω̃₂₁ = ω, which gives λ̃₁ = ω.
  So the prose claim is **correct**, but it is only prose (see F2).
- **Citations.** Baqaee–Farhi 2020 QJE 135(1), Hsieh–Klenow 2009 QJE and Jones 2011 AEJ:Macro 3(2) are all correctly titled.

## Findings

1. **(should-fix) The vertical results are close to true by definition.** `vLabor1`, `vLabor2`, `vSales1` and `vGDP` are
   closed-form definitions. μ never enters `vLogY`, so "the markup does not affect the elasticity" is assumed, not proved.
   `vSales1 ω A₁` reduces to ω and `vGDP` reduces to μ, so `vSalesShare1`, `vElasticity_eq_mul`, `vHulten_fails_iff` and
   `vSales_lt_elasticity` are all ω/μ arithmetic. The Scope paragraph does disclose this ("not re-derived"). Even so,
   the context module already has an `IsCE` pattern, which makes an honest version cheap. **Fix:** add a `Vertical.IsMarkupEq μ p₁ P w Y l₁`
   predicate with these conditions: upstream zero profit, downstream input and labour demand at cost shares, P = μ·(unit cost),
   market clearing and technology. Prove `l₁ = ω`, `P·Y = μ·w` and `p₁x₁/(P·Y) = ω/μ` from it. If you don't add it,
   say in each docstring that the result follows from the definitions alone.
   The horizontal economy has the same gap: `labor` is assumed, not derived. That disclosure is adequate, but the
   same predicate-style fix applies.
2. **(should-fix) "Cost-based Domar weight" is not formalised.** The header says the elasticity "equals the cost-based
   Domar weight ω (Baqaee–Farhi's cost-based weights)", but no cost-based weight is defined. **Fix:** define
   `vCostShare1 := p₁x₁ / (l₂ + p₁x₁)` (the downstream cost share of the input, times the final-demand share 1)
   and prove that it equals ω and the elasticity. Otherwise, label the sentence as unformalised commentary.
3. **(should-fix) "Builds on Hulten.lean" is not realised.** Markups.lean imports only Mathlib. Nothing proves that
   `logYEff a A = log (Horizontal.maxOutput)`, that `logY = log (output (labor a μ))`, or that
   `vLogY ω A₁ A₂ = log (Vertical.maxOutput)`. **Fix:** add these three bridge lemmas. The third one has economic content
   that should be stated (F4).
4. **(should-fix) The vertical failure of Hulten is not misallocation, and the header should say so.** l₁ = ω is the
   planner's allocation (`Hulten.Vertical.ce_eq`), and `vLogY` is literally `Hulten.Vertical.log_maxOutput`.
   A single markup on the final good with inelastic labour distorts nothing. The elasticity is the **efficient** Domar weight ω.
   Sales weights fail only because GDP is inflated by profits, so the sales share is ω/μ. The title "misallocation and the
   failure of sales weights", together with "the micro-to-macro mapping changes", could suggest a real-output distortion.
   **Fix:** add one sentence that the vertical equilibrium is efficient and that the gap is a sales-versus-cost accounting
   wedge. Ideally also add the bridge lemma from F3.
5. **(nit) The A₂ elasticity is missing.** For completeness, prove that ∂log Y/∂log A₂ = 1 equals the downstream sales share μ/μ = 1.
   The point is that markups do not distort the downstream sector's own weight, which shows that the wedge is purely on
   upstream sales.
6. **(nit) Finite changes are called elasticities.** `hulten_markups` and `vHulten` prove exact log-linear identities for finite shocks,
   not the `HasDerivAt` derivatives used in the context module. They are stronger and correct, but the docstrings say "∂".
   Either restate one as `HasDerivAt` for parallelism with `Hulten.Vertical.hulten`, or word it as "log-linear globally".
7. **(nit) Vertical parameters are not restricted.** Nothing requires ω < 1 or A₂ > 0. The theorems hold anyway, because log(1−ω) cancels
   and `vSalesShare1` is pure algebra. However, `vLabor2 ω = 1−ω` is meaningless for ω ≥ 1. Add `hω₁ : ω < 1` to `vHulten`,
   or document that the statements are vacuous in their economic content outside (0,1). `vElasticity_eq_mul` and
   `vSalesShare1` have no ω hypothesis at all, which is harmless.
8. **(nit) Jones (2011) is not used.** The point Jones is known for, that intermediate-goods multipliers amplify misallocation, is not in the
   module, and the vertical economy has no misallocation (F4). Drop the citation or note that it is only motivation.
   Hsieh–Klenow uses CES within industries. The formula here is the Cobb–Douglas analogue, so say "in the spirit of".
9. **(nit) Frozen.lean.** Checked by hand: all 13 public theorems (8 horizontal, 5 vertical) are copied verbatim, with the
   same hypotheses and the same order, and each is closed by the library lemma. `frozen_nm_defs` pins all 9 definitions by `rfl`.
   The only change is the variable name μ→m, which is fine. The header refers to `Audit/REVIEW-net-markups.md`, which does not
   exist yet, and says the statements were "copied after the review". Make sure that record is created, or reword.
   Note that the `rfl` pins accept any definitionally equal rewrite of a definition, which is acceptable.
10. **(nit) The `sum_div_pos` name is too generic.** It is exported into `Econ.NetMarkups` under a name that may collide with or mislead
    against Mathlib-style names. Consider `sum_a_div_mu_pos`.

## Hypothesis audit
`[Nonempty ι]` is redundant wherever `h1 : Σ a = 1` is present, but it is needed for `sum_labor` and `labor_pos`. That is harmless.
`hA` in `misallocation_*` and `hulten_markups` is needed to split the logs, and `ha` is needed for l_i > 0.
Without these hypotheses, Lean's `log 0 = 0` would make the statements false, so they are not vacuous. No hypothesis is
unsatisfiable, and no statement holds trivially.

## Round 2
# Referee report, round 2: `Markups.lean` (Hulten's theorem with markups, bridge B9)

**Verdict: PASS WITH NITS.** Every statement is economically correct, and Frozen.lean matches all 21 public theorems.
Most round-1 findings are fixed. One should-fix remains: in the vertical economy, only the *allocation* is derived.
The markup, the final price and GDP are still not in `IsVEq`. So the point the header makes, "profits inflate GDP",
still rests on the definition `vGDP := μ * cost`.

## Economics re-checked independently
- **IsHEq.** It requires μ_i l_i = a_i E (Cobb–Douglas spending share at p_i = μ_i/A_i and w = 1) and Σ l = 1.
  These are the right conditions. From them, l_i = a_i E/μ_i and E = 1/Σ a_j/μ_j, so `isHEq_labor` follows (it needs A_i ≠ 0, given by hA).
  `labor_isHEq` shows that IsHEq can be satisfied. E is not tied to income, but that is harmless: with Σa = 1, Walras gives
  Σ sales = E = wages + profits. Baqaee–Farhi: the labour share Σa/μ is fixed when markups are fixed, and λ̃ = b = a.
  So `hulten_markups` is right. `misallocation_eq_iff` (Gibbs, ∀ i j) is right.
- **IsVEq.** It requires p₁ = 1/A₁, l₂ = (1−ω)C, p₁x₁ = ωC and l₁ + l₂ = 1. Cost minimisation does not depend on the markup, and labour is
  inelastic, so l₁ = ω, l₂ = 1−ω and C = 1 are correct and match `Hulten.Vertical.ce_eq`. The predicate is satisfiable,
  for example with (l₁, l₂, p₁, C) = (ω, 1−ω, 1/A₁, 1), checked by hand. Baqaee–Farhi: b̃ = e₂ and Ω̃₂₁ = ω, so λ̃₁ = ω.
  Λ_L = 1/μ is fixed, so d log Y/d log A₁ = ω. The sales share is ω/μ. All the vertical statements are correct.
- **Bridges.** `logYEff_eq` matches `Horizontal.log_maxOutput`. `logY_eq_log_output` is valid because labor > 0 and A > 0.
  `vLogY_eq` matches `Vertical.log_maxOutput`, with V supplying 0 < ω < 1. All three are correctly stated.
- **Frozen.lean.** I diffed it by script after normalising whitespace. All 21 public theorems are copied verbatim, with the same
  binders and order. `frozen_nm_defs` pins the 9 definitions by `rfl`, and `frozen_nm_eq_defs` pins IsHEq and IsVEq by `Iff.rfl`.
  Every definition is pinned.

## Findings
1. **(should-fix) The markup is still absent from the vertical equilibrium, and GDP is still defined rather than derived.**
   `IsVEq ω A₁ l₁ l₂ p₁ C` has no μ, no final price P and no output Y. The technology is not in it either.
   That makes the conclusion "independent of μ" in `isVEq_labor` true by construction. The derivation itself is correct,
   because the cost-share conditions really don't involve μ, but no theorem shows it. In addition, `vLabor1`, `vSales1` and `vGDP`
   are not connected to IsVEq by any theorem. `vSalesShare1`, `vCostShare1`, `vElasticity_eq_mul`, `vHulten_fails_iff` and
   `vSales_lt_elasticity` therefore remain ω/μ arithmetic on definitions, and the profits-in-GDP mechanism is assumed.
   **Fix:** add `P Y : ℝ` to IsVEq with two conditions: markup pricing over unit cost, `P * Y = μ * C` (CRS), and the technology,
   `Y = A₂ * l₂^(1−ω) * (A₁ l₁)^ω`. Then prove three theorems from it: `P * Y = μ` (GDP = wages 1 + profits μ−1),
   `p₁*(A₁*l₁)/(P*Y) = ω/μ`, and `p₁*(A₁*l₁)/C = ω`. Restate `vSalesShare1` and `vCostShare1` (or add variants) on IsVEq.
   If you don't do this, rewrite the docstrings of `vGDP` and `vSalesShare1` to say that GDP = μ·cost is imposed.
2. **(nit) No Lean witness that IsVEq is satisfiable.** Add `isVEq_witness : IsVEq ω A₁ ω (1−ω) (1/A₁) 1`, the counterpart of `labor_isHEq`.
   IsVEq also has no l ≥ 0 condition and no ω ∈ (0,1). For ω ≥ 1, `isVEq_labor` yields l₂ ≤ 0. Add `0 < ω < 1` to the
   predicate or to the theorem.
3. **(nit) A redundant conjunct.** In IsVEq, `C = l₂ + p₁(A₁l₁)` follows from adding the two share equations. Drop it, or note that it is an
   accounting identity rather than a separate condition.
4. **(nit) The pricing and the wage are inlined in IsHEq.** p_i = μ_i/A_i and w = 1 appear only inside the spending equation, so the
   docstring's "prices are marked-up unit costs" is not a separate conjunct. That is acceptable. Saying "wage normalised to 1;
   p_i = μ_i/A_i imposed" would be more honest.
5. **(nit) Round-1 F5 is half done.** `vHulten2` proves an elasticity of 1. Its docstring says this equals "the downstream sales share
   (GDP/GDP = 1)", but no theorem proves that, and no theorem shows that the markup leaves the downstream weight undistorted.
   This becomes a one-liner once F1 is fixed (P·Y/(P·Y) = 1). Until then, soften the docstring.
6. **(nit) "Cost-based Domar weight" is stated loosely.** `vCostShare1` proves the cost share Ω̃₂₁ = ω. That equals λ̃₁ only because
   final demand falls entirely on good 2 and there is a single path. Say this in the docstring.
7. **(nit) Round-1 F7 was not acted on.** `vHulten` still lacks `ω < 1`, and `vLabor2 ω = 1−ω` is meaningless for ω ≥ 1.
   The statement is harmless because the log(1−ω) term cancels, but the header asserts 0 < ω < 1. Add `hω₁`, or note
   that the identity holds for all ω > 0.
8. **(nit) Citations.** Hulten (1978, REStud 45(3), "Growth Accounting with Intermediate Inputs") is the theorem in the title,
   but only the context module cites it. Cite it here as well. Give titles for Hsieh–Klenow (2009), "Misallocation and Manufacturing TFP in
   China and India", QJE 124(4), and for Baqaee–Farhi (2020), QJE 135(1). Jones was correctly dropped.
9. **(nit) The audit record does not exist yet.** The Frozen.lean header cites `Audit/REVIEW-net-markups.md`, which is not among the reviewed materials.
   File this report there before freezing.

## Round-1 findings: status
| # | Status |
|---|--------|
| F1 vertical/horizontal true-by-definition | Horizontal **resolved** (IsHEq, derivation, existence). Vertical **partial**: allocation derived, μ/P/GDP not (F1 above) |
| F2 cost-based weight | **Resolved** at the level of definitions (`vCostShare1`), not on IsVEq (F1, F6) |
| F3 bridges to Hulten.lean | **Resolved**: import added, and all three bridge lemmas are stated correctly |
| F4 vertical is efficient; wedge is accounting | **Resolved**: header retitled, and `vLogY_eq` shows the planner's output |
| F5 A₂ elasticity | **Partial**: elasticity proved, sales-share equality not proved (F5 above) |
| F6 finite changes vs ∂ | **Resolved**: Scope says "exact log changes", and docstrings say "exactly" |
| F7 ω < 1 | **Not addressed** (F7 above, nit) |
| F8 Jones / HK wording | **Resolved** |
| F9 Frozen | **Resolved** for the 21 theorems and all 11 definitions. The audit record is still pending (F9 above) |
| F10 rename | **Resolved** (`sum_a_div_mu_pos`) |

## Hypothesis audit
No hypothesis is unsatisfiable, and no conclusion holds trivially. `hA` is needed to cancel A_i in IsHEq and to split logs.
`ha`/`hμ` give labor > 0. `hω` is needed in `vHulten` (log(A₁ω)) and in `vHulten_fails_iff` (cancelling ω). `h1` is correctly absent
from `isHEq_labor` and `hulten_markups`, which do not need it. `[Nonempty ι]` is redundant when h1 is present, which is harmless.

## Round 3
# Referee report, round 3: `Markups.lean` (Hulten's theorem with markups, bridge B9)

**Verdict: PASS WITH NITS.** Every statement is economically correct, and no hypothesis is vacuous or contradictory.
The round-2 should-fix is resolved in substance. The markup and nominal GDP are now in an equilibrium predicate,
and the closed forms are tied to it. Frozen.lean matches all 24 public theorems verbatim and pins all 12 definitions.

## Economics re-checked
- **IsVEq.** From p₁ = 1/A₁, l₂ = (1−ω)C, p₁A₁l₁ = ωC and l₁ + l₂ = 1, we get l₁ = ωC, then C = 1, l₁ = ω and l₂ = 1−ω.
  No μ enters, so the allocation is the planner's. This is correct: the cost-share conditions are μ-free.
- **IsVEqGDP.** It adds PY = μC, which is markup pricing over unit cost under CRS (P = μ·C/Y).
  `vEq_shares` gives GDP = μ, which is wages 1 plus profits μ−1, a sales share of ω/μ and a cost share of ω.
  This matches the Baqaee–Farhi (2020) vertical example: λ = ω/μ, λ̃ = ω, and d log Y/d log A₁ = λ̃.
  The proofs are one-liners from C = 1, which is fine because the content sits in `isVEq_labor`. When μ = 0, Lean's x/0 = 0 junk makes `vEq_shares` hold trivially. The theorem is not false, but it says nothing in that case (see F2).
- **`vEq_closed_forms`.** vSales1 = ω = p₁A₁l₁ and vGDP = μ = PY under the predicate. Both are correct. This means `vSalesShare1`,
  `vElasticity_eq_mul`, `vHulten_fails_iff` and `vSales_lt_elasticity` are now statements about equilibrium values.
- **Horizontal block.** It is unchanged from round 2 and still correct: IsHEq ⇒ l = labor, existence, sales shares a_i,
  the exact Hulten identity under fixed markups, the Gibbs loss Σa log(l/a) ≤ 0, equality iff markups are uniform, and the bridges.
- **Frozen.lean.** I compared it by script after normalising whitespace. All 24 theorems match the module's binders,
  hypothesis order and conclusions. `frozen_nm_defs` pins 9 definitions by rfl. `frozen_nm_eq_defs` pins IsHEq, IsVEq
  and IsVEqGDP by Iff.rfl, with μ written as `m`, which is harmless.

## Findings
1. **(nit) The technology and real output are still outside the equilibrium predicate.** IsVEqGDP has a single
   variable `PY` and no `Y = A₂ l₂^{1−ω}(A₁l₁)^ω`. As a result, `vLogY` (and `vHulten`/`vHulten2`) is linked to the equilibrium only
   indirectly, through `isVEq_labor` and the definitions of vLabor1/2. Fix (optional): add
   `vLogY_eq_eq : IsVEq … → vLogY ω A₁ A₂ = log A₂ + (1−ω) log l₂ + ω log (A₁ l₁)`. Otherwise, state in the IsVEqGDP docstring
   that PY = μC is the reduced form of P = μ × unit cost with CRS.
2. **(nit) Domain conditions are still missing (round-2 F2, partial).** `vEq_exists` holds for every ω and μ. For ω > 1 it
   gives l₂ < 0, and for μ ≤ 0 it gives GDP ≤ 0, yet the docstring says "An equilibrium exists". Add `0 < ω < 1` and `0 < μ`
   (or `1 ≤ μ`) to `vEq_exists`. Alternatively, add `0 ≤ l₁`, `0 ≤ l₂` and `0 < μ` to IsVEq/IsVEqGDP, then reprove.
3. **(nit) The redundant conjunct is still there (round-2 F3).** `C = l₂ + p₁(A₁l₁)` follows from the two share equations.
   Drop it, or note in the docstring that it is an implied accounting identity.
4. **(nit) The downstream share is still unproved (round-2 F5).** The `vHulten2` docstring says the downstream sales share is 1,
   but no theorem proves it. The fix is a one-liner: from IsVEqGDP and 0 < μ, derive `PY / PY = 1`, or say "(final sales = GDP)"
   without claiming a theorem.
5. **(nit) The IsHEq wording (round-2 F4) is partly fixed.** The definition's docstring is now accurate. The header (l. 20–21) still lists
   "prices are marked-up unit costs" as if it were a conjunct. Write "p_i = μ_i/A_i and wage 1 are imposed inside the spending condition".
6. **(nit) Citations.** Titles are now present for Hulten (1978), Baqaee–Farhi (2020) and Hsieh–Klenow (2009). Add volume and
   issue numbers: REStud 45(3), QJE 135(1) and QJE 124(4).
7. **(nit) The audit record (round-2 F9).** The Frozen.lean header cites `Audit/REVIEW-net-markups.md`. File this report there.

## Round-2 findings: status
| # | Status |
|---|--------|
| F1 μ/GDP not in IsVEq | **Resolved**: IsVEqGDP, `vEq_shares` and `vEq_closed_forms`. Technology still outside (F1 above, nit) |
| F2 witness, domain | **Partial**: `vEq_exists` added, but no ω ∈ (0,1) or μ > 0 condition (F2) |
| F3 redundant conjunct | **Not addressed** (F3) |
| F4 IsHEq wording | **Partial** (F5) |
| F5 downstream share | **Not addressed** (F4) |
| F6 cost-based weight wording | **Resolved**: the `vCostShare1` docstring now explains the one-path condition |
| F7 ω < 1 in vHulten | **Resolved** by a docstring note. The identity is true for every ω > 0, because the log(1−ω) junk cancels |
| F8 citations | **Resolved**, apart from volume numbers (F6) |
| F9 audit record | **Pending** (F7) |

## Hypothesis audit
No hypothesis is unsatisfiable, and no theorem's conclusion holds trivially without using its hypotheses, apart from the μ = 0
junk case noted under vEq_shares above. `hA₁` is needed to cancel A₁. `hμ` is needed in `vElasticity_eq_mul` and `vHulten_fails_iff`
(both multiply through by μ). `hω` is needed to cancel ω in `vHulten_fails_iff` and `vSales_lt_elasticity`. `vSalesShare1`'s `hμ`
is not strictly needed (junk division), which is harmless. No quantifier errors were found.
