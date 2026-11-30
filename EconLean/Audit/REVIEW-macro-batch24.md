# Review: macro batch 24 (Tobin's q / Hayashi; unpleasant monetarist arithmetic)

Context-isolated adversarial referee, 2026-11-30. Verified: FOC/Euler dating, `period_identity`,
the telescoping `value_identity`, the user-cost arithmetic, the steady-state seigniorage identity and
the inflation inversion.

| # | Sev. | Item | Resolution |
|---|------|------|------------|
| 1 | MAJOR | Headline V₀ = q0·K₀ used cum-dividend value, not λ | `q0` renamed `mv0` (cum-dividend); added `exdiv_identity`, `hayashi_exdiv`: λ₀ = V₀^ex/K₁. |
| 2 | MINOR | FOC data not tied to F, φ | Predicate renamed `SatisfiesFOC`; docstring says so; `hayashi_of_homogeneous` uses `HasFDerivAt`. |
| 3 | MINOR | `user_cost` had λ = 1 hard-coded | Restated on a path: φ_I = φ_K = 0 ⇒ λ ≡ 1 ⇒ F_K(t+1) = r + δ. |
| 4 | MINOR | `quadratic_euler` partials not proved | Added `quad_hasDerivAt_I`, `quad_hasDerivAt_K`. |
| 5 | MINOR | Q investment in observables missing | Added `q_investment_observable`: I₀/K₀ = (V^ex/K₁ − 1)/χ. |
| 6 | MINOR | Rents ≥ 0 wording | Docstring: assumption; sign conditions stated. |
| 7 | COSM. | Homogeneity on ℝ², taxes | Listed under Deviations. |
| 8 | MAJOR | Seigniorage only right with n = 0 | Added growth factor G; σ(π) = h(1 − 1/(G(1+π))); inflation formula updated. |
| 9 | MINOR | `steady_seigniorage` not tied to the path | Replaced by `steady_iff` on `debtPath`. |
| 10 | MINOR | Vacuous when tightening is infeasible | Added `tight_infeasible`. |
| 11 | MINOR | "Pleasant now" half missing | Added `pleasant_now`. |
| 12 | MINOR | Role of R > 1 | `R > 1` now a hypothesis of `unpleasant`; added `pleasant_if_R_lt_one`. |
| 13 | COSM. | Implementability of s_t < h; timing | Docstring. |

Frozen statements: `Audit/Statements/MacroBatch24.lean`. Checks: 37/37 declarations depend only on
[propext, Classical.choice, Quot.sound]; leanchecker OK on all three modules; nanoda: 17,690
declarations, no typechecker errors.
