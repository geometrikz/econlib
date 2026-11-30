# Review: macro batch 21 (Kiyotaki–Moore persistence, Angeletos–Lian dampening)

Context-isolated adversarial referee, 2026-11-30. Verified: `holdings_law`, the KM persistence
coefficient η/(1+η) (independent of R), `isEq_iff`, `attenuation`, `ratio_lt_iff`/`one_lt_ratio_iff`
signs, `ratio_strictAnti`, `ratio_strictMono_lam`.

| # | Sev. | Item | Resolution |
|---|------|------|------------|
| 1 | MAJOR | `full_info_limit` was arithmetic at λ = 1 (impossible in Params) | Restated as `Tendsto … atTop (𝓝 (φ/(1−γ)))` as β → ∞. |
| 2 | MAJOR | Docstring: "amplifies GE under substitutability" misreads AL | Reworded: feedback dampened for either sign; added `ge_dampened : |γλ| < |γ|`. |
| 3 | MINOR | `kappa_eq_fullInfo` is `rfl`, sold as observational equivalence | Relabelled as definitional rewriting; AL's dynamic equivalence listed as not formalized. |
| 4 | MINOR | `hasSum_higherOrder` hypothesis too strong; hierarchy not stated | Hypothesis now `-1 < γλ`; added `avgExp`, `avgExp_succ`. |
| 5 | MINOR | `ratio` labelled κ/κ* | Docstrings fixed; added `kappa_div_fullInfo` (κ/κ* = λ·ratio). |
| 6 | MINOR | λ comparative static only for γ > 0 | Added `attenuation_strictMono_lam` (all γ < 1) and `ratio_strictAnti_lam` (γ < 0). |
| 7 | COSM. | Attribution | Morris–Shin (2002), Angeletos–Pavan (2007) cited. |
| 8 | MINOR | `steady_state` sold as steady state | Demoted to lemma; docstring points at `steady_path`. |
| 9 | MINOR | Hypotheses only witnessed at steady state | Added `exists_path` from any k₀ > 0 (price by forward recursion; positivity/no-bubble not imposed, documented). Raw budget now stated without pre-substituting the constraint. |
| 10 | MINOR | Convergence and impact missing | Added `tendsto_kstar`; impact half of KM §2 documented as not formalized here (see DynamicKM). |
| 11 | MINOR | Bridge: logs vs levels | Docstring: exact in logs, first-order for level deviations. |
| 12 | COSM. | η is residual land-supply elasticity | Fixed; BES citation corrected. |

Frozen statements: `Audit/Statements/MacroBatch21.lean`. Checks: 44/44 declarations depend only on
[propext, Classical.choice, Quot.sound]; leanchecker OK on all three modules; nanoda: 17,838
declarations, no typechecker errors.
