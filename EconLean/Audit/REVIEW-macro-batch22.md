# Review: macro batch 22 (forward guidance, THANK with idiosyncratic risk)

Context-isolated adversarial referee, 2026-11-30. Verified by hand: c^S = (1−λχ)/(1−λ)·y,
δ = s + (1−s)χ(1−λ)/(1−λχ) = 1 + (χ−1)(1−s)/(1−λχ), σ', and the compounding/discounting signs.

| # | Sev. | Item | Resolution |
|---|------|------|------------|
| 1 | MAJOR | "Eventually zero" selection hides indeterminacy for M ≥ 1 | Docstring: it is a selection. Added `IsSolConv` (c → 0), `isSolConv_news_iff` (unique for abs M ≤ 1), `indeterminate` (M > 1: response + k M^{−t} all converge). |
| 2 | MAJOR | `fg_aggravated` selects one of a continuum | Docstring qualified; added `indeterminate_of_compounding` (s < 1, χ > 1) and `conv_unique` (0 ≤ χ ≤ 1). |
| 3 | MINOR | λ and s independent (λ = 0, s < 1 inconsistent) | Added `hcons : 1 − s ≤ λ(2 − s)` from λ = (1−s)/(2−s−h); documented. |
| 4 | MINOR | Discounted Euler citation | MNS (2017, Economica) cited; AL section number dropped. |
| 5 | MINOR | "Grows without bound" not proved | Added `cumulative_unbounded`. |
| 6 | MINOR | Bounded cumulative response under discounting | Added `cumulative_discounted`, `cumulative_tendsto` (→ −σr/(1−M)). |
| 7 | MINOR | NK-cross amplification channel | Added `σ'_gt_iff` (σ' > σ iff χ > 1, λ > 0). |
| 8 | MINOR | M ≥ 0 restriction | `impact_strictAnti` now 0 < abs M < 1; `impact_tendsto_zero` stated for solutions with abs M < 1. |
| 9 | MINOR | `fg_resolved` needs χ ≥ 0 | Justified in docstring (δ > 0). |
| 10 | MINOR | "σ > 0" claimed but unused in ForwardGuidance | Dropped. |
| 11 | COSM. | `puzzle` is demand-block only | Qualified in Results. |
| 12 | COSM. | `exists_eq` omitted terminal condition | Added conjunct. |
| 13 | COSM. | E_t vs perfect foresight | Docstring: perfect-foresight aggregates. |

Frozen statements: `Audit/Statements/MacroBatch22.lean`. Checks: 49/49 declarations depend only on
[propext, Classical.choice, Quot.sound]; leanchecker OK on all three modules; nanoda: 14,287
declarations, no typechecker errors.
