# Review: macro batch 25 (Cagan hyperinflation; Mortensen–Pissarides job destruction)

Context-isolated adversarial referee, 2026-11-30. Verified: `step`, `iterate`, `bubble`,
`constant_growth`, the seigniorage peak; JC = Pissarides (2.13), JD = (2.14) with outside option
rU = b + βcθ/(1−β), the uniform option-value term, the unemployment formula, monotonicity of `gap`
and the signs of the benefit effects.

| # | Sev. | Item | Resolution |
|---|------|------|------------|
| 1 | MAJOR | Forward solution required bounded m, excluding constant growth | `hasSum_forward` now assumes summability + transversality; bounded version is a corollary; added `unique_tv`, `constant_growth_fundamental`. |
| 2 | MINOR | Bubble converse / violation missing | Added `bubble_converse`, `bubble_not_bounded`; docstring notes c < 0 case. |
| 3 | MINOR | `announcement` allowed past and contemporaneous changes | Restricted to k ≥ 0 with a strict increase at some k > 0. |
| 4 | MINOR | Continuous- vs discrete-time seigniorage; not tied to model | Docstring labels continuous approximation and the discrete peak log(1+1/α); added `real_balances`. |
| 5 | MINOR | Laffer monotonicity, two equilibria | Added `seign_strictMonoOn`, `seign_strictAntiOn`; two-equilibria property listed as not formalized. |
| 6 | MAJOR | JC/JD posited, not derived | Deviations: (2.13)–(2.14) taken as primitives, with the outside option stated. |
| 7 | MINOR | Uniqueness of R only | Added `existsUnique_eq` on pairs (R, θ). |
| 8 | MINOR | Hypothesis near conclusion | Added `no_interior_of`; noted compatibility of the sufficient condition with b < 1. |
| 9 | MAJOR | Productivity normalized away | Pissarides convention (vacancy cost pc): p enters via b/p; added `productivity_lowers_destruction`. |
| 10 | MINOR | Flow comparative statics | Added `benefits_flows`. |
| 11 | COSM. | Attribution, γ normalization | Docstring: Cagan adaptive, Sargent–Wallace perfect foresight; constant normalized. |
| 12 | COSM. | `thetaJC` on Iic 1 | Kept (harmless). |
| 13 | COSM. | r = 0, λ notation | Docstring notes λ is the shock rate. |

Frozen statements: `Audit/Statements/MacroBatch25.lean`. Checks: 52/52 declarations depend only on
[propext, Classical.choice, Quot.sound]; leanchecker OK on all three modules; nanoda: 22,033
declarations, no typechecker errors.
