# Review: macro batch 20 (Rosen–Roback, agglomeration vs congestion)

Context-isolated adversarial referee, 2026-11-30. Verified by hand: the 2×2 solution with
D = θN + αθL, all incidence signs (match Roback 1982), Albouy's QOL sign, Wstar, the ratio formula;
the empty-location condition correctly avoids rpow's 0^x = 0 junk value.

| # | Sev. | Item | Resolution |
|---|------|------|------------|
| 1 | MINOR | "constant returns" wording | Docstring: CRS canonical, not used. |
| 2 | MINOR | v exogenous, no market clearing | Deviations: small open city. |
| 3 | MINOR | QOL uses only WorkerEq; s_w = 1 | Documented; added `full_capitalization`. |
| 4 | MINOR | Productive amenity missing | Added `productive_amenity` (wage effect (ακ − θN)/D). |
| 5 | MAJOR | Misattribution to Allen–Arkolakis | Retitled reduced form (RRH 2017 §3; σ→∞ limit of AA without trade costs); AA's α+β≤0 described correctly as sufficient there. |
| 6 | MAJOR | "α ≤ β" vs strict γ > 0 | Docstring: strict, knife-edge γ = 0 excluded (with the equal-fundamentals counterexample). |
| 7 | MINOR | Interior eq for γ < 0 perverse/unstable | Docstring remark; stability not formalized. |
| 8 | MINOR | `population_ratio` true at γ = 0 by 1/0 = 0 | Restated for every interior equilibrium with hγ ≠ 0; old form renamed `Lstar_ratio`. |
| 9 | MINOR | `interior_unique` lacked W = Wstar | Added. |
| 10 | MINOR | Concentration in worst location | Docstring: coordination failure noted. |
| 11 | MINOR | `congestion_occupied` without Nonempty | Harmless; unchanged. |

Frozen statements: `Audit/Statements/MacroBatch20.lean`.
