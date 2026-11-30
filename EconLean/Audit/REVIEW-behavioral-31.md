# Review: behavioral round 31 (Jackson–Wolinsky network formation, catalog A11.3)

File: `EconLean/Networks/JacksonWolinsky.lean` (namespace `Econ.JacksonWolinsky`).
Frozen statements: `EconLean/Audit/Statements/BehavioralXXXI.lean` (20 theorems).
Blueprint: `def:jw-model`, `thm:jw-connections`, section "Network formation: the
connections model" in behavioral.tex (placed there because this thread only edits
behavioral.tex; the integrator may move it to networks.tex).
Note: imports Mathlib.Combinatorics.SimpleGraph.{Metric,Operations,DeleteEdges}.

## Step 1: adversarial statement review (context-isolated agent)
No MAJOR findings: utility, pairwise stability (both endpoints, i ≠ j guard), star,
and every parameter range checked against JW Props 1–2 and Jackson (2008) §6.3,
including small-n boundary cases. MINOR findings, all addressed:
1. Non-vacuity now instantiates the theorems on Fin 3: `tension_example`,
   `star_stable_example`, `top_unique_example`.
2. Header no longer says "n ≥ 3 unless stated"; each theorem carries its own n bound.
3–4. Header notes closed vs JW's open ranges, and 0 ≤ δ ≤ 1 vs JW's 0 < δ < 1
   (stability results hold for all real δ).
5. Header lists what is not formalized: unique efficiency of the star / empty
   network, uniqueness of the complete network as stable, Prop 2(iii).

## Step 2: mechanical checks
- Full `lake build EconLean` on the shared tree: success (8076 jobs), no warnings.
- `#print axioms` on 20 library + 20 frozen theorems: only propext, Classical.choice,
  Quot.sound (reach_closed uses only propext).
- leanchecker: JacksonWolinsky and BehavioralXXXI pass.
- leanexport + nanoda: 10430 declarations, no typechecker errors.
