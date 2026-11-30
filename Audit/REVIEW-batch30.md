# Review record: batch 30 (rural hospitals theorem, agent by agent)

Module: `EconLean/Matching/ContractsRuralAgent.lean` (new); header edit in
`Matching/ContractsRural.lean`. Frozen statements: `EconLean/Audit/Statements/Batch30.lean`.

## Step 1: context-isolated adversarial review (two independent referees, stripped proofs)

Both referees: all statements true and non-vacuous; `LADFor` is faithful to Hatfield–Milgrom's
per-hospital LAD under separability and the theorem is a legitimate generalization (no
separability needed, LAD on both sides covers many-to-many); `ncard` always under finiteness.
Referee B worked a 2×2 market by hand (two stable allocations, all hypotheses hold).

Major (referee A; Minor for B): no witness exercised the per-agent content (only one agent per
side or a unique stable allocation). Fixed: `ChoiceFn.unitDemand` (each agent keeps her
top-ranked contract) with `unitDemand_substitutes`, `unitDemand_irc`, `unitDemand_ladFor`
(also answers "unit-demand doctors satisfy LAD automatically"), and `rhMarket_spec`: two
doctors, two hospitals, doctor-preferred `{d = h}` and hospital-preferred `{d ≠ h}` allocations
both stable and distinct, every hypothesis proved.

Minor/Nit applied: separability "not encoded and not needed"; HM's unit-demand doctors
explained; Roth's undersubscribed-hospital clause stated as out of scope (needs capacities,
fails for general substitutes, Martínez–Massó–Neme–Oviedo 2000); contracts vs doctors counts;
extra citations (McVitie–Wilson, Gale–Sotomayor, Roth–Sotomayor ch. 5); proof sketch spelled
out; finiteness of agent types noted as convenience.

Not applied: dropping `Fintype D/H` via `finsum`; the aggregate-LAD-is-not-enough example.

## Step 2: mechanical checks

- Full `lake build`: 8310 jobs, success, 0 warnings.
- `#print axioms` on frozen statements: `[propext, Classical.choice, Quot.sound]`.
- `leanchecker` on `Matching.ContractsRuralAgent` and `Audit.Statements.Batch30`: OK.
- nanoda on the frozen closure: 7936 declarations, no typechecker errors (1 cosmetic
  pretty-printer error).
- `leanblueprint pdf`: builds; new entry `thm:hm-rural-agent` in matching.tex.
