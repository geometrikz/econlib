# Review: behavioral round 48 (Bala–Goyal two-way flow network formation)

File: `EconLean/Networks/BalaGoyal.lean` (namespace `Econ.BalaGoyal`, self-contained).
Frozen statements: `EconLean/Audit/Statements/BehavioralXLVIII.lean` (8 theorems).
Blueprint: `thm:bg-two-way` in behavioral.tex, after `thm:jw-star-unique`.

## Step 1: adversarial statement review (context-isolated agent)
No MAJOR findings: model (undirected flow, self counted, cost per sponsored link, any
unilateral deviation) matches BG (2000); each theorem checked by hand; `c ≥ 0` in
`centerStar_nash` and `n ≥ 2` in `empty_nash_iff` are needed. MINOR findings:
1. BG Prop 4.1 (empty or minimally connected for every c > 0) is stronger than `nash_tree`.
   Added `nash_forest` (acyclic for every c > 0) and stated the gap in the header.
2. Strictness not formalized (stated in the header).
3. Self-links allowed and costly; harmless for c > 0. Now stated in the header.

## Step 2: mechanical checks
- Full `lake build EconLean` on the shared tree: success (8482 jobs), no warnings.
- `#print axioms` on 8 library + 8 frozen theorems: only propext, Classical.choice, Quot.sound.
- leanchecker: BalaGoyal and BehavioralXLVIII pass.
- leanexport + nanoda: 9821 declarations, no typechecker errors.
