# Review: behavioral round 42 (AOT: disconnected islands contain very large shocks)

File: `EconLean/Networks/ContagionIslands.lean` (namespace `Econ.Contagion`, builds on the
three earlier contagion files).
Frozen statements: `EconLean/Audit/Statements/BehavioralXLII.lean` (5 theorems).
Blueprint: `thm:aot-islands` in behavioral.tex, after `thm:aot-large-equalize`.

## Step 1: adversarial statement review (context-isolated agent)
No MAJOR findings: island network correct (complete within islands, nothing across, each bank
owes y); `islands_clearing_iff`, `complete_noshock_unique` and the unique large-shock island
vector re-derived by hand; casts in `islands_beat_complete` checked (2(n + 2) banks,
(2n + 3)c₀ < y, ε > 2(n + 2)c₀); existence stated, so not vacuous; same-size comparison is
AOT's normalization. MINOR findings, addressed in the header:
1. For intermediate shocks (n + 2)c₀ < ε ≤ 2(n + 2)c₀ the ranking reverses
   (`complete_phase_transition`), so the "very large" threshold matters.
2. At δ = 0 island 1 is untouched by construction; nothing is said about how small AOT's δ
   must be.

## Step 2: mechanical checks
- Full `lake build EconLean` on the shared tree: success (8344 jobs), no warnings. (The shared
  EconLean.lean currently imports `EconLean.Audit.Statements.MacroBatch31`, whose file is not
  yet in the shared tree; that line was dropped in the local build copy only.)
- `#print axioms` on 5 library + 5 frozen theorems: only propext, Classical.choice, Quot.sound.
- leanchecker: ContagionIslands and BehavioralXLII pass.
- leanexport + nanoda: 10110 declarations, no typechecker errors.
