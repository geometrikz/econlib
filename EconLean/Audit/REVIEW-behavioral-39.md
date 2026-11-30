# Review: behavioral round 39 (AOT: ring versus complete interbank network)

File: `EconLean/Networks/Contagion.lean` (namespace `Econ.Contagion`).
Frozen statements: `EconLean/Audit/Statements/BehavioralXXXIX.lean` (7 theorems).
Blueprint: `thm:aot-ring-complete` in behavioral.tex, right after `thm:en-clearing`
(catalog A11.4, small-shock comparison).

## Step 1: adversarial statement review (context-isolated agent)
No MAJOR findings: clearing map faithful to AOT without liquidation costs (seniority via buffer,
pro rata, limited liability); complete and ring networks correctly defined (each bank owes y;
Fin wrap-around); shortfall s₀ = min y (ε − c₀) and absorption condition s₀ ≤ (m − 1)c₀ verified;
hypotheses satisfiable (e.g. y = 1, c₀ = 1, ε = 2.5); greatest-vector selection disclosed.
MINOR findings, addressed:
1. `ring_more_fragile` now includes both greatest-vector statements, not only clearing.
2. `complete_default_iff` now states `↔ k = 0 ∧ 0 < s₀` with no hypothesis, as the header says.
3. Docstrings say the default theorems are about the candidate vectors, meaningful with `_greatest`.
4. Bank count `m = n + 3` marked in `ring_more_fragile`.
5. (Redundant hy, hε in `ring_more_fragile`: now used by the greatest-vector conjuncts.)
6. Header mentions the full ring default set (⌈s₀/c₀⌉ banks; count not stated formally).

## Step 2: mechanical checks
- Full `lake build EconLean` on the shared tree: success (8288 jobs), no warnings.
- `#print axioms` on 7 library + 7 frozen theorems: only propext, Classical.choice, Quot.sound.
- leanchecker: Contagion and BehavioralXXXIX pass.
- leanexport + nanoda: 9300 declarations, no typechecker errors.
