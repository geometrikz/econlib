# Review: behavioral round 51 (Bala–Goyal: strict Nash networks are center stars or empty)

File: `EconLean/Networks/BalaGoyalCharacterize.lean` (namespace `Econ.BalaGoyal`, builds on
`BalaGoyalStrict.lean`).
Frozen statements: `EconLean/Audit/Statements/BehavioralLI.lean` (6 theorems;
`sponsor_not_target` is closed by an explicit application since its conclusion is `False`).
Blueprint: `thm:bg-characterize` in behavioral.tex, after `thm:bg-wheel`.

## Step 1: adversarial statement review (context-isolated agent)
No MAJOR findings: both characterizations are genuine iffs matching BG Prop 4.2 / Jackson
§11.2; not vacuous (existence via `centerStar_strict`, `empty_strict`); auxiliary lemmas
faithful (`sponsor_not_target` is even stronger than its docstring). MINOR: `n ≥ 2` could be
`n ≥ 1`; at `c = 1` no strict Nash network exists (now noted in the header); citations hedged.

## Step 2: mechanical checks
- Full `lake build EconLean` on the shared tree: success (8532 jobs), no warnings.
- `#print axioms` on 6 library + 6 frozen theorems: only propext, Classical.choice, Quot.sound.
- leanchecker: BalaGoyalCharacterize and BehavioralLI pass.
- leanexport + nanoda: 9296 declarations, no typechecker errors.
