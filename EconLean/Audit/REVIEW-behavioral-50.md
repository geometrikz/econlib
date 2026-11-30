# Review: behavioral round 50 (Bala–Goyal one-way flow: the wheel is strict Nash)

File: `EconLean/Networks/BalaGoyalOneWay.lean` (namespace `Econ.BalaGoyalOneWay`, self-contained).
Frozen statements: `EconLean/Audit/Statements/BehavioralL.lean` (4 theorems).
Blueprint: `thm:bg-wheel` in behavioral.tex, after `thm:bg-strict`.

## Step 1: adversarial statement review (context-isolated agent)
No MAJOR findings: flow direction matches BG (the sponsor of a link observes its target);
`IsStrictNash` is the standard definition; the bounds 0 < c < n − 1 of `wheel_strict` are right
and tight (tie at c = n − 1, weak profitability of extra links at c ≤ 0); m = 0 (two agents)
fine. MINOR findings, addressed in the header:
1. BG's characterization: strict Nash networks are the wheel or the empty network (the wheel is
   unique for c < 1; for 1 < c < n − 1 the empty network is strict Nash too). Header corrected.
2. Linear special case of BG's Φ(μ, ν). Now stated.
3. Self-links allowed (only cost c). Now stated.

## Step 2: mechanical checks
- Full `lake build EconLean` on the shared tree: success (8514 jobs), no warnings.
- `#print axioms` on 4 library + 4 frozen theorems: only propext, Classical.choice, Quot.sound.
- leanchecker: BalaGoyalOneWay and BehavioralL pass.
- leanexport + nanoda: 8349 declarations, no typechecker errors.
