# Review: behavioral round 44 (Jackson–Wolinsky Proposition 2(i) and 2(iii))

File: `EconLean/Networks/JacksonWolinskyUnique.lean` (namespace `Econ.JacksonWolinsky`, builds on
`JacksonWolinsky.lean`, whose header "Not formalized" note was updated; no code change there).
Frozen statements: `EconLean/Audit/Statements/BehavioralXLIV.lean` (5 theorems).
Blueprint: `thm:jw-stable-structure` in behavioral.tex, after `thm:jw-connections`.

## Step 1: adversarial statement review (context-isolated agent)
No MAJOR findings: pairwise stability matches JW (1996); `stable_iff_top` is a full iff for every
G (uniqueness and existence), hypotheses satisfiable (n = 3, δ = 1/2, c = 1/8); leaf lemmas
correct; `stable_degree_ne_one` hypotheses consistent (empty network). MINOR findings, addressed
in the headers:
1. JW's literal 2(iii) ("each player has at least two links" in a nonempty stable network) is
   stronger; the Lean form is Jackson (2008)'s "none or at least two". Now stated.
2. JW's "and thus inefficient" is not formalized. Now stated.
3. No nonempty pairwise stable network for c > δ is exhibited. Now stated.
4. Base file header listed these results as not formalized. Updated.

## Step 2: mechanical checks
- Full `lake build EconLean` on the shared tree: success (8394 jobs), no warnings.
- `#print axioms` on 5 library + 5 frozen theorems: only propext, Classical.choice, Quot.sound.
- leanchecker: JacksonWolinsky, JacksonWolinskyUnique and BehavioralXLIV pass.
- leanexport + nanoda: 10440 declarations, no typechecker errors.
