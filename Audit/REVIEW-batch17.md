# Review record: batch 17 (perfect folk theorem, auction revenue equivalence)

Modules: `Games/PerfectFolk`, `Mechanism/AuctionRevenue`. Frozen statements:
`EconLean/Audit/Statements/Batch17.lean`. Header-only edit: `Games/MinmaxFolk.lean` now points
to PerfectFolk for subgame perfection.

## Step 1: context-isolated adversarial review (proofs stripped)

Round 1: no Critical or Major findings. The following Minor points were fixed:
- Attribution: "pure-action, pure-minmax special case of Fudenberg–Maskin 1986, Thm. 1".
- A stale scope note in MinmaxFolk.lean.
- The auction header overclaimed "all standard auctions". It now says the result applies once the direct mechanisms are BIC on all of `[a, b]` with equal interim allocations, including tie-breaking. It also states that IC at zero-probability types is what pins down payments with discrete types.

Round 2 (fresh reviewer, after the fixes): no Critical or Major findings. The following Minor points were fixed:
- The Fudenberg–Tirole theorem number, which neither reviewer could confirm, was replaced by "Ch. 5".
- The scope note now says `perfect_folk_mutualMinmax` covers any finite number of players given a mutual punishment profile. What is missing is FM Thm. 2.
- The auction docstrings now say "type `a`" instead of "lowest type".
- The auction docstrings now say feasibility (`0 ≤ Q`, `∑ Q ≤ 1`) is not assumed.

Both reviewers confirmed the following:
- The automaton `fmState` implements L punishment periods with restarts.
- The hypotheses of `fmProfile_isSPE` are FM's conditions.
- "Eventually in δ, ∃ L" is the canonical quantifier order.
- The two-player mutual-minmax reduction is valid.
- `interimQ`/`interimP` are the correct interim quantities under independence.
- The hypotheses of `auction_revenue_equivalence` are canonical, and slightly weaker than MWG's, since only interim allocations need to agree.

Witnesses:
- Prisoners' dilemma: one period of mutual confession supports silence in an SPE at δ = 1/2.
- Auctions: the two-bidder second-price auction with ties split evenly is BIC for every type distribution, via ex post IC.

## Step 2: mechanical checks

- Full build of the shared tree: 8052 jobs, green and warning-free.
- `#print axioms`: every headline theorem and frozen statement uses only `propext`, `Classical.choice` and `Quot.sound`.
- leanchecker: PerfectFolk, AuctionRevenue and Audit.Statements.Batch17 all exit 0.
- nanoda: no typechecker errors (36,433 declarations). It also prints one cosmetic message ("Unable to print axioms").
- `leanblueprint pdf` builds, with entries in games.tex and mechanism.tex.
