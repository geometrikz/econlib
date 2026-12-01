/-
# An improving cycle: a network game with no pairwise stable network

References. M. O. Jackson and A. Watts (2002), "The Evolution of Social and
Economic Networks", *JET* 106(2) (improving cycles; existence of pairwise
stable networks can fail); M. O. Jackson and A. Watts (2001), "The Existence of
Pairwise Stable Networks", *Seoul J. Econ.* 14(3) (cited descriptively; the
example below is our own, not one from these papers).

**Setting.** Three agents `Fin 3` arranged on a circle, so agent `i` has a
successor `i + 1` and a predecessor `i + 2 = i - 1`. Agent `i` gets utility
`1` in exactly two networks, and `0` otherwise:
* the single link `{i, i + 1}` to its successor, and
* the path in which `i` is linked only to its predecessor `i - 1`, which is
  in turn linked to `i + 1` (`i` is an end of a path centred at `i - 1`).

This is `cycleUtility`, written through the three adjacency bits around `i`.

**Results.**
* `not_stable`: no network on three agents is pairwise stable for this
  utility (equivalently, by `stable_iff`, from every network some improving
  deviation leaves it).
* `improving_cycle`: some improving cycle passes through the single link
  `{0, 1}`. The proof uses the cycle
  `{01} → {01, 12} → {12} → {12, 20} → {20} → {20, 01} → {01}`: the agent
  outside the link connects to its predecessor, and that predecessor, now the
  centre of a path, cuts its other link; each step rotates the network.

So the hypothesis of `exists_stable_of_acyclic` cannot be dropped: without it
a pairwise stable network need not exist.
-/
module

public import EconLean.Networks.ImprovingPaths

@[expose] public section

noncomputable section

namespace Econ

namespace NetworkFormation

open scoped Classical

/-- The cyclic utility on three agents: agent `i` gets `1` exactly in the single link
`{i, i+1}` and in the path `{i, i-1}, {i-1, i+1}`. -/
def cycleUtility (g : SimpleGraph (Fin 3)) (i : Fin 3) : ℝ :=
  if (g.Adj i (i + 1) ∧ ¬ g.Adj i (i + 2) ∧ ¬ g.Adj (i + 1) (i + 2)) ∨
      (¬ g.Adj i (i + 1) ∧ g.Adj i (i + 2) ∧ g.Adj (i + 1) (i + 2)) then 1 else 0

/-- Closes the utility comparisons in `not_stable`. -/
local macro "cyc" : tactic => `(tactic| (simp_all +decide [cycleUtility,
  SimpleGraph.deleteEdges_adj, CoAuthor.addLink, SimpleGraph.edge_adj, SimpleGraph.sup_adj]))

/-- Closes the utility comparisons along the cycle. -/
local macro "cyc2" : tactic => `(tactic| (simp +decide [cycleUtility,
  SimpleGraph.deleteEdges_adj, CoAuthor.addLink, SimpleGraph.edge_adj, SimpleGraph.sup_adj]))

/-- **No pairwise stable network** exists for `cycleUtility`. -/
theorem not_stable (g : SimpleGraph (Fin 3)) : ¬ IsPairwiseStable cycleUtility g := by
  rw [stable_iff]
  push Not
  have e10 := g.adj_comm 1 0
  have e21 := g.adj_comm 2 1
  have e20 := g.adj_comm 2 0
  by_cases a : g.Adj 0 1 <;> by_cases b : g.Adj 1 2 <;> by_cases c : g.Adj 0 2
  · exact ⟨_, Or.inl ⟨0, 1, a, rfl, by cyc⟩⟩
  · exact ⟨_, Or.inl ⟨1, 0, a.symm, rfl, by cyc⟩⟩
  · exact ⟨_, Or.inl ⟨0, 2, c, rfl, by cyc⟩⟩
  · exact ⟨_, Or.inr ⟨2, 1, by decide, fun h => b h.symm, rfl, by cyc, by cyc⟩⟩
  · exact ⟨_, Or.inl ⟨2, 1, b.symm, rfl, by cyc⟩⟩
  · exact ⟨_, Or.inr ⟨0, 2, by decide, c, rfl, by cyc, by cyc⟩⟩
  · exact ⟨_, Or.inr ⟨1, 0, by decide, fun h => a h.symm, rfl, by cyc, by cyc⟩⟩
  · exact ⟨_, Or.inr ⟨0, 1, by decide, a, rfl, by cyc, by cyc⟩⟩

/-- **An improving cycle** through the three single links and the three paths. -/
theorem improving_cycle :
    Relation.TransGen (Improves cycleUtility) (SimpleGraph.edge 0 1) (SimpleGraph.edge 0 1) := by
  open SimpleGraph in
  have d1 : edge 1 2 = (edge 0 1 ⊔ edge 2 1 : SimpleGraph (Fin 3)).deleteEdges {s(1, 0)} := by
    ext x y; fin_cases x <;> fin_cases y <;> cyc2
  have d2 : edge 2 0 = (edge 1 2 ⊔ edge 0 2 : SimpleGraph (Fin 3)).deleteEdges {s(2, 1)} := by
    ext x y; fin_cases x <;> fin_cases y <;> cyc2
  have d3 : edge 0 1 = (edge 2 0 ⊔ edge 1 0 : SimpleGraph (Fin 3)).deleteEdges {s(0, 2)} := by
    ext x y; fin_cases x <;> fin_cases y <;> cyc2
  have s1 : Improves cycleUtility (edge 0 1) (edge 0 1 ⊔ edge 2 1) :=
    Or.inr ⟨2, 1, by decide, by cyc2, rfl, by cyc2, by cyc2⟩
  have s2 : Improves cycleUtility (edge 0 1 ⊔ edge 2 1) (edge 1 2) :=
    Or.inl ⟨1, 0, by cyc2, d1, by rw [d1]; cyc⟩
  have s3 : Improves cycleUtility (edge 1 2) (edge 1 2 ⊔ edge 0 2) :=
    Or.inr ⟨0, 2, by decide, by cyc2, rfl, by cyc2, by cyc2⟩
  have s4 : Improves cycleUtility (edge 1 2 ⊔ edge 0 2) (edge 2 0) :=
    Or.inl ⟨2, 1, by cyc2, d2, by rw [d2]; cyc⟩
  have s5 : Improves cycleUtility (edge 2 0) (edge 2 0 ⊔ edge 1 0) :=
    Or.inr ⟨1, 0, by decide, by cyc2, rfl, by cyc2, by cyc2⟩
  have s6 : Improves cycleUtility (edge 2 0 ⊔ edge 1 0) (edge 0 1) :=
    Or.inl ⟨0, 2, by cyc2, d3, by rw [d3]; cyc⟩
  exact (((((Relation.TransGen.single s1).tail s2).tail s3).tail s4).tail s5).tail s6

end NetworkFormation

end Econ
