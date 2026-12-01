/-
# The strength of weak ties: strong triadic closure and local bridges

References. M. Granovetter (1973), "The Strength of Weak Ties", *American Journal of
Sociology* 78(6); D. Easley and J. Kleinberg (2010), *Networks, Crowds, and Markets*,
§3.2 (cited descriptively; result numbers not checked).

**Setting.** A simple graph `G` of acquaintances whose ties are labelled *strong* or
*weak* (`Labelling`: a symmetric relation `strong` contained in adjacency; every other tie
is weak). The labelling satisfies the *strong triadic closure property* (at `a`) if whenever `a`
has strong ties to two distinct agents `b` and `c`, then `b` and `c` are acquainted.
A tie `a – b` is a *local bridge* if `a` and `b` have no common acquaintance.

**Results.**
* `local_bridge_weak` (Granovetter; Easley–Kleinberg's local-bridge claim): under strong
  triadic closure, if `a` has a strong tie to some agent other than `b`, then any local
  bridge `a – b` is weak. Closure is only needed at `a` (`StrongTriadicClosureAt`).
  Informally: ties whose endpoints share no friend are weak ties.
* `local_bridge_weak_of_two`: the usual form: if `a` has strong ties to two distinct
  agents, every local bridge at `a` is weak.
* `two_needed`: the hypothesis on `a`'s other strong tie cannot be dropped: a single
  strong tie between two agents is a local bridge and satisfies strong triadic closure.
* `isLocalBridge_of_isBridge`: every bridge (a tie whose removal disconnects its
  endpoints) is a local bridge; `cycle_local_not_bridge`: the converse fails (in a 4-cycle
  the tie `0 – 1`, and by symmetry each tie, is a local bridge but not a bridge).
* Local bridges are of "degree > 2" in Granovetter's graded sense; higher degrees are not
  formalized.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

@[expose] public section

namespace Econ

namespace WeakTies

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A labelling of the ties of `G` as strong (all other ties are weak). -/
structure Labelling where
  /-- The strong ties. -/
  strong : V → V → Prop
  symm : ∀ a b, strong a b → strong b a
  adj : ∀ a b, strong a b → G.Adj a b

variable {G}

/-- Strong triadic closure at the agent `a`. -/
def StrongTriadicClosureAt (L : Labelling G) (a : V) : Prop :=
  ∀ b c, L.strong a b → L.strong a c → b ≠ c → G.Adj b c

/-- The strong triadic closure property (at every agent). -/
def StrongTriadicClosure (L : Labelling G) : Prop := ∀ a, StrongTriadicClosureAt L a

variable (G) in
/-- `a – b` is a local bridge: a tie whose endpoints have no common neighbour. -/
def IsLocalBridge (a b : V) : Prop := G.Adj a b ∧ ∀ c, ¬ (G.Adj a c ∧ G.Adj b c)

/-- **Local bridges are weak** under strong triadic closure, as soon as the endpoint `a`
has some other strong tie. -/
theorem local_bridge_weak (L : Labelling G) {a b : V} (hS : StrongTriadicClosureAt L a)
    (hb : IsLocalBridge G a b) (hc : ∃ c, c ≠ b ∧ L.strong a c) : ¬ L.strong a b := by
  intro hab
  obtain ⟨c, hcb, hac⟩ := hc
  exact hb.2 c ⟨L.adj a c hac, hS b c hab hac (Ne.symm hcb)⟩

/-- **Local bridges are weak** at any agent with at least two strong ties. -/
theorem local_bridge_weak_of_two (L : Labelling G) {a b c₁ c₂ : V}
    (hS : StrongTriadicClosureAt L a) (h12 : c₁ ≠ c₂) (h1 : L.strong a c₁) (h2 : L.strong a c₂)
    (hb : IsLocalBridge G a b) : ¬ L.strong a b := by
  apply local_bridge_weak L hS hb
  by_cases hb1 : c₁ = b
  · exact ⟨c₂, fun h => h12 (hb1.trans h.symm), h2⟩
  · exact ⟨c₁, hb1, h1⟩

/-- The single strong tie on two agents. -/
def pairLabelling : Labelling (⊤ : SimpleGraph (Fin 2)) where
  strong a b := a ≠ b
  symm _ _ h := Ne.symm h
  adj _ _ h := h

/-- The hypothesis of `local_bridge_weak` cannot be dropped: one strong tie between two
agents satisfies strong triadic closure and is a local bridge. -/
theorem two_needed :
    StrongTriadicClosure pairLabelling ∧ IsLocalBridge (⊤ : SimpleGraph (Fin 2)) 0 1 ∧
      pairLabelling.strong 0 1 := by
  refine ⟨?_, ⟨by decide, ?_⟩, by simp [pairLabelling]⟩
  · intro a b c hab hac hbc
    simp only [pairLabelling] at hab hac
    exfalso
    revert a b c
    decide
  · intro c ⟨h0, h1⟩
    revert c
    decide

/-- **Bridges are local bridges.** -/
theorem isLocalBridge_of_isBridge {a b : V} (hab : G.Adj a b) (h : G.IsBridge s(a, b)) :
    IsLocalBridge G a b := by
  rw [isBridge_iff] at h
  refine ⟨hab, fun c ⟨hac, hbc⟩ => h ?_⟩
  have hcb : c ≠ b := hbc.ne.symm
  have hca : c ≠ a := hac.ne.symm
  have e1 : (G.deleteEdges {s(a, b)}).Adj a c := by
    simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨hac, ?_⟩
    rintro (h | h)
    · exact hcb h.2
    · exact hcb (h.2.trans h.1)
  have e2 : (G.deleteEdges {s(a, b)}).Adj c b := by
    simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨hbc.symm, ?_⟩
    rintro (h | h)
    · exact hca h.1
    · exact hcb h.1
  exact e1.reachable.trans e2.reachable

/-- **Local bridges need not be bridges**: in the 4-cycle `0 – 1 – 2 – 3 – 0` the tie
`0 – 1` is a local bridge, yet removing it leaves `0` and `1` connected. -/
theorem cycle_local_not_bridge :
    IsLocalBridge (cycleGraph 4) 0 1 ∧ ¬ (cycleGraph 4).IsBridge s(0, 1) := by
  refine ⟨⟨by decide, fun c => by revert c; decide⟩, ?_⟩
  rw [isBridge_iff, not_not]
  have adj : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → s(i, j) ≠ s(0, 1) →
      ((cycleGraph 4).deleteEdges {s(0, 1)}).Adj i j := by
    intro i j hij hne
    simp only [deleteEdges_adj, Set.mem_singleton_iff]
    exact ⟨hij, hne⟩
  have h03 := adj 0 3 (by decide) (by decide)
  have h32 := adj 3 2 (by decide) (by decide)
  have h21 := adj 2 1 (by decide) (by decide)
  exact h03.reachable.trans (h32.reachable.trans h21.reachable)

end WeakTies

end Econ
