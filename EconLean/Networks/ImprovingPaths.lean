/-
# Improving paths and the existence of pairwise stable networks

References. M. O. Jackson and A. Watts (2002), "The Evolution of Social and
Economic Networks", *JET* 106(2) (improving paths and cycles); M. O. Jackson
and A. Wolinsky (1996), *JET* 71(1) (pairwise stability) (cited descriptively;
result numbers not checked against the text).

**Setting.** Agents `V` (finite) with an arbitrary utility `u g i` of agent `i`
in network `g`. A network is **pairwise stable** if no agent strictly gains
by deleting one of its links, and whenever two unlinked agents add a link from
which one strictly gains, the other strictly loses. An **improving
deviation** from `g` to `g'` is either deleting a link `ij` with `i` strictly
gaining, or adding a link `ij` with `i` strictly and `j` weakly gaining (as
`i, j` range over ordered pairs: both weakly, at least one strictly).

**Results.**
* `stable_iff`: `g` is pairwise stable iff no improving deviation leaves `g`.
* `exists_stable_of_acyclic`: if there is no improving cycle, a pairwise
  stable network exists (a consequence of Jackson–Watts: a pairwise stable
  network or a closed improving cycle always exists; their full result is not
  formalized).
* `exists_stable_of_potential`: in particular, a pairwise stable network
  exists whenever some function of networks strictly increases along every
  improving deviation.
* (Informal remark, no theorem.) The co-author notion of
  `CoAuthorStability.lean` has the same shape, with the co-author utility.
* Example (`degreeUtility`): if each agent's utility is its number of links,
  the number of ordered adjacent pairs (twice the number of links) is such a
  potential (`degree_potential`), and the
  complete network is pairwise stable (`top_stable_degree`).
-/
module

public import EconLean.Networks.CoAuthorStability
public import EconLean.Networks.MyersonValue

@[expose] public section

noncomputable section

namespace Econ

namespace NetworkFormation

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Pairwise stability for a utility `u`. -/
def IsPairwiseStable (u : SimpleGraph V → V → ℝ) (g : SimpleGraph V) : Prop :=
  (∀ i j, g.Adj i j → u (g.deleteEdges {s(i, j)}) i ≤ u g i) ∧
    ∀ i j, i ≠ j → ¬ g.Adj i j →
      u g i < u (CoAuthor.addLink g i j) i → u (CoAuthor.addLink g i j) j < u g j

/-- An improving deviation from `g` to `g'`. -/
def Improves (u : SimpleGraph V → V → ℝ) (g g' : SimpleGraph V) : Prop :=
  (∃ i j, g.Adj i j ∧ g' = g.deleteEdges {s(i, j)} ∧ u g i < u g' i) ∨
    ∃ i j, i ≠ j ∧ ¬ g.Adj i j ∧ g' = CoAuthor.addLink g i j ∧ u g i < u g' i ∧
      u g j ≤ u g' j

omit [Fintype V] in
/-- **Pairwise stable iff no improving deviation.** -/
theorem stable_iff (u : SimpleGraph V → V → ℝ) (g : SimpleGraph V) :
    IsPairwiseStable u g ↔ ∀ g', ¬ Improves u g g' := by
  constructor
  · rintro ⟨h1, h2⟩ g' (⟨i, j, hij, rfl, hlt⟩ | ⟨i, j, hne, hn, rfl, hi, hj⟩)
    · exact absurd (h1 i j hij) (not_le.2 hlt)
    · exact absurd (h2 i j hne hn hi) (not_lt.2 hj)
  · intro h
    refine ⟨fun i j hij => ?_, fun i j hne hn hi => ?_⟩
    · by_contra hlt
      exact h _ (Or.inl ⟨i, j, hij, rfl, not_le.1 hlt⟩)
    · by_contra hj
      exact h _ (Or.inr ⟨i, j, hne, hn, rfl, hi, not_lt.1 hj⟩)

instance : Finite (SimpleGraph V) :=
  Finite.of_injective (fun g : SimpleGraph V => g.Adj) fun _ _ h => SimpleGraph.ext h

/-- **No improving cycle ⇒ a pairwise stable network exists.** -/
theorem exists_stable_of_acyclic (u : SimpleGraph V → V → ℝ)
    (h : ∀ g, ¬ Relation.TransGen (Improves u) g g) : ∃ g, IsPairwiseStable u g := by
  let R : SimpleGraph V → SimpleGraph V → Prop := fun a b => Relation.TransGen (Improves u) b a
  have htrans : IsTrans (SimpleGraph V) R := ⟨fun a b c hab hbc => hbc.trans hab⟩
  have hirr : Std.Irrefl R := ⟨fun a => h a⟩
  have hwf : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
  obtain ⟨g, -, hg⟩ := hwf.has_min Set.univ ⟨⊥, Set.mem_univ _⟩
  refine ⟨g, (stable_iff u g).2 fun g' hg' => hg g' (Set.mem_univ _) ?_⟩
  exact Relation.TransGen.single hg'

/-- **A potential ⇒ a pairwise stable network exists.** -/
theorem exists_stable_of_potential (u : SimpleGraph V → V → ℝ) (P : SimpleGraph V → ℝ)
    (hP : ∀ g g', Improves u g g' → P g < P g') : ∃ g, IsPairwiseStable u g := by
  refine exists_stable_of_acyclic u fun g hg => ?_
  have : ∀ a b, Relation.TransGen (Improves u) a b → P a < P b := by
    intro a b hab
    induction hab with
    | single h => exact hP _ _ h
    | tail _ h ih => exact ih.trans (hP _ _ h)
  exact lt_irrefl _ (this g g hg)

/-- Utility = number of links. -/
def degreeUtility (g : SimpleGraph V) (i : V) : ℝ := (Nat.card (g.neighborSet i) : ℝ)

theorem degreeUtility_delete {g : SimpleGraph V} {i j : V} (h : g.Adj i j) :
    degreeUtility (g.deleteEdges {s(i, j)}) i + 1 = degreeUtility g i := by
  have := NetworkAllocation.degree_delete h
  unfold degreeUtility
  simp only [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  exact this

theorem adjCount_addLink_lt {g : SimpleGraph V} {i j : V} (hne : i ≠ j) (hn : ¬ g.Adj i j) :
    NetworkAllocation.adjCount g < NetworkAllocation.adjCount (CoAuthor.addLink g i j) := by
  unfold NetworkAllocation.adjCount
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · refine ⟨(i, j), ?_, by simpa using hn⟩
    simp only [mem_filter, mem_univ, true_and]
    show (g ⊔ SimpleGraph.edge i j).Adj i j
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact Or.inl hp

/-- **The number of links is a potential for the degree utility.** -/
theorem degree_potential (g g' : SimpleGraph V) (h : Improves degreeUtility g g') :
    (NetworkAllocation.adjCount g : ℝ) < NetworkAllocation.adjCount g' := by
  rcases h with ⟨i, j, hij, rfl, hlt⟩ | ⟨i, j, hne, hn, rfl, -, -⟩
  · have := degreeUtility_delete hij
    linarith
  · exact_mod_cast adjCount_addLink_lt hne hn

/-- **With the degree utility the complete network is pairwise stable.** -/
theorem top_stable_degree : IsPairwiseStable degreeUtility (⊤ : SimpleGraph V) := by
  refine ⟨fun i j hij => ?_, fun i j hne hn => absurd hne hn⟩
  have := degreeUtility_delete hij
  linarith

end NetworkFormation

end Econ
