/-
# The co-author model: efficient networks are not pairwise stable

Reference. M. O. Jackson and A. Wolinsky (1996), "A Strategic Model of Social
and Economic Networks", *JET* 71(1), §4 (the co-author model; pairwise
stability); M. O. Jackson (2008), *Social and Economic Networks*, §6.3 (cited
descriptively; result numbers not checked against the text).

Same model as `CoAuthor.lean`: `uᵢ = ∑_{j ∈ N(i)} (1/nᵢ + 1/nⱼ + 1/(nᵢ nⱼ))`.

A network `g` is **pairwise stable** (JW) if no agent gains by deleting one of
its links, and whenever two unlinked agents `i ≠ j` would add the link `ij`
and `i` strictly gains, then `j` strictly loses.

**Results.**
* `matching_gain`: in a perfect matching each agent gets `3`; if two agents
  `i`, `k` from different pairs link, `i` gets `13/4 > 3` (and so does `k`,
  by the same theorem with the roles swapped).
* `matching_not_stable`: a perfect matching with two unlinked agents is not
  pairwise stable; `matching_not_stable_of_card`: so with at least four
  agents no perfect matching is pairwise stable.
* `efficient_not_stable`: hence, when a perfect matching exists and there are
  at least four agents, no efficient network is pairwise stable: the conflict
  between stability and efficiency in JW.
* `pair_stable`: non-vacuity: with two agents, the single link is pairwise
  stable.
-/
module

public import EconLean.Networks.CoAuthor
public import Mathlib.Tactic.FinCases
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

@[expose] public section

noncomputable section

namespace Econ

namespace CoAuthor

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The network `g + ij`. -/
def addLink (G : SimpleGraph V) (i j : V) : SimpleGraph V := G ⊔ SimpleGraph.edge i j

/-- **Pairwise stability** (Jackson–Wolinsky). -/
def IsPairwiseStable (G : SimpleGraph V) : Prop :=
  (∀ i j, G.Adj i j → utility (G.deleteEdges {s(i, j)}) i ≤ utility G i) ∧
    ∀ i j, i ≠ j → ¬ G.Adj i j →
      utility G i < utility (addLink G i j) i → utility (addLink G i j) j < utility G j

omit [Fintype V] in
theorem addLink_comm (G : SimpleGraph V) (i j : V) : addLink G i j = addLink G j i := by
  ext a b
  simp only [addLink, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  tauto

theorem nbr_addLink_self (G : SimpleGraph V) {i j : V} (hij : i ≠ j) :
    (addLink G i j).neighborFinset i = insert j (G.neighborFinset i) := by
  ext l
  rw [SimpleGraph.mem_neighborFinset, mem_insert, SimpleGraph.mem_neighborFinset]
  show (G ⊔ SimpleGraph.edge i j).Adj i l ↔ _
  rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  by_cases hl : l = j
  · subst hl; simp [hij]
  · simp only [hl]
    tauto

theorem nbr_addLink_other (G : SimpleGraph V) {i j l : V} (hi : l ≠ i) (hj : l ≠ j) :
    (addLink G i j).neighborFinset l = G.neighborFinset l := by
  ext a
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
  show (G ⊔ SimpleGraph.edge i j).Adj l a ↔ _
  rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  simp [hi, hj]

theorem degree_eq_card (G : SimpleGraph V) (v : V) :
    (G.degree v : ℝ) = ((G.neighborFinset v).card : ℝ) := by
  rw [SimpleGraph.card_neighborFinset_eq_degree]

/-- An agent without links gets `0`. -/
theorem utility_of_isolated {G : SimpleGraph V} [DecidableRel G.Adj] {i : V}
    (h : ∀ l, ¬ G.Adj i l) : utility G i = 0 := by
  unfold utility
  exact sum_eq_zero fun j hj => absurd ((G.mem_neighborFinset i j).1 hj) (h j)

/-- In a perfect matching every agent gets `3`. -/
theorem utility_of_matching {G : SimpleGraph V} [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v = 1) (i : V) : utility G i = 3 := by
  obtain ⟨p, hp⟩ := card_eq_one.1 ((SimpleGraph.card_neighborFinset_eq_degree G i).trans (hd i))
  unfold utility
  rw [hp, sum_singleton, hd i, hd p]
  norm_num

/-- **Gain from linking across pairs.** -/
theorem matching_gain {G : SimpleGraph V} (hd : ∀ v, G.degree v = 1) {i k : V} (hik : i ≠ k)
    (hn : ¬ G.Adj i k) : utility G i = 3 ∧ utility (addLink G i k) i = 13 / 4 := by
  obtain ⟨p, hp⟩ := card_eq_one.1 ((SimpleGraph.card_neighborFinset_eq_degree G i).trans (hd i))
  obtain ⟨q, hq⟩ := card_eq_one.1 ((SimpleGraph.card_neighborFinset_eq_degree G k).trans (hd k))
  have hpi : G.Adj i p := (G.mem_neighborFinset i p).1 (by rw [hp]; exact mem_singleton_self _)
  have hqk : G.Adj k q := (G.mem_neighborFinset k q).1 (by rw [hq]; exact mem_singleton_self _)
  have hpk : p ≠ k := fun h => hn (h ▸ hpi)
  have hpi' : p ≠ i := fun h => G.loopless.irrefl i (h ▸ hpi)
  have hqi : q ≠ i := fun h => hn (h ▸ hqk.symm)
  have hNi : (addLink G i k).neighborFinset i = {k, p} := by
    rw [nbr_addLink_self G hik, hp]
  have hNk : (addLink G i k).neighborFinset k = {i, q} := by
    rw [addLink_comm, nbr_addLink_self G hik.symm, hq]
  have hNp : (addLink G i k).neighborFinset p = G.neighborFinset p :=
    nbr_addLink_other G hpi' hpk
  have hdi : ((addLink G i k).degree i : ℝ) = 2 := by
    rw [degree_eq_card, hNi, card_pair hpk.symm]; norm_num
  have hdk : ((addLink G i k).degree k : ℝ) = 2 := by
    rw [degree_eq_card, hNk, card_pair hqi.symm]; norm_num
  have hdp : ((addLink G i k).degree p : ℝ) = 1 := by
    rw [degree_eq_card, hNp, ← degree_eq_card, hd p]; norm_num
  refine ⟨utility_of_matching hd i, ?_⟩
  · unfold utility
    rw [hNi, sum_pair hpk.symm, hdi, hdk, hdp]
    norm_num

/-- **A perfect matching with two unlinked agents is not pairwise stable.** -/
theorem matching_not_stable {G : SimpleGraph V} (hd : ∀ v, G.degree v = 1) {i k : V}
    (hik : i ≠ k) (hn : ¬ G.Adj i k) : ¬ IsPairwiseStable G := fun h => by
  have h1 := matching_gain hd hik hn
  have h2 := matching_gain hd hik.symm (fun h => hn h.symm)
  rw [addLink_comm] at h2
  have := h.2 i k hik hn (by rw [h1.1, h1.2]; norm_num)
  rw [h2.1, h2.2] at this
  norm_num at this

/-- **With at least four agents no perfect matching is pairwise stable.** -/
theorem matching_not_stable_of_card {G : SimpleGraph V} (hd : ∀ v, G.degree v = 1)
    (hcard : 4 ≤ Fintype.card V) : ¬ IsPairwiseStable G := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i⟩ := this
  obtain ⟨p, hp⟩ := card_eq_one.1 ((SimpleGraph.card_neighborFinset_eq_degree G i).trans (hd i))
  have hpos : 0 < ((univ.erase i).erase p).card := by
    have h1 := card_erase_le (s := univ.erase i) (a := p)
    have h2 : ((univ.erase i).erase p).card ≥ (univ.erase i).card - 1 := by
      have := pred_card_le_card_erase (s := univ.erase i) (a := p); omega
    rw [card_erase_of_mem (mem_univ i), card_univ] at h2
    omega
  obtain ⟨k, hk⟩ := card_pos.1 hpos
  have hki : k ≠ i := (mem_erase.1 (mem_erase.1 hk).2).1
  have hkp : k ≠ p := (mem_erase.1 hk).1
  refine matching_not_stable hd hki.symm fun hik => hkp ?_
  have : k ∈ G.neighborFinset i := (G.mem_neighborFinset i k).2 hik
  rw [hp] at this
  exact mem_singleton.1 this

/-- **Efficient networks are not pairwise stable** (at least four agents, a
perfect matching exists). -/
theorem efficient_not_stable
    (hex : ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), ∀ i, H.degree i = 1)
    (hcard : 4 ≤ Fintype.card V) {G : SimpleGraph V}
    (heff : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], value H ≤ value G) :
    ¬ IsPairwiseStable G :=
  matching_not_stable_of_card ((efficient_iff G hex).1 heff) hcard

/-- **Non-vacuity**: with two agents the single link is pairwise stable. -/
theorem pair_stable : IsPairwiseStable (pairs 1) := by
  have hcases : ∀ a b : Fin 1 × Fin 2, a ≠ b → (pairs 1).Adj a b := by
    intro a b hab
    refine ⟨Subsingleton.elim _ _, fun h => hab (Prod.ext (Subsingleton.elim _ _) h)⟩
  constructor
  · intro i j hij
    have hempty : ((pairs 1).deleteEdges {s(i, j)}).neighborFinset i = ∅ := by
      ext l
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
        Set.mem_singleton_iff, notMem_empty, iff_false, not_and, not_not]
      intro hil
      have hl : l = j := by
        obtain ⟨-, h1⟩ := hil
        obtain ⟨-, h2⟩ := hij
        apply Prod.ext (Subsingleton.elim _ _)
        revert h1 h2
        generalize i.2 = a; generalize l.2 = x; generalize j.2 = y
        fin_cases a <;> fin_cases x <;> fin_cases y <;> simp
      rw [hl]
    have hiso : ∀ l, ¬ ((pairs 1).deleteEdges {s(i, j)}).Adj i l := fun l hl => by
      have := (SimpleGraph.mem_neighborFinset _ i l).2 hl
      rw [hempty] at this; exact notMem_empty _ this
    have h0 := utility_of_isolated hiso
    have h3 := utility_of_matching (pairs_degree 1) i
    convert (show (0 : ℝ) ≤ 3 by norm_num) using 1
    · convert h0
    · convert h3
  · intro i j hij hn
    exact absurd (hcases i j hij) hn

end CoAuthor

end Econ
