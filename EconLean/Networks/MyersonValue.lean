/-
# Allocation rules on networks: equal bonding pins down the rule

References. R. Myerson (1977), "Graphs and Cooperation in Games", *Mathematics
of Operations Research* 2(3); M. O. Jackson and A. Wolinsky (1996), "A
Strategic Model of Social and Economic Networks", *JET* 71(1), §5 (cited
descriptively; result numbers not checked against the text).

**Setting.** Agents `V` (finite). A *value function* `v g C` gives the value
that the agents in the component `C` of network `g` produce. An *allocation
rule* `Y g i` gives agent `i`'s payoff in network `g`.
* `ComponentBalanced v Y`: in every network the payoffs of each component sum
  to that component's value (`comp g i` is the component of `i`).
* `EqualBonding Y` (Myerson's fairness): for every link `ij`, deleting it
  changes `i`'s and `j`'s payoffs by the same amount.

**Results.**
* `unique`: two allocation rules that are both component balanced (for the
  same `v`) and satisfy equal bonding coincide on every network. This is the
  uniqueness half of the Myerson-value characterization (Myerson 1977; JW
  Theorem 4). It holds for any `v`: `v g C` may depend on all of `g`, and no
  component additivity is assumed.
* `linkSplit`: when the value of a component is half the number of link ends
  in it (each link worth `1`), the rule "`i` gets half its number of links"
  is component balanced and satisfies equal bonding (`linkSplit_balanced`,
  `linkSplit_bonding`), so the hypotheses are satisfiable, and by `unique` it
  is the only such rule (`linkSplit_unique`).

Not formalized: existence in general (the Myerson value, the Shapley value of
the graph-restricted game).
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Econ

namespace NetworkAllocation

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The component of `i` in `g`. -/
def comp (g : SimpleGraph V) (i : V) : Finset V := univ.filter (g.Reachable i)

/-- Component balance. -/
def ComponentBalanced (v : SimpleGraph V → Finset V → ℝ) (Y : SimpleGraph V → V → ℝ) :
    Prop :=
  ∀ g i, ∑ j ∈ comp g i, Y g j = v g (comp g i)

/-- Equal bonding (fairness). -/
def EqualBonding (Y : SimpleGraph V → V → ℝ) : Prop :=
  ∀ g i j, g.Adj i j →
    Y g i - Y (g.deleteEdges {s(i, j)}) i = Y g j - Y (g.deleteEdges {s(i, j)}) j

/-- Number of ordered adjacent pairs. -/
def adjCount (g : SimpleGraph V) : ℕ := (univ.filter fun p : V × V => g.Adj p.1 p.2).card

theorem adjCount_delete_lt {g : SimpleGraph V} {i j : V} (h : g.Adj i j) :
    adjCount (g.deleteEdges {s(i, j)}) < adjCount g := by
  unfold adjCount
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · refine ⟨(i, j), by simpa using h, ?_⟩
    simp
  · intro p hp
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.deleteEdges_adj] at hp ⊢
    exact hp.1

/-- **Uniqueness**: component balance and equal bonding determine the
allocation rule. -/
theorem unique {v : SimpleGraph V → Finset V → ℝ} {Y Y' : SimpleGraph V → V → ℝ}
    (hb : ComponentBalanced v Y) (he : EqualBonding Y)
    (hb' : ComponentBalanced v Y') (he' : EqualBonding Y') : Y = Y' := by
  suffices h : ∀ n, ∀ g, adjCount g = n → Y g = Y' g from funext fun g => h _ g rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hg
    have hadj : ∀ a b, g.Adj a b → Y g a - Y' g a = Y g b - Y' g b := by
      intro a b hab
      have hd := ih _ (hg ▸ adjCount_delete_lt hab) _ rfl
      have h1 := he g a b hab
      have h2 := he' g a b hab
      rw [hd] at h1
      linarith
    have hreach : ∀ a b, g.Reachable a b → Y g a - Y' g a = Y g b - Y' g b := by
      intro a b hab
      rw [SimpleGraph.reachable_iff_reflTransGen] at hab
      induction hab with
      | refl => rfl
      | @tail c d _ hcd ih => exact ih.trans (hadj c d hcd)
    funext i
    have h1 := hb g i
    have h2 := hb' g i
    have hsum : ∑ j ∈ comp g i, (Y g j - Y' g j) = 0 := by
      rw [sum_sub_distrib, h1, h2, sub_self]
    have hconst : ∑ j ∈ comp g i, (Y g j - Y' g j) = (comp g i).card * (Y g i - Y' g i) := by
      rw [show ∑ j ∈ comp g i, (Y g j - Y' g j) = ∑ _j ∈ comp g i, (Y g i - Y' g i) from
        sum_congr rfl fun j hj => (hreach i j (mem_filter.1 hj).2).symm, sum_const,
        nsmul_eq_mul]
    have hpos : (0 : ℝ) < (comp g i).card := by
      exact_mod_cast card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, SimpleGraph.Reachable.refl i⟩⟩
    have : (comp g i).card * (Y g i - Y' g i) = 0 := hconst ▸ hsum
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hpos.ne'
    · linarith

/-- Each link worth `1`: a component is worth half its link ends, i.e. its
number of links (on a set that is not a component this also counts half of
each link leaving it; only components are used). -/
def linkValue (g : SimpleGraph V) (C : Finset V) : ℝ :=
  ∑ i ∈ C, (Nat.card (g.neighborSet i) : ℝ) / 2

/-- The rule "`i` gets half its number of links". -/
def linkSplit (g : SimpleGraph V) (i : V) : ℝ := (Nat.card (g.neighborSet i) : ℝ) / 2

theorem linkSplit_balanced : ComponentBalanced (V := V) linkValue linkSplit :=
  fun _ _ => rfl

theorem degree_delete {g : SimpleGraph V} {i j : V} (h : g.Adj i j) :
    ((g.deleteEdges {s(i, j)}).degree i : ℝ) + 1 = g.degree i := by
  have hN : (g.deleteEdges {s(i, j)}).neighborFinset i = (g.neighborFinset i).erase j := by
    ext l
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, mem_erase,
      SimpleGraph.mem_neighborFinset, Set.mem_singleton_iff, Sym2.congr_right]
    tauto
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    hN]
  exact_mod_cast card_erase_add_one ((g.mem_neighborFinset i j).2 h)

theorem degree_delete_right {g : SimpleGraph V} {i j : V} (h : g.Adj i j) :
    ((g.deleteEdges {s(i, j)}).degree j : ℝ) + 1 = g.degree j := by
  have hN : (g.deleteEdges {s(i, j)}).neighborFinset j = (g.neighborFinset j).erase i := by
    ext l
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, mem_erase,
      SimpleGraph.mem_neighborFinset, Set.mem_singleton_iff,
      show s(i, j) = s(j, i) from Sym2.eq_swap, Sym2.congr_right]
    tauto
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    hN]
  exact_mod_cast card_erase_add_one ((g.mem_neighborFinset j i).2 h.symm)

theorem linkSplit_bonding : EqualBonding (V := V) linkSplit := by
  intro g i j h
  unfold linkSplit
  have hi := degree_delete h
  have hj := degree_delete_right h
  simp only [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  linarith

/-- **The link-splitting rule is the unique component balanced rule with
equal bonding** for the link-counting value function. -/
theorem linkSplit_unique {Y : SimpleGraph V → V → ℝ} (hb : ComponentBalanced linkValue Y)
    (he : EqualBonding Y) : Y = linkSplit :=
  unique hb he linkSplit_balanced linkSplit_bonding

end NetworkAllocation

end Econ
