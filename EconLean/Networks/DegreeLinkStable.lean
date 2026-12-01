/-
# Pairwise stable networks exist for three agents with degree-and-links utilities

References. M. O. Jackson and A. Watts (2001), "The Existence of Pairwise Stable
Networks", *Seoul J. Econ.* 14(3); M. O. Jackson and A. Watts (2002), "The
Evolution of Social and Economic Networks", *JET* 106(2) (cited descriptively; the result below is a small self-contained case
analysis, not a theorem quoted from these papers).

**Setting.** Agents `V` (finite). `degN g i` is the number of links of `i` and
`linkN g` the number of links of `g` (half the sum of degrees; `degN_eq` and
`linkN_eq` identify them with Mathlib's `degree` and `edgeFinset.card`). A
**degree-and-links utility** is `u g i = f (degN g i) (linkN g)` for some
`f : ℕ → ℕ → ℝ`: an agent cares only about how many links it has and how many
links there are in total.

**Result.** `exists_stable_three`: with three agents, every degree-and-links
utility has a pairwise stable network (one of: empty, a single link, a path,
the complete network). Contrast `ImprovingCycle.lean`, where a utility that
is not of this form (it depends on *which* agents are linked) admits none.
On three agents every utility invariant under relabelling agents is of this
form, but that identification is not formalized here.
-/
module

public import EconLean.Networks.ImprovingCycle
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section

namespace Econ

namespace NetworkFormation

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Number of links of `i`. -/
def degN (g : SimpleGraph V) (i : V) : ℕ := ∑ j, if g.Adj i j then 1 else 0

/-- Number of links of `g`. -/
def linkN (g : SimpleGraph V) : ℕ := (∑ i, degN g i) / 2

/-- The degree-and-links utility built from `f`. -/
def dlUtility (f : ℕ → ℕ → ℝ) (g : SimpleGraph V) (i : V) : ℝ := f (degN g i) (linkN g)

theorem degN_eq (g : SimpleGraph V) [DecidableRel g.Adj] (i : V) : degN g i = g.degree i := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    card_filter]
  unfold degN
  congr 1
  ext j
  split_ifs <;> simp_all

theorem linkN_eq (g : SimpleGraph V) [DecidableRel g.Adj] : linkN g = g.edgeFinset.card := by
  unfold linkN
  simp_rw [degN_eq g]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
  omega

/-- Evaluates degree-and-links utilities on explicit three-agent networks. -/
local macro "dl" : tactic => `(tactic| ((try simp only [dlUtility, degN, linkN,
  Fin.sum_univ_three] at *) <;> simp_all +decide [CoAuthor.addLink, SimpleGraph.deleteEdges_adj,
  SimpleGraph.edge_adj, SimpleGraph.sup_adj]))

/-- **Existence of a pairwise stable network** for three agents with a degree-and-links
utility. -/
theorem exists_stable_three (f : ℕ → ℕ → ℝ) :
    ∃ g : SimpleGraph (Fin 3), IsPairwiseStable (dlUtility f) g := by
  by_cases hA : f 1 1 ≤ f 0 0
  · refine ⟨⊥, fun i j h => absurd h (by simp), fun i j hne hn hi => ?_⟩
    fin_cases i <;> fin_cases j <;> dl <;> linarith
  push Not at hA
  by_cases hB : (f 0 1 < f 1 2 → f 2 2 < f 1 1) ∧ (f 1 1 < f 2 2 → f 1 2 < f 0 1)
  · refine ⟨SimpleGraph.edge 0 1, fun i j h => ?_, fun i j hne hn hi => ?_⟩ <;>
      fin_cases i <;> fin_cases j <;> dl <;> linarith
  have hB' : f 1 1 ≤ f 2 2 ∧ f 0 1 ≤ f 1 2 := by
    by_contra hc
    exact hB ⟨fun h => by contrapose! hc; exact ⟨hc, h.le⟩,
      fun h => by contrapose! hc; exact ⟨h.le, hc⟩⟩
  by_cases hC : f 2 3 ≤ f 1 2
  · refine ⟨SimpleGraph.edge 0 1 ⊔ SimpleGraph.edge 1 2, fun i j h => ?_,
      fun i j hne hn hi => ?_⟩ <;> fin_cases i <;> fin_cases j <;> dl <;> linarith
  push Not at hC
  refine ⟨⊤, fun i j h => ?_, fun i j hne hn hi => ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> dl <;> linarith

end NetworkFormation

end Econ
