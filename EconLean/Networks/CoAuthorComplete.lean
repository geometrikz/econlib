/-
# The co-author model: the complete network is stable but inefficient

Reference. M. O. Jackson and A. Wolinsky (1996), "A Strategic Model of Social
and Economic Networks", *JET* 71(1), §4 (the co-author model); M. O. Jackson
(2008), *Social and Economic Networks*, §6.3 (cited descriptively; result
numbers not checked against the text).

Same model as `CoAuthor.lean` and `CoAuthorStability.lean`, with `n = |V|`.

**Results.**
* `utility_top`: in the complete network (`n ≥ 2`) each agent gets
  `2 + 1/(n − 1)`.
* `utility_top_delete_le`: after deleting one of its links an agent gets at
  most `2` (only the bound is stated; the value is `2` if `n ≥ 3` and `0` if
  `n = 2`).
* `top_stable`: the complete network is pairwise stable, for every `n`.
* `value_top`, `value_top_lt`: its value is `n (2 + 1/(n − 1))`, below the
  efficient value `3n` when `n ≥ 3`; `top_not_efficient`: so when a perfect
  matching exists and `n ≥ 3`, the complete network is pairwise stable but
  not efficient. (The perfect-matching hypothesis is only a convenient
  sufficient condition; for odd `n ≥ 3` other networks, e.g. a path on three
  agents, also beat the complete network, which is not formalized.)
-/
module

public import EconLean.Networks.CoAuthorStability

@[expose] public section

noncomputable section

namespace Econ

namespace CoAuthor

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

theorem nbr_top (i : V) : (⊤ : SimpleGraph V).neighborFinset i = univ.erase i := by
  ext l
  rw [SimpleGraph.mem_neighborFinset, mem_erase, SimpleGraph.top_adj]
  simp [ne_comm]

theorem deg_top (i : V) :
    ((⊤ : SimpleGraph V).degree i : ℝ) = (Fintype.card V : ℝ) - 1 := by
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨i⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, nbr_top, card_erase_of_mem (mem_univ i),
    card_univ, Nat.cast_sub h1, Nat.cast_one]

/-- **Utility in the complete network**: `2 + 1/(n − 1)`. -/
theorem utility_top (h2 : 2 ≤ Fintype.card V) (i : V) :
    utility (⊤ : SimpleGraph V) i = 2 + 1 / ((Fintype.card V : ℝ) - 1) := by
  have hb : (1 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast h2
    linarith
  unfold utility
  simp only [deg_top]
  rw [sum_const, nbr_top, card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  field_simp
  ring

theorem nbr_del_self {i j : V} :
    ((⊤ : SimpleGraph V).deleteEdges {s(i, j)}).neighborFinset i = (univ.erase i).erase j := by
  ext l
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj,
    mem_erase, mem_erase, Set.mem_singleton_iff, Sym2.congr_right]
  simp only [mem_univ, and_true]
  tauto

theorem nbr_del_other {i j l : V} (hi : l ≠ i) (hj : l ≠ j) :
    ((⊤ : SimpleGraph V).deleteEdges {s(i, j)}).neighborFinset l = univ.erase l := by
  ext m
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj,
    mem_erase, Set.mem_singleton_iff, Sym2.eq_iff]
  simp [hi, hj, ne_comm]

/-- **Deleting a link from the complete network**: utility at most `2`. -/
theorem utility_top_delete_le {i j : V} (hij : i ≠ j) :
    utility ((⊤ : SimpleGraph V).deleteEdges {s(i, j)}) i ≤ 2 := by
  set D := (⊤ : SimpleGraph V).deleteEdges {s(i, j)}
  have h2 : 2 ≤ Fintype.card V := by
    rw [← card_univ]
    exact (card_pair hij).symm.le.trans (card_le_card (subset_univ _))
  have hb : (D.degree i : ℝ) + 1 = (Fintype.card V : ℝ) - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, nbr_del_self,
      card_erase_of_mem (mem_erase.2 ⟨Ne.symm hij, mem_univ j⟩),
      card_erase_of_mem (mem_univ i), card_univ,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card V - 1), Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hdl : ∀ l ∈ D.neighborFinset i, (D.degree l : ℝ) = (Fintype.card V : ℝ) - 1 := by
    intro l hl
    rw [nbr_del_self] at hl
    have hlj := (mem_erase.1 hl).1
    have hli := (mem_erase.1 (mem_erase.1 hl).2).1
    rw [← SimpleGraph.card_neighborFinset_eq_degree, nbr_del_other hli hlj,
      card_erase_of_mem (mem_univ l), card_univ, Nat.cast_sub (by omega), Nat.cast_one]
  unfold utility
  rw [sum_congr rfl fun l hl => by rw [hdl l hl], sum_const,
    SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  set a := (D.degree i : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  rcases ha.eq_or_lt with h0 | h0
  · rw [← h0]; norm_num
  · rw [← hb]
    have : a * (1 / a + 1 / (a + 1) + 1 / (a * (a + 1))) = 2 := by
      field_simp
      ring
    rw [this]

/-- **The complete network is pairwise stable.** -/
theorem top_stable : IsPairwiseStable (⊤ : SimpleGraph V) := by
  refine ⟨fun i j hij => ?_, fun i j hij hn => absurd hij hn⟩
  have h2 : 2 ≤ Fintype.card V := by
    rw [← card_univ]
    exact (card_pair hij).symm.le.trans (card_le_card (subset_univ _))
  have h := utility_top_delete_le hij
  have hb : 0 < 1 / ((Fintype.card V : ℝ) - 1) := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast h2
    apply div_pos one_pos; linarith
  have hlt : utility ((⊤ : SimpleGraph V).deleteEdges {s(i, j)}) i
      < utility (⊤ : SimpleGraph V) i := by
    rw [utility_top h2]; linarith
  convert hlt.le

/-- **Value of the complete network.** -/
theorem value_top (h2 : 2 ≤ Fintype.card V) :
    value (⊤ : SimpleGraph V) = Fintype.card V * (2 + 1 / ((Fintype.card V : ℝ) - 1)) := by
  unfold value
  rw [sum_congr rfl fun i _ => utility_top h2 i, sum_const, card_univ, nsmul_eq_mul]

/-- **The complete network is below the efficient value** when `n ≥ 3`. -/
theorem value_top_lt (h3 : 3 ≤ Fintype.card V) :
    value (⊤ : SimpleGraph V) < 3 * Fintype.card V := by
  rw [value_top (by omega)]
  have hn : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast h3
  have h1 : 1 / ((Fintype.card V : ℝ) - 1) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  nlinarith

/-- **Stable but not efficient**: with `n ≥ 3` and a perfect matching, some
network has a higher value than the (pairwise stable) complete network. -/
theorem top_not_efficient (h3 : 3 ≤ Fintype.card V)
    (hex : ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), ∀ i, H.degree i = 1) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), value (⊤ : SimpleGraph V) < value H := by
  obtain ⟨H, inst, hH⟩ := hex
  exact ⟨H, inst, (value_eq_iff H).2 hH ▸ value_top_lt h3⟩

end CoAuthor

end Econ
