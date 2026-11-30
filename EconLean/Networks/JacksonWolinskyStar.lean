/-
# Jackson–Wolinsky: the star is the unique efficient network for intermediate costs

Reference. M. O. Jackson and A. Wolinsky (1996), "A Strategic Model of Social
and Economic Networks", *JET* 71, §3, Proposition 1(ii); M. O. Jackson (2008),
*Social and Economic Networks*, §6.3 (cited descriptively; result numbers not
checked against the text).

Same symmetric connections model as `JacksonWolinsky.lean`.
`JacksonWolinskyEfficiency.lean` showed that for
`δ − δ² < c < δ + (n − 2)δ²/2` the star is efficient and every efficient
network is a spanning tree. Here, with `δ < 1`, every efficient network is a
star. (JW assume `0 < δ < 1`; the statements allow `δ = 0`, where the cost
conditions cannot hold, so that case is vacuous.)

**Method.**
* `utility_slack`: the per-agent bound of `JacksonWolinskyEfficiency.lean`
  loses `δ² − δ^{d(i,j)}` for each unlinked pair at distance `d(i, j)`. So in
  an efficient network every unlinked pair is at distance exactly two
  (`efficient_common_neighbour`); this needs `δ < 1` (at `δ = 1` every
  spanning tree has the same value).
* `star_of_tree`: an acyclic network in which any two unlinked agents have a
  common neighbour is a star (an efficient network is connected with `n − 1`
  links, hence acyclic). Take an agent `o` of maximal degree. If some `v` were
  not linked to `o`, with common neighbour `w`, then `w` has degree at least
  two, hence so does `o`; a second neighbour of `o` gives a walk from `o` to
  `w` avoiding the link `ow`, so that link would not be a bridge. A link `uv`
  avoiding `o` is not a bridge either (walk `u o v`).

**Results.**
* `efficient_is_star`: if `0 ≤ δ < 1` and `δ − δ² < c < δ + (n − 2)δ²/2`,
  every network with value at least the star's is a star.
* `efficient_iff_star` (JW Proposition 1(ii)): under the same conditions,
  with `n ≥ 1`, a network is efficient iff it is a star.
-/
module

public import EconLean.Networks.JacksonWolinskyHighCost
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

noncomputable section

namespace Econ

namespace JacksonWolinsky

open SimpleGraph Finset

open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- **The per-agent bound with slack** for one unlinked connected pair. -/
theorem utility_slack {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {i j : Fin n} (hji : j ≠ i)
    (hn : ¬ G.Adj i j) (hr : G.Reachable i j) :
    utility G δ c i + (δ ^ 2 - pay G δ c i j) ≤
      (reachCount G i : ℝ) * δ ^ 2 - (G.degree i : ℝ) * (c + δ ^ 2 - δ) := by
  set B : Fin n → ℝ := fun k =>
    (if G.Reachable i k then δ ^ 2 else 0) - (if G.Adj i k then c + δ ^ 2 - δ else 0)
  have hle : ∀ k ∈ univ.erase i, pay G δ c i k ≤ B k := by
    intro k hk
    have hki := (mem_erase.1 hk).1
    by_cases ha : G.Adj i k
    · simp only [B, pay_of_adj ha, ha.reachable, ha, ite_true]; linarith
    · simp only [B, ha, ite_false, sub_zero]
      by_cases hr : G.Reachable i k
      · simp only [hr, ite_true]; exact pay_le hδ0 hδ1 hki.symm ha
      · simp only [hr, ite_false]; exact (pay_unreach hr).le
  have hsum : ∑ k ∈ univ.erase i, B k =
      (reachCount G i : ℝ) * δ ^ 2 - (G.degree i : ℝ) * (c + δ ^ 2 - δ) := by
    simp only [B]
    rw [sum_sub_distrib, sum_ite, sum_ite, sum_const_zero, sum_const_zero, add_zero, add_zero,
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hdeg : ((univ.erase i).filter (G.Adj i)).card = G.degree i := by
      rw [← card_neighborFinset_eq_degree]
      congr 1
      ext k
      simp only [mem_filter, mem_erase, mem_univ, and_true, mem_neighborFinset]
      exact ⟨fun h => h.2, fun h => ⟨h.ne.symm, h⟩⟩
    rw [hdeg]
    rfl
  have hj : j ∈ univ.erase i := mem_erase.2 ⟨hji, mem_univ _⟩
  have hBj : B j = δ ^ 2 := by simp [B, hr, hn]
  have hsingle := single_le_sum (f := fun k => B k - pay G δ c i k)
    (fun k hk => sub_nonneg.2 (hle k hk)) hj
  rw [sum_sub_distrib, hsum, hBj] at hsingle
  unfold utility
  linarith

/-- **Efficient networks have diameter two**: if `0 ≤ δ < 1`,
`δ − δ² < c < δ + (n − 2)δ²/2` and `G` has value at least the star's, any two
distinct unlinked agents have a common neighbour. -/
theorem efficient_common_neighbour {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h1 : δ - δ ^ 2 < c) (h2 : c < δ + ((n : ℝ) - 2) * δ ^ 2 / 2) (o : Fin n)
    (hG : value (star o) δ c ≤ value G δ c) {i j : Fin n} (hij : i ≠ j) (hn : ¬ G.Adj i j) :
    ∃ w, G.Adj i w ∧ G.Adj w j := by
  obtain ⟨hconn, -⟩ := efficient_spanning_tree G hδ0 hδ1.le h1 h2 o hG
  have hr := hconn i j
  -- the value bound with slack
  have hE : ((univ.filter fun i => root G i ≠ i).card : ℝ) ≤ G.edgeFinset.card := by
    exact_mod_cast card_nonroots_le G
  have hR : ∑ k, ((reachCount G k : ℝ) * δ ^ 2 - (G.degree k : ℝ) * (c + δ ^ 2 - δ)) =
      δ ^ 2 * ∑ k, (reachCount G k : ℝ) - 2 * (c + δ ^ 2 - δ) * G.edgeFinset.card := by
    have hd : ∑ k, (G.degree k : ℝ) = 2 * G.edgeFinset.card := by
      exact_mod_cast sum_degrees_eq_twice_card_edges G
    rw [sum_sub_distrib, ← sum_mul, ← sum_mul, hd]
    ring
  have hval : value G δ c + (δ ^ 2 - pay G δ c i j) ≤
      ∑ k, ((reachCount G k : ℝ) * δ ^ 2 - (G.degree k : ℝ) * (c + δ ^ 2 - δ)) := by
    unfold value
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)]
    have := utility_slack G (c := c) hδ0 hδ1.le hij.symm hn hr
    have := sum_le_sum fun k (_ : k ∈ univ.erase i) => utility_le_reach G (c := c) hδ0 hδ1.le k
    linarith
  have B := nonroot_bound_le G o h1.le h2.le
  have := mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ 2 * (c + δ ^ 2 - δ))
  have hpay : δ ^ 2 ≤ pay G δ c i j := by linarith
  -- so the distance is at most two
  have hpay' : pay G δ c i j = δ ^ G.dist i j := by simp [pay, benefit, hr, hn]
  have hδpos : 0 < δ := by
    by_contra h0
    have : δ = 0 := le_antisymm (not_lt.1 h0) hδ0
    subst this
    have : (0 : ℝ) ≤ ((n : ℝ) - 2) * 0 ^ 2 / 2 := by simp
    linarith
  have hd2 : G.dist i j ≤ 2 := by
    by_contra hd
    push Not at hd
    have : δ ^ G.dist i j ≤ δ ^ 3 := pow_le_pow_of_le_one hδ0 hδ1.le hd
    have : δ ^ 3 < δ ^ 2 := by
      have : δ ^ 3 = δ ^ 2 * δ := by ring
      rw [this]; exact mul_lt_of_lt_one_right (by positivity) hδ1
    linarith
  have hd0 : G.dist i j ≠ 0 := fun h => hij (hr.dist_eq_zero_iff.1 h)
  have hd1 : G.dist i j ≠ 1 := fun h => hn (dist_eq_one_iff_adj.1 h)
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hp2 : p.length = 2 := by omega
  cases p with
  | nil => simp at hp2
  | cons h q =>
    cases q with
    | nil => simp at hp2
    | cons h' q' =>
      cases q' with
      | nil => exact ⟨_, h, h'⟩
      | cons _ _ => simp [Walk.length_cons] at hp2

/-- A link is not a bridge if its endpoints are joined by another route. -/
theorem not_bridge {G : SimpleGraph (Fin n)} (hA : G.IsAcyclic) {u v : Fin n} (huv : G.Adj u v)
    (h : (G.deleteEdges {s(u, v)}).Reachable u v) : False :=
  isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 hA huv) h

theorem sym2_ne {a b u v x : Fin n} (hx : x = a ∨ x = b) (hxu : x ≠ u) (hxv : x ≠ v) :
    s(a, b) ≠ s(u, v) := by
  intro h
  have : x ∈ s(a, b) := Sym2.mem_iff.2 hx
  rw [h, Sym2.mem_iff] at this
  tauto

theorem del_adj {G : SimpleGraph (Fin n)} {a b u v : Fin n} (hab : G.Adj a b)
    (hne : s(a, b) ≠ s(u, v)) : (G.deleteEdges {s(u, v)}).Adj a b := by
  simp [deleteEdges_adj, hab, hne]

/-- **A tree of diameter two is a star.** -/
theorem star_of_tree {G : SimpleGraph (Fin n)} (hA : G.IsAcyclic) (o₀ : Fin n)
    (hcn : ∀ i j, i ≠ j → ¬ G.Adj i j → ∃ w, G.Adj i w ∧ G.Adj w j) :
    ∃ o, G = star o := by
  obtain ⟨o, -, ho⟩ := exists_max_image univ (fun i => G.degree i) ⟨o₀, mem_univ _⟩
  -- every other agent is linked to `o`
  have hall : ∀ v, v ≠ o → G.Adj o v := by
    intro v hvo
    by_contra hov
    obtain ⟨w, how, hwv⟩ := hcn o v hvo.symm hov
    have hdw : 2 ≤ G.degree w := by
      rw [← card_neighborFinset_eq_degree]
      have hsub : ({o, v} : Finset (Fin n)) ⊆ G.neighborFinset w := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · simpa using how.symm
        · simpa using hwv
      have := card_le_card hsub
      rwa [card_pair hvo.symm] at this
    have hdo : 1 < (G.neighborFinset o).card := by
      rw [card_neighborFinset_eq_degree]; have := ho w (mem_univ _); omega
    obtain ⟨u, hu, huw⟩ := exists_mem_ne hdo w
    rw [mem_neighborFinset] at hu
    have huo : u ≠ o := hu.ne.symm
    have hwo : w ≠ o := how.ne.symm
    have hvw : v ≠ w := hwv.ne.symm
    have huv : u ≠ v := fun h => hov (h ▸ hu)
    apply not_bridge hA how
    by_cases hadj : G.Adj u v
    · exact (del_adj hu (sym2_ne (x := u) (Or.inr rfl) huo huw)).reachable.trans
        ((del_adj hadj (sym2_ne (x := u) (Or.inl rfl) huo huw)).reachable.trans
          (del_adj hwv.symm (sym2_ne (x := v) (Or.inl rfl) hvo hvw)).reachable)
    · obtain ⟨x, hux, hxv⟩ := hcn u v huv hadj
      exact (del_adj hu (sym2_ne (x := u) (Or.inr rfl) huo huw)).reachable.trans
        ((del_adj hux (sym2_ne (x := u) (Or.inl rfl) huo huw)).reachable.trans
          ((del_adj hxv (sym2_ne (x := v) (Or.inr rfl) hvo hvw)).reachable.trans
            (del_adj hwv.symm (sym2_ne (x := v) (Or.inl rfl) hvo hvw)).reachable))
  refine ⟨o, ?_⟩
  ext a b
  rw [star_adj]
  constructor
  · intro hab
    refine ⟨hab.ne, ?_⟩
    by_contra hno
    push Not at hno
    apply not_bridge hA hab
    exact (del_adj (hall a hno.1).symm (sym2_ne (x := o) (Or.inr rfl) hno.1.symm
      hno.2.symm)).reachable.trans
      (del_adj (hall b hno.2) (sym2_ne (x := o) (Or.inl rfl) hno.1.symm hno.2.symm)).reachable
  · rintro ⟨hne, rfl | rfl⟩
    · exact hall b hne.symm
    · exact (hall a hne).symm

/-- **Efficient networks are stars**: if `0 ≤ δ < 1` and
`δ − δ² < c < δ + (n − 2)δ²/2`, every network with value at least the star's
is a star. -/
theorem efficient_is_star {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h1 : δ - δ ^ 2 < c) (h2 : c < δ + ((n : ℝ) - 2) * δ ^ 2 / 2) (o : Fin n)
    (hG : value (star o) δ c ≤ value G δ c) : ∃ o', G = star o' := by
  obtain ⟨hconn, hE⟩ := efficient_spanning_tree G hδ0 hδ1.le h1 h2 o hG
  have hT : G.IsTree := by
    have : Nonempty (Fin n) := ⟨o⟩
    rw [isTree_iff_connected_and_card]
    refine ⟨⟨fun i j => hconn i j⟩, ?_⟩
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, hE, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    have := o.pos
    omega
  exact star_of_tree hT.isAcyclic o fun i j hij hn =>
    efficient_common_neighbour G hδ0 hδ1 h1 h2 o hG hij hn

/-- **JW Proposition 1(ii)**: if `0 ≤ δ < 1` and `δ − δ² < c < δ + (n − 2)δ²/2`
(and `n ≥ 1`), a network is efficient iff it is a star. -/
theorem efficient_iff_star {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h1 : δ - δ ^ 2 < c) (h2 : c < δ + ((n : ℝ) - 2) * δ ^ 2 / 2) (hn : 0 < n) :
    (∀ G' : SimpleGraph (Fin n), value G' δ c ≤ value G δ c) ↔ ∃ o, G = star o := by
  constructor
  · intro h
    exact efficient_is_star G hδ0 hδ1 h1 h2 ⟨0, hn⟩ (h _)
  · rintro ⟨o, rfl⟩ G'
    exact value_le_star G' hδ0 hδ1.le h1.le h2.le o

end JacksonWolinsky

end Econ
