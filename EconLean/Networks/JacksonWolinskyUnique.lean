/-
# Jackson–Wolinsky: the unique stable network for low costs, and no leaves for high costs

Reference. M. O. Jackson and A. Wolinsky (1996), "A Strategic Model of Social
and Economic Networks", *JET* 71, §3, Proposition 2; M. O. Jackson (2008),
*Social and Economic Networks*, §6.3 (cited descriptively; result numbers not
checked against the text).

Same symmetric connections model as `JacksonWolinsky.lean` (`n` agents, `i`
gets `δ^{d(i,j)}` from each agent `j` it is connected to and pays `c` per own
link). Throughout `0 ≤ δ ≤ 1` (JW assume `0 < δ < 1`).

**Results.**
* `benefit_mono`: adding links never lowers what `i` gets from `j`
  (distances can only shrink).
* `utility_add_ge`: adding a missing link `ij` raises `i`'s utility by at
  least `δ − δ² − c` (the direct gain `δ` replaces at most `δ²`).
* `stable_iff_top` (JW Proposition 2(i)): with `n ≥ 3` and `c < δ − δ²`, a
  network is pairwise stable iff it is the complete network.
* `leaf_gain`: if `i` has exactly one link, to `j`, then `j` strictly gains
  by cutting it when `c > δ` (`i` brings `j` only the direct benefit `δ`:
  no shortest path from `j` to anyone else runs through the leaf `i`).
* `stable_degree_ne_one` (JW Proposition 2(iii), in the form of Jackson
  2008): if `c > δ`, in every pairwise stable network every agent has either
  no links or at least two. JW's wording ("each player has at least two
  links" in a nonempty pairwise stable network) also excludes isolated
  agents; that stronger form, and JW's conclusion that such networks are
  inefficient, are not formalized.

Non-vacuity: for `c < δ − δ²` the complete network is pairwise stable
(`top_stable_iff`); for `c > δ` (indeed `c ≥ δ`) so is the empty network
(`bot_stable_iff`). Whether a nonempty pairwise stable network exists for
`c > δ` is not addressed, so for all the file shows the conclusion of
`stable_degree_ne_one` may only ever apply to the empty network.
`stable_iff_top` assumes `n ≥ 3` (inherited from `top_stable_iff`).
-/
module

public import EconLean.Networks.JacksonWolinsky

@[expose] public section

noncomputable section

namespace Econ

namespace JacksonWolinsky

open SimpleGraph Finset

open scoped Classical

variable {n : ℕ}

/-- **More links, weakly more benefit**: distances can only shrink. -/
theorem benefit_mono {G G' : SimpleGraph (Fin n)} (h : G ≤ G') {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (i j : Fin n) : benefit G δ i j ≤ benefit G' δ i j := by
  unfold benefit
  by_cases hr : G.Reachable i j
  · have hr' := hr.mono h
    simp only [hr, hr', ite_true]
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    have : G'.dist i j ≤ G.dist i j := by
      rw [← hp]; simpa using dist_le (p.mapLe h)
    exact pow_le_pow_of_le_one hδ0 hδ1 this
  · simp only [hr, ite_false]
    split_ifs <;> positivity

/-- **Adding a missing link** raises `i`'s utility by at least `δ − δ² − c`. -/
theorem utility_add_ge {G : SimpleGraph (Fin n)} {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {i j : Fin n} (hij : i ≠ j) (hn : ¬ G.Adj i j) :
    utility G δ c i + (δ - δ ^ 2 - c) ≤ utility (G ⊔ edge i j) δ c i := by
  rw [utility_split G δ c hij.symm, utility_split _ δ c hij.symm]
  have hadj : (G ⊔ edge i j).Adj i j := by simp [edge_adj, hij]
  rw [pay_of_adj hadj]
  have h1 := pay_le (c := c) hδ0 hδ1 hij hn
  have h2 : ∑ k ∈ (univ.erase i).erase j, pay G δ c i k ≤
      ∑ k ∈ (univ.erase i).erase j, pay (G ⊔ edge i j) δ c i k := by
    refine sum_le_sum fun k hk => ?_
    have hkj := (mem_erase.1 hk).1
    have hA : (G ⊔ edge i j).Adj i k ↔ G.Adj i k := by simp [edge_adj, hkj, hij]
    unfold pay
    rw [hA]
    linarith [benefit_mono (le_sup_left : G ≤ G ⊔ edge i j) hδ0 hδ1 i k]
  linarith

/-- **JW Proposition 2(i): low costs**. With at least three agents and
`c < δ − δ²`, the complete network is the unique pairwise stable network. -/
theorem stable_iff_top (hn : 3 ≤ n) {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : c < δ - δ ^ 2) (G : SimpleGraph (Fin n)) :
    IsPairwiseStable G δ c ↔ G = ⊤ := by
  constructor
  · intro hs
    ext i j
    simp only [top_adj]
    refine ⟨fun h => h.ne, fun hij => ?_⟩
    by_contra hn'
    have gi := utility_add_ge (c := c) hδ0 hδ1 hij hn'
    have gj := utility_add_ge (c := c) hδ0 hδ1 hij.symm (fun h => hn' h.symm)
    rw [edge_comm] at gj
    have := hs.2 i j hij hn' (by linarith)
    linarith
  · rintro rfl
    exact (top_stable_iff hn).2 h.le

/-- A path from `j` to `k ≠ i` never uses the link to a leaf `i` whose only
neighbour is `j`. -/
theorem path_avoids_leaf {G : SimpleGraph (Fin n)} {i j k : Fin n}
    (hi : ∀ w, G.Adj i w → w = j) (hki : k ≠ i) (p : G.Walk j k) (hp : p.IsPath) :
    s(j, i) ∉ p.edges := by
  cases p with
  | nil => simp
  | cons h q =>
    rename_i v
    rw [Walk.cons_isPath_iff] at hp
    simp only [Walk.edges_cons, List.mem_cons, not_or]
    refine ⟨fun he => ?_, fun he => hp.2 (Walk.fst_mem_support_of_mem_edges q he)⟩
    have hv : i = v := by
      rcases Sym2.eq_iff.1 he with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2
      · exact absurd h1 h.ne
    subst hv
    cases q with
    | nil => exact hki rfl
    | cons h' q' =>
      apply hp.2
      rw [hi _ h'] at q'
      simp only [Walk.support_cons, List.mem_cons]
      right
      rw [← hi _ h']
      exact Walk.start_mem_support _

/-- Cutting the link to a leaf `i` does not lower what `j` gets from any `k ≠ i`. -/
theorem benefit_delete_leaf {G : SimpleGraph (Fin n)} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {i j k : Fin n} (hi : ∀ w, G.Adj i w → w = j) (hki : k ≠ i) :
    benefit G δ j k ≤ benefit (G.deleteEdges {s(j, i)}) δ j k := by
  unfold benefit
  by_cases hr : G.Reachable j k
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    have hav := path_avoids_leaf hi hki p (p.isPath_of_length_eq_dist hp)
    have hr' : (G.deleteEdges {s(j, i)}).Reachable j k := ⟨p.toDeleteEdge _ hav⟩
    simp only [hr, hr', ite_true]
    have : (G.deleteEdges {s(j, i)}).dist j k ≤ G.dist j k := by
      rw [← hp]; simpa using dist_le (p.toDeleteEdge _ hav)
    exact pow_le_pow_of_le_one hδ0 hδ1 this
  · simp only [hr, ite_false]
    split_ifs <;> positivity

/-- **A leaf is not worth its link**: if `i`'s only link is to `j` and `c > δ`,
then `j` strictly gains by cutting it. -/
theorem leaf_gain {G : SimpleGraph (Fin n)} {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : δ < c) {i j : Fin n} (hij : G.Adj i j) (hi : ∀ w, G.Adj i w → w = j) :
    utility G δ c j < utility (G.deleteEdges {s(j, i)}) δ c j := by
  have hne : i ≠ j := hij.ne
  set G' := G.deleteEdges {s(j, i)}
  rw [utility_split G δ c hne, utility_split G' δ c hne, pay_of_adj hij.symm]
  have hu : ¬ G'.Reachable j i := by
    intro hr
    have := reach_closed (S := {a | a ≠ i}) (fun a b hab ha hb => by
      subst hb
      rw [deleteEdges_adj] at hab
      have := hi _ hab.1.symm
      subst this
      exact hab.2 (by simp)) (show j ∈ {a | a ≠ i} from hne.symm) hr
    exact this rfl
  rw [pay_unreach hu]
  have h2 : ∑ k ∈ (univ.erase j).erase i, pay G δ c j k ≤
      ∑ k ∈ (univ.erase j).erase i, pay G' δ c j k := by
    refine sum_le_sum fun k hk => ?_
    have hki := (mem_erase.1 hk).1
    have hA : G'.Adj j k ↔ G.Adj j k := by
      simp only [G', deleteEdges_adj, Set.mem_singleton_iff]
      constructor
      · exact fun h => h.1
      · intro hjk
        refine ⟨hjk, fun he => hki ?_⟩
        rcases Sym2.eq_iff.1 he with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact h2
        · exact absurd h1.symm hne
    unfold pay
    rw [hA]
    linarith [benefit_delete_leaf (k := k) hδ0 hδ1 hi hki]
  linarith

/-- **JW Proposition 2(iii): high costs**. If `c > δ`, in every pairwise
stable network every agent has no links or at least two. -/
theorem stable_degree_ne_one {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h : δ < c)
    {G : SimpleGraph (Fin n)} (hs : IsPairwiseStable G δ c) (i : Fin n) :
    G.degree i ≠ 1 := by
  intro hd
  obtain ⟨j, hj, huniq⟩ := degree_eq_one_iff_existsUnique_adj.1 hd
  have := hs.1 j i hj.symm
  linarith [leaf_gain hδ0 hδ1 h hj huniq]

end JacksonWolinsky

end Econ
