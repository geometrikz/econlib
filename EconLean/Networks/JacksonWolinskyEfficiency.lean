/-
# Jackson–Wolinsky: the star is efficient for intermediate costs

Reference. M. O. Jackson and A. Wolinsky (1996), "A Strategic Model of Social
and Economic Networks", *JET* 71, §3, Proposition 1(ii); M. O. Jackson (2008),
*Social and Economic Networks*, §6.3 (cited descriptively; result numbers not
checked against the text).

Same symmetric connections model as `JacksonWolinsky.lean`, with
`0 ≤ δ ≤ 1`. JW Proposition 1(ii): if `δ − δ² < c < δ + (n − 2)δ²/2`, the
star is the unique efficient network. This file proves the efficiency part
and the first half of uniqueness.

**Method.** Write `a = c + δ² − δ` and let `rᵢ` be the number of agents other
than `i` that `i` is connected to. Each linked pair yields `δ − c` per
endpoint and each other connected pair at most `δ²`, so
`value G ≤ δ² ∑ rᵢ − 2a·#links` (`value_le_links`). Choosing a root in each
component (its smallest agent), every non-root agent has a neighbour closer to
the root, which gives an injection from non-roots to links
(`card_nonroots_le`), and the number of roots is `∑ᵢ 1/(rᵢ + 1)`
(`sum_inv_comp`). The per-agent bound `δ² r − 2a + 2a/(r + 1)` is convex in
`r` and, under the cost bounds, largest at `r = n − 1`, where the total is the
star's value.

**Results.**
* `value_le_star`: if `δ − δ² ≤ c ≤ δ + (n − 2)δ²/2`, every network has value
  at most that of the star: the star is efficient.
* `value_lt_star_of_not_reachable`: if `δ − δ² ≤ c < δ + (n − 2)δ²/2`, every
  network with two unconnected agents has strictly lower value than the star.
* `efficient_spanning_tree`: if `δ − δ² < c < δ + (n − 2)δ²/2`, every network
  with value at least the star's connects all agents and has exactly `n − 1`
  links. By `value_le_star` these are exactly the efficient networks, so every
  efficient network is a spanning tree.

Not yet formalized: that the efficient spanning tree must be a star (JW's
uniqueness claim also needs every non-linked pair to be at distance two; for
`n = 4` the path is a spanning tree strictly worse than the star),
and JW Proposition 1(iii) (the empty network is uniquely efficient for high
costs).
-/
module

public import EconLean.Networks.JacksonWolinskyUnique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

noncomputable section

namespace Econ

namespace JacksonWolinsky

open SimpleGraph Finset

open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-! ### Components and roots -/

/-- The agents `i` is connected to (including `i`). -/
def comp (i : Fin n) : Finset (Fin n) := univ.filter (G.Reachable i)

/-- Number of agents other than `i` that `i` is connected to. -/
def reachCount (i : Fin n) : ℕ := ((univ.erase i).filter (G.Reachable i)).card

theorem mem_comp_self (i : Fin n) : i ∈ comp G i := by simp [comp]

theorem card_comp (i : Fin n) : (comp G i).card = reachCount G i + 1 := by
  unfold reachCount comp
  rw [filter_erase, card_erase_of_mem (by simp)]
  have : 0 < (univ.filter (G.Reachable i)).card := card_pos.2 ⟨i, by simp⟩
  omega

theorem reachCount_le (i : Fin n) : reachCount G i ≤ n - 1 := by
  unfold reachCount
  refine (card_filter_le _ _).trans ?_
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem comp_eq {i j : Fin n} (h : G.Reachable i j) : comp G i = comp G j := by
  ext k
  simp only [comp, mem_filter, mem_univ, true_and]
  exact ⟨fun hk => h.symm.trans hk, fun hk => h.trans hk⟩

/-- The root of `i`'s component: its smallest agent. -/
def root (i : Fin n) : Fin n := (comp G i).min' ⟨i, mem_comp_self G i⟩

theorem reach_root (i : Fin n) : G.Reachable i (root G i) := by
  exact (mem_filter.1 (min'_mem (comp G i) ⟨i, mem_comp_self G i⟩)).2

theorem root_eq {i j : Fin n} (h : G.Reachable i j) : root G i = root G j := by
  have hc := comp_eq G h
  apply le_antisymm
  · apply min'_le; rw [hc]; exact min'_mem _ _
  · apply min'_le; rw [← hc]; exact min'_mem _ _

theorem root_root (i : Fin n) : root G (root G i) = root G i :=
  (root_eq G (reach_root G i)).symm

/-- Distance to the root. -/
def dRoot (i : Fin n) : ℕ := G.dist i (root G i)

theorem exists_step {i : Fin n} (hi : root G i ≠ i) :
    ∃ p, G.Adj i p ∧ dRoot G p < dRoot G i := by
  obtain ⟨w, hw⟩ := (reach_root G i).exists_walk_length_eq_dist
  unfold dRoot
  have hrp : ∀ p, G.Adj i p → root G p = root G i := fun p h => (root_eq G h.reachable).symm
  generalize hr : root G i = ρ at w hw hi hrp
  cases w with
  | nil => exact absurd rfl hi
  | cons h q =>
    refine ⟨_, h, ?_⟩
    rw [hrp _ h, ← hw, Walk.length_cons]
    exact Nat.lt_succ_of_le (dist_le q)

/-- **At least one link per non-root agent.** -/
theorem card_nonroots_le :
    (univ.filter fun i => root G i ≠ i).card ≤ G.edgeFinset.card := by
  have hex : ∀ i ∈ univ.filter (fun i => root G i ≠ i), ∃ p, G.Adj i p ∧ dRoot G p < dRoot G i :=
    fun i hi => exists_step G (mem_filter.1 hi).2
  choose! par hpar using hex
  refine card_le_card_of_injOn (fun i => s(i, par i)) (fun i hi => ?_) (fun i hi j hj he => ?_)
  · exact mem_coe.2 (mem_edgeFinset.2 (hpar i hi).1)
  · rcases Sym2.eq_iff.1 he with ⟨h, -⟩ | ⟨h1, h2⟩
    · exact h
    · exfalso
      have a := (hpar i hi).2
      have b := (hpar j hj).2
      rw [h2] at a
      rw [← h1] at b
      omega

/-- **Counting components**: `∑ᵢ 1/(rᵢ + 1)` is the number of roots. -/
theorem sum_inv_comp :
    ∑ i, (1 : ℝ) / (comp G i).card = (univ.filter fun i => root G i = i).card := by
  set R := univ.filter fun i => root G i = i
  have hmaps : ∀ i ∈ (univ : Finset (Fin n)), root G i ∈ R := fun i _ => by
    simp [R, root_root]
  have h1 : ∀ i, (1 : ℝ) / (comp G i).card = 1 / (comp G (root G i)).card := fun i => by
    rw [comp_eq G (reach_root G i)]
  rw [sum_congr rfl fun i _ => h1 i]
  rw [← sum_fiberwise_of_maps_to' hmaps (fun ρ => (1 : ℝ) / (comp G ρ).card)]
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun ρ hρ => ?_
  have hρ' : root G ρ = ρ := (mem_filter.1 hρ).2
  have hfib : (univ.filter fun i => root G i = ρ) = comp G ρ := by
    ext i
    simp only [comp, mem_filter, mem_univ, true_and]
    constructor
    · intro h; rw [← h]; exact (reach_root G i).symm
    · intro h; rw [← root_eq G h, hρ']
  rw [hfib, sum_const, nsmul_eq_mul]
  have : (0 : ℝ) < (comp G ρ).card := by exact_mod_cast card_pos.2 ⟨ρ, mem_comp_self G ρ⟩
  field_simp
  simp

/-! ### The value bound -/

/-- **Per-agent bound**: `uᵢ ≤ rᵢ δ² − dᵢ (c + δ² − δ)`. -/
theorem utility_le_reach {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : Fin n) :
    utility G δ c i ≤ (reachCount G i : ℝ) * δ ^ 2 - (G.degree i : ℝ) * (c + δ ^ 2 - δ) := by
  have hle : ∀ j ∈ univ.erase i, pay G δ c i j ≤
      (if G.Reachable i j then δ ^ 2 else 0) - (if G.Adj i j then c + δ ^ 2 - δ else 0) := by
    intro j hj
    have hji := (mem_erase.1 hj).1
    by_cases ha : G.Adj i j
    · simp only [pay_of_adj ha, ha.reachable, ha, ite_true]; linarith
    · simp only [ha, ite_false, sub_zero]
      by_cases hr : G.Reachable i j
      · simp only [hr, ite_true]; exact pay_le hδ0 hδ1 hji.symm ha
      · simp only [hr, ite_false]; exact (pay_unreach hr).le
  refine (sum_le_sum hle).trans (le_of_eq ?_)
  rw [sum_sub_distrib, sum_ite, sum_ite, sum_const_zero, sum_const_zero, add_zero, add_zero,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hdeg : ((univ.erase i).filter (G.Adj i)).card = G.degree i := by
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext j
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨h.ne.symm, h⟩⟩
  rw [hdeg]
  rfl

/-- **Value bound in terms of links**: `value G ≤ δ² ∑ rᵢ − 2(c + δ² − δ)·#links`. -/
theorem value_le_links {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    value G δ c ≤ δ ^ 2 * ∑ i, (reachCount G i : ℝ) -
      2 * (c + δ ^ 2 - δ) * G.edgeFinset.card := by
  refine (sum_le_sum fun i _ => utility_le_reach G hδ0 hδ1 i).trans (le_of_eq ?_)
  have hd : ∑ i, (G.degree i : ℝ) = 2 * G.edgeFinset.card := by
    exact_mod_cast sum_degrees_eq_twice_card_edges G
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, hd]
  ring

/-- The per-agent bound `δ² r − 2a + 2a/(r + 1)` is largest at `r = N − 1`. -/
theorem term_le {δ a r N : ℝ} (ha : 0 ≤ a) (hr0 : 0 ≤ r) (hrN : r ≤ N - 1)
    (hb : 2 * a ≤ N * δ ^ 2) :
    δ ^ 2 * r - 2 * a + 2 * a / (r + 1) ≤ δ ^ 2 * (N - 1) - 2 * a + 2 * a / N := by
  have hN : 0 < N := by linarith
  have e : 2 * a / (r + 1) - 2 * a / N = (N - 1 - r) * (2 * a / (N * (r + 1))) := by
    field_simp; ring
  have hq : 2 * a / (N * (r + 1)) ≤ δ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg δ]
  have := mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ N - 1 - r)
  linarith

theorem term_lt {δ a r N : ℝ} (ha : 0 ≤ a) (hr0 : 0 ≤ r) (hrN : r < N - 1)
    (hb : 2 * a < N * δ ^ 2) :
    δ ^ 2 * r - 2 * a + 2 * a / (r + 1) < δ ^ 2 * (N - 1) - 2 * a + 2 * a / N := by
  have hN : 0 < N := by linarith
  have e : 2 * a / (r + 1) - 2 * a / N = (N - 1 - r) * (2 * a / (N * (r + 1))) := by
    field_simp; ring
  have hq : 2 * a / (N * (r + 1)) < δ ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [sq_nonneg δ]
  have := mul_lt_mul_of_pos_left hq (by linarith : 0 < N - 1 - r)
  linarith

/-- The bound with one link per non-root agent, written agent by agent. -/
theorem bound_eq (δ a : ℝ) :
    δ ^ 2 * ∑ i, (reachCount G i : ℝ) - 2 * a * (univ.filter fun i => root G i ≠ i).card =
      ∑ i, (δ ^ 2 * (reachCount G i : ℝ) - 2 * a + 2 * a / ((reachCount G i : ℝ) + 1)) := by
  have hc : (univ.filter fun i => root G i = i).card +
      (univ.filter fun i => root G i ≠ i).card = n := by
    simpa using card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i => root G i = i)
  have hR := sum_inv_comp G
  simp_rw [card_comp] at hR
  push_cast at hR
  have hNR : ((univ.filter fun i => root G i ≠ i).card : ℝ) =
      n - (univ.filter fun i => root G i = i).card := by
    have : ((univ.filter fun i => root G i = i).card : ℝ) +
        (univ.filter fun i => root G i ≠ i).card = n := by exact_mod_cast hc
    linarith
  have e : ∀ i, δ ^ 2 * (reachCount G i : ℝ) - 2 * a + 2 * a / ((reachCount G i : ℝ) + 1) =
      δ ^ 2 * (reachCount G i : ℝ) - 2 * a + 2 * a * (1 / ((reachCount G i : ℝ) + 1)) :=
    fun i => by ring
  have s1 : ∑ i, 2 * a * (1 / ((reachCount G i : ℝ) + 1)) =
      2 * a * ∑ i, 1 / ((reachCount G i : ℝ) + 1) := by rw [mul_sum]
  have s2 : ∑ _i : Fin n, 2 * a = n * (2 * a) := by simp
  have s3 : ∑ i, δ ^ 2 * (reachCount G i : ℝ) = δ ^ 2 * ∑ i, (reachCount G i : ℝ) := by
    rw [mul_sum]
  rw [sum_congr rfl fun i _ => e i, sum_add_distrib, sum_sub_distrib, s1, s2, s3, hR, hNR]
  ring

theorem nonroot_bound_le {δ c : ℝ} (o : Fin n) (h1 : δ - δ ^ 2 ≤ c)
    (h2 : c ≤ δ + ((n : ℝ) - 2) * δ ^ 2 / 2) :
    δ ^ 2 * ∑ i, (reachCount G i : ℝ) -
      2 * (c + δ ^ 2 - δ) * (univ.filter fun i => root G i ≠ i).card ≤
      value (star o) δ c := by
  rw [bound_eq, value_star]
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast o.pos
  refine (sum_le_sum fun i _ => term_le (N := n) (by linarith) (Nat.cast_nonneg _) ?_
    (by linarith)).trans (le_of_eq ?_)
  · have := reachCount_le G i
    have : ((reachCount G i : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_sub (by exact_mod_cast hn)] at this
    simpa using this
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

/-- **JW Proposition 1(ii), efficiency**: if `δ − δ² ≤ c ≤ δ + (n − 2)δ²/2`,
no network has higher value than the star. -/
theorem value_le_star {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (h1 : δ - δ ^ 2 ≤ c)
    (h2 : c ≤ δ + ((n : ℝ) - 2) * δ ^ 2 / 2) (o : Fin n) :
    value G δ c ≤ value (star o) δ c := by
  have hE : ((univ.filter fun i => root G i ≠ i).card : ℝ) ≤ G.edgeFinset.card := by
    exact_mod_cast card_nonroots_le G
  have A := value_le_links G (c := c) hδ0 hδ1
  have B := nonroot_bound_le G o h1 h2
  have := mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ 2 * (c + δ ^ 2 - δ))
  linarith

/-- **Efficient networks are connected**: if `c < δ + (n − 2)δ²/2`, any network
with two unconnected agents is strictly worse than the star. -/
theorem value_lt_star_of_not_reachable {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h1 : δ - δ ^ 2 ≤ c) (h2 : c < δ + ((n : ℝ) - 2) * δ ^ 2 / 2) (o : Fin n)
    {i j : Fin n} (hij : ¬ G.Reachable i j) :
    value G δ c < value (star o) δ c := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast o.pos
  have hE : ((univ.filter fun i => root G i ≠ i).card : ℝ) ≤ G.edgeFinset.card := by
    exact_mod_cast card_nonroots_le G
  refine (value_le_links G hδ0 hδ1).trans_lt (lt_of_le_of_lt (b := δ ^ 2 * ∑ i,
    (reachCount G i : ℝ) - 2 * (c + δ ^ 2 - δ) * (univ.filter fun i => root G i ≠ i).card)
    (by linarith [mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ 2 * (c + δ ^ 2 - δ))]) ?_)
  rw [bound_eq, value_star]
  have hrle : ∀ k, (reachCount G k : ℝ) ≤ n - 1 := fun k => by
    have : ((reachCount G k : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast reachCount_le G k
    rw [Nat.cast_sub (by exact_mod_cast hn)] at this
    simpa using this
  have hlt : (reachCount G i : ℝ) < n - 1 := by
    have hji : j ≠ i := fun h => hij (h ▸ Reachable.refl _)
    have : reachCount G i < n - 1 := by
      have hlt := card_lt_card (filter_ssubset.2 ⟨j, mem_erase.2 ⟨hji, mem_univ _⟩, hij⟩)
      unfold reachCount
      rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hlt
    have : ((reachCount G i : ℕ) : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rwa [Nat.cast_sub (by exact_mod_cast hn), Nat.cast_one] at this
  calc ∑ k, (δ ^ 2 * (reachCount G k : ℝ) - 2 * (c + δ ^ 2 - δ) +
        2 * (c + δ ^ 2 - δ) / ((reachCount G k : ℝ) + 1))
      < ∑ _k : Fin n, (δ ^ 2 * (n - 1) - 2 * (c + δ ^ 2 - δ) + 2 * (c + δ ^ 2 - δ) / n) :=
        sum_lt_sum (fun k _ => term_le (by linarith) (Nat.cast_nonneg _) (hrle k) (by linarith))
          ⟨i, mem_univ _, term_lt (by linarith) (Nat.cast_nonneg _) hlt (by linarith)⟩
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring

/-- **Efficient networks are spanning trees**: if `δ − δ² < c < δ + (n − 2)δ²/2`,
every network with value at least the star's (by `value_le_star`, exactly the
efficient networks) connects all agents and has exactly `n − 1` links. -/
theorem efficient_spanning_tree {δ c : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h1 : δ - δ ^ 2 < c) (h2 : c < δ + ((n : ℝ) - 2) * δ ^ 2 / 2) (o : Fin n)
    (hG : value (star o) δ c ≤ value G δ c) :
    (∀ i j, G.Reachable i j) ∧ G.edgeFinset.card = n - 1 := by
  have hconn : ∀ i j, G.Reachable i j := fun i j => by
    by_contra h
    exact absurd hG (not_le.2 (value_lt_star_of_not_reachable G hδ0 hδ1 h1.le h2 o h))
  refine ⟨hconn, ?_⟩
  -- one root
  have hR : (univ.filter fun i => root G i = i) = {root G o} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h; rw [← h, root_eq G (hconn i o)]
    · intro h; rw [h, root_root]
  have hc : (univ.filter fun i => root G i = i).card +
      (univ.filter fun i => root G i ≠ i).card = n := by
    simpa using card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i => root G i = i)
  rw [hR, card_singleton] at hc
  have hge := card_nonroots_le G
  have hle : G.edgeFinset.card ≤ (univ.filter fun i => root G i ≠ i).card := by
    by_contra hlt
    push Not at hlt
    have hE : ((univ.filter fun i => root G i ≠ i).card : ℝ) + 1 ≤ G.edgeFinset.card := by
      exact_mod_cast hlt
    have A := value_le_links G (c := c) hδ0 hδ1
    have B := nonroot_bound_le G o h1.le h2.le
    have := mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ 2 * (c + δ ^ 2 - δ))
    linarith
  omega

end JacksonWolinsky

end Econ
