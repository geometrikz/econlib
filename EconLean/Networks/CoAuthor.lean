/-
# The co-author model: efficient networks are perfect matchings

Reference. M. O. Jackson and A. Wolinsky (1996), "A Strategic Model of Social
and Economic Networks", *JET* 71(1), §4 (the co-author model); M. O. Jackson
(2008), *Social and Economic Networks*, §6.3 (cited descriptively; result
numbers not checked against the text).

**Model.** Agents `V` (finite) are researchers; a link is a joint project.
With `nᵢ` the number of projects of `i`, agent `i`'s utility is
`uᵢ(g) = ∑_{j ∈ N(i)} (1/nᵢ + 1/nⱼ + 1/(nᵢ nⱼ))` (an isolated agent, with an
empty sum, gets `0`).
The value of a network is `∑ᵢ uᵢ`. A network is **efficient** if no network
on the same agents has a higher value.

**Results.**
* `value_eq`: the value is `2 #{i : nᵢ > 0} + ∑ᵢ (1/nᵢ) ∑_{j ∈ N(i)} 1/nⱼ`.
* `value_le`: every network has value at most `3 |V|`.
* `value_eq_iff`: the value equals `3 |V|` iff every agent has exactly one
  co-author (a perfect matching: `|V|/2` separate pairs).
* `efficient_iff`: if a perfect matching exists, a network is efficient iff
  it is a perfect matching (JW: with `n` even the efficient network is `n/2`
  separate pairs). On `2m` agents labelled `Fin m × Fin 2`, the network
  `pairs` is efficient (`pairs_efficient`) and the efficient networks are
  exactly the perfect matchings (`efficient_iff_of_fin_two`); the existence
  hypothesis is stated as such, not as `Even |V|`.
* `value_lt_of_odd`: with an odd number of agents no network reaches `3|V|`.

Not formalized: the efficient networks for odd `n`; JW's description of
pairwise stable networks (fully
intraconnected components of different sizes) and the resulting conflict
between stability and efficiency.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Econ

namespace CoAuthor

open Finset

variable {V : Type*} [Fintype V]

/-- Utility of `i`: `∑_{j ∈ N(i)} (1/nᵢ + 1/nⱼ + 1/(nᵢ nⱼ))`. -/
def utility (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : ℝ :=
  ∑ j ∈ G.neighborFinset i,
    (1 / (G.degree i : ℝ) + 1 / (G.degree j : ℝ) + 1 / ((G.degree i : ℝ) * G.degree j))

/-- Value of a network: total utility. -/
def value (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ := ∑ i, utility G i

/-- Indicator of being non-isolated. -/
def active (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : ℝ :=
  if G.degree i = 0 then 0 else 1

/-- Sum over neighbours of `1/nⱼ`. -/
def nbrInv (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : ℝ :=
  ∑ j ∈ G.neighborFinset i, 1 / (G.degree j : ℝ)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem deg_mul_inv (i : V) : (G.degree i : ℝ) * (1 / (G.degree i : ℝ)) = active G i := by
  unfold active
  split_ifs with h
  · simp [h]
  · have : (G.degree i : ℝ) ≠ 0 := by exact_mod_cast h
    field_simp

theorem degree_pos_of_adj {i j : V} (h : G.Adj i j) : 0 < G.degree j := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact card_pos.2 ⟨i, (G.mem_neighborFinset j i).2 h.symm⟩

theorem utility_eq (i : V) :
    utility G i = active G i + nbrInv G i + 1 / (G.degree i : ℝ) * nbrInv G i := by
  unfold utility nbrInv
  rw [sum_add_distrib, sum_add_distrib, sum_const, SimpleGraph.card_neighborFinset_eq_degree,
    nsmul_eq_mul, deg_mul_inv, mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => (one_div_mul_one_div _ _).symm

/-- Double counting: `∑ᵢ ∑_{j ∈ N(i)} f j = ∑ⱼ nⱼ f j`. -/
theorem sum_nbr (f : V → ℝ) :
    ∑ i, ∑ j ∈ G.neighborFinset i, f j = ∑ j, (G.degree j : ℝ) * f j := by
  have h : ∀ i, ∑ j ∈ G.neighborFinset i, f j = ∑ j, if G.Adj i j then f j else 0 :=
    fun i => by rw [G.neighborFinset_eq_filter, sum_filter]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← SimpleGraph.card_neighborFinset_eq_degree,
    G.neighborFinset_eq_filter]
  congr 3
  ext i
  simp [G.adj_comm]

theorem sum_nbrInv : ∑ i, nbrInv G i = ∑ i, active G i := by
  unfold nbrInv
  rw [sum_nbr]
  exact sum_congr rfl fun j _ => deg_mul_inv G j

theorem nbrInv_le_degree (i : V) : nbrInv G i ≤ G.degree i := by
  unfold nbrInv
  have := sum_le_card_nsmul (G.neighborFinset i) (fun j => 1 / (G.degree j : ℝ)) 1
    fun j hj => by
      have h1 : (1 : ℝ) ≤ G.degree j := by
        exact_mod_cast degree_pos_of_adj G ((G.mem_neighborFinset i j).1 hj)
      exact (div_le_one (by linarith)).2 h1
  simpa [SimpleGraph.card_neighborFinset_eq_degree] using this

theorem third_le (i : V) : 1 / (G.degree i : ℝ) * nbrInv G i ≤ active G i := by
  rw [← deg_mul_inv G i, mul_comm (G.degree i : ℝ)]
  exact mul_le_mul_of_nonneg_left (nbrInv_le_degree G i) (by positivity)

theorem active_le_one (i : V) : active G i ≤ 1 := by
  unfold active; split_ifs <;> norm_num

/-- **Value decomposition.** -/
theorem value_eq :
    value G = 2 * ∑ i, active G i + ∑ i, 1 / (G.degree i : ℝ) * nbrInv G i := by
  unfold value
  simp_rw [utility_eq]
  rw [sum_add_distrib, sum_add_distrib, sum_nbrInv]
  ring

/-- **The value of any network is at most `3 |V|`.** -/
theorem value_le : value G ≤ 3 * Fintype.card V := by
  rw [value_eq]
  have h1 : ∑ i, 1 / (G.degree i : ℝ) * nbrInv G i ≤ ∑ i, active G i :=
    sum_le_sum fun i _ => third_le G i
  have h2 : ∑ i, active G i ≤ Fintype.card V := by
    have := sum_le_sum fun i (_ : i ∈ univ) => active_le_one G i
    simpa [card_univ] using this
  linarith

/-- **Value `3 |V|` iff a perfect matching.** -/
theorem value_eq_iff : value G = 3 * Fintype.card V ↔ ∀ i, G.degree i = 1 := by
  constructor
  · intro hv
    rw [value_eq] at hv
    have h1 : ∑ i, 1 / (G.degree i : ℝ) * nbrInv G i ≤ ∑ i, active G i :=
      sum_le_sum fun i _ => third_le G i
    have hcard : ∑ i, (1 - active G i) = Fintype.card V - ∑ i, active G i := by
      rw [sum_sub_distrib]; simp [card_univ]
    have hA : ∑ i, (1 - active G i) = 0 := by
      have h2 : 0 ≤ ∑ i, (1 - active G i) :=
        sum_nonneg fun i _ => by linarith [active_le_one G i]
      linarith
    have hact : ∀ i, active G i = 1 := fun i => by
      have := (sum_eq_zero_iff_of_nonneg fun i _ => by linarith [active_le_one G i]).1 hA i
        (mem_univ i)
      linarith
    have hC : ∑ i, (active G i - 1 / (G.degree i : ℝ) * nbrInv G i) = 0 := by
      rw [sum_sub_distrib]
      have h2 : ∑ i, active G i = Fintype.card V := by
        simp [hact, card_univ]
      linarith
    have hthird : ∀ i, 1 / (G.degree i : ℝ) * nbrInv G i = 1 := fun i => by
      have := (sum_eq_zero_iff_of_nonneg fun i _ => by linarith [third_le G i]).1 hC i
        (mem_univ i)
      linarith [hact i]
    have hpos : ∀ i, G.degree i ≠ 0 := fun i h => by
      have := hact i; simp [active, h] at this
    -- every neighbour of anyone has degree one
    have hnbr : ∀ i, ∀ j ∈ G.neighborFinset i, G.degree j = 1 := by
      intro i
      have hd : (G.degree i : ℝ) ≠ 0 := by exact_mod_cast hpos i
      have hB : nbrInv G i = G.degree i := by
        have := hthird i
        field_simp at this
        linarith
      have hzero : ∑ j ∈ G.neighborFinset i, (1 - 1 / (G.degree j : ℝ)) = 0 := by
        rw [sum_sub_distrib, sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul,
          mul_one]
        unfold nbrInv at hB
        linarith
      intro j hj
      have hj1 : (1 : ℝ) ≤ G.degree j := by
        exact_mod_cast degree_pos_of_adj G ((G.mem_neighborFinset i j).1 hj)
      have h0 := (sum_eq_zero_iff_of_nonneg fun l hl => by
        have : (1 : ℝ) ≤ G.degree l := by
          exact_mod_cast degree_pos_of_adj G ((G.mem_neighborFinset i l).1 hl)
        have : 1 / (G.degree l : ℝ) ≤ 1 := (div_le_one (by linarith)).2 this
        linarith).1 hzero j hj
      have : 1 / (G.degree j : ℝ) = 1 := by linarith
      have : (G.degree j : ℝ) = 1 := by
        rw [div_eq_one_iff_eq (by linarith)] at this; exact this.symm
      exact_mod_cast this
    intro i
    obtain ⟨j, hj⟩ : (G.neighborFinset i).Nonempty := by
      rw [← card_pos, SimpleGraph.card_neighborFinset_eq_degree]
      exact Nat.pos_of_ne_zero (hpos i)
    exact hnbr j i ((G.mem_neighborFinset j i).2 ((G.mem_neighborFinset i j).1 hj).symm)
  · intro h
    unfold value utility
    have : ∀ i, ∑ j ∈ G.neighborFinset i,
        (1 / (G.degree i : ℝ) + 1 / (G.degree j : ℝ) + 1 / ((G.degree i : ℝ) * G.degree j))
          = 3 := fun i => by
      rw [sum_congr rfl fun j _ => by rw [h i, h j], sum_const,
        SimpleGraph.card_neighborFinset_eq_degree, h i]
      norm_num
    rw [sum_congr rfl fun i _ => this i, sum_const, card_univ, nsmul_eq_mul]
    ring

/-- **Efficient networks are perfect matchings** (when one exists). -/
theorem efficient_iff
    (hex : ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), ∀ i, H.degree i = 1) :
    (∀ (H : SimpleGraph V) [DecidableRel H.Adj], value H ≤ value G) ↔
      ∀ i, G.degree i = 1 := by
  constructor
  · intro h
    obtain ⟨H, _, hH⟩ := hex
    have h1 := h H
    rw [(value_eq_iff H).2 hH] at h1
    exact (value_eq_iff G).1 (le_antisymm (value_le G) h1)
  · intro hG H _
    rw [(value_eq_iff G).2 hG]
    exact value_le H

/-- **Odd numbers of agents**: no network reaches `3 |V|`. -/
theorem value_lt_of_odd (hodd : Odd (Fintype.card V)) : value G < 3 * Fintype.card V := by
  refine lt_of_le_of_ne (value_le G) fun he => ?_
  have hd := (value_eq_iff G).1 he
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hd, sum_const, card_univ, smul_eq_mul, mul_one] at hsum
  rw [hsum] at hodd
  exact Nat.not_even_iff_odd.2 hodd (even_two_mul _)

/-- The perfect matching on `Fin m × Fin 2`: `(a, 0)` and `(a, 1)` work together. -/
def pairs (m : ℕ) : SimpleGraph (Fin m × Fin 2) where
  Adj p q := p.1 = q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance (m : ℕ) : DecidableRel (pairs m).Adj := fun p q =>
  inferInstanceAs (Decidable (p.1 = q.1 ∧ p.2 ≠ q.2))

theorem pairs_degree (m : ℕ) (p : Fin m × Fin 2) : (pairs m).degree p = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_one]
  refine ⟨(p.1, 1 - p.2), ?_⟩
  ext q
  rw [SimpleGraph.mem_neighborFinset, mem_singleton]
  obtain ⟨a, x⟩ := p
  obtain ⟨b, y⟩ := q
  show a = b ∧ x ≠ y ↔ (b, y) = (a, 1 - x)
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, hxy⟩
    refine ⟨rfl, ?_⟩
    fin_cases x <;> fin_cases y <;> simp_all
  · rintro ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    fin_cases x <;> decide

/-- **The pairs network is efficient.** -/
theorem pairs_efficient (m : ℕ) (H : SimpleGraph (Fin m × Fin 2)) [DecidableRel H.Adj] :
    value H ≤ value (pairs m) := by
  rw [(value_eq_iff (pairs m)).2 (pairs_degree m)]
  exact value_le H

/-- With `2m` agents (`Fin m × Fin 2`) the efficient networks are exactly the
perfect matchings. -/
theorem efficient_iff_of_fin_two (m : ℕ) (G : SimpleGraph (Fin m × Fin 2)) [DecidableRel G.Adj] :
    (∀ (H : SimpleGraph (Fin m × Fin 2)) [DecidableRel H.Adj], value H ≤ value G) ↔
      ∀ i, G.degree i = 1 :=
  efficient_iff G ⟨pairs m, inferInstance, pairs_degree m⟩

end CoAuthor

end Econ
