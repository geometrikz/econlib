/-
# The friendship paradox: your friends have more friends than you do

References. S. L. Feld (1991), "Why Your Friends Have More Friends Than You
Do", *American Journal of Sociology* 96(6); M. O. Jackson (2008), *Social and
Economic Networks*, §4.2 (cited descriptively; result numbers not checked).

**Setting.** A finite simple graph `G` on `n` agents with degrees `dᵢ`.

**Results.**
* `friendship_paradox`: `(∑ dᵢ)² ≤ n ∑ dᵢ²`. Equivalently, when there is at
  least one link, the average degree of a *friend* (pick a link end uniformly
  at random: mean `∑ dᵢ² / ∑ dᵢ`) is at least the average degree `∑ dᵢ / n`.
* `friendship_paradox_eq_iff`: equality holds iff all agents have the same
  degree (the graph is regular), via the identity `card_mul_sum_sq_sub`.
* `friends_mean_ge`: the per-person version: summing, over agents, the
  average degree of their friends (`friendMean i = (∑_{j ∼ i} dⱼ) / dᵢ`,
  `0` for isolated agents) gives at least `∑ dᵢ`; so if no agent is isolated,
  the average over people of "my friends' average degree" is at least the
  average degree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace Econ

namespace FriendshipParadox

open Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree as a real number. -/
def d (i : V) : ℝ := G.degree i

/-- Average degree of `i`'s friends (`0` if `i` has none). -/
def friendMean (i : V) : ℝ := (∑ j ∈ G.neighborFinset i, d G j) / d G i

/-- **The friendship paradox** (link-sampling form). -/
theorem friendship_paradox : (∑ i, d G i) ^ 2 ≤ Fintype.card V * ∑ i, d G i ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := d G)
  simpa using this

/-- The variance identity behind the equality case. -/
theorem card_mul_sum_sq_sub (x : V → ℝ) :
    2 * (Fintype.card V * ∑ i, x i ^ 2 - (∑ i, x i) ^ 2) = ∑ i, ∑ j, (x i - x j) ^ 2 := by
  have h : ∀ i j, (x i - x j) ^ 2 = x i ^ 2 + x j ^ 2 - 2 * (x i * x j) := fun i j => by ring
  simp only [h, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, ← sum_mul, sq]
  ring

/-- **Equality in the friendship paradox** iff the graph is regular. -/
theorem friendship_paradox_eq_iff :
    (∑ i, d G i) ^ 2 = Fintype.card V * ∑ i, d G i ^ 2 ↔ ∀ i j, G.degree i = G.degree j := by
  have hid := card_mul_sum_sq_sub (d G)
  constructor
  · intro h i j
    have h0 : ∑ i, ∑ j, (d G i - d G j) ^ 2 = 0 := by rw [← hid, ← h]; ring
    have hall := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _).1
      h0 i (mem_univ i)
    have := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 hall j (mem_univ j)
    have : d G i = d G j := by nlinarith [sq_nonneg (d G i - d G j)]
    unfold d at this
    exact_mod_cast this
  · intro h
    have h0 : ∑ i, ∑ j, (d G i - d G j) ^ 2 = 0 :=
      sum_eq_zero fun i _ => sum_eq_zero fun j _ => by simp [d, h i j]
    linarith

/-- **The per-person friendship paradox**. -/
theorem friends_mean_ge : ∑ i, d G i ≤ ∑ i, friendMean G i := by
  have hpos : ∀ i j, G.Adj i j → 0 < d G i := fun i j h => by
    unfold d
    exact_mod_cast G.degree_pos_iff_exists_adj i |>.2 ⟨j, h⟩
  have hfm : ∀ i, friendMean G i = ∑ j, if G.Adj i j then d G j / d G i else 0 := by
    intro i
    unfold friendMean
    rw [Finset.sum_div, SimpleGraph.neighborFinset_eq_filter, sum_filter]
  have hdeg : ∀ i, d G i = ∑ j, if G.Adj i j then (1 : ℝ) else 0 := by
    intro i
    unfold d
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      ← sum_boole]
  have hswap : (∑ i, ∑ j, if G.Adj i j then d G j / d G i else 0) =
      ∑ i, ∑ j, if G.Adj i j then d G i / d G j else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [G.adj_comm]
  have hpt : ∀ i j, (2 : ℝ) * (if G.Adj i j then 1 else 0) ≤
      (if G.Adj i j then d G j / d G i else 0) + (if G.Adj i j then d G i / d G j else 0) := by
    intro i j
    by_cases h : G.Adj i j
    · simp only [h, ↓reduceIte, mul_one]
      have hi := hpos i j h
      have hj := hpos j i h.symm
      rw [div_add_div _ _ hi.ne' hj.ne', le_div_iff₀ (mul_pos hi hj)]
      nlinarith [sq_nonneg (d G i - d G j)]
    · simp [h]
  have htot : 2 * ∑ i, d G i ≤ 2 * ∑ i, friendMean G i := by
    calc 2 * ∑ i, d G i = ∑ i, ∑ j, 2 * (if G.Adj i j then (1 : ℝ) else 0) := by
          simp only [hdeg, mul_sum]
      _ ≤ ∑ i, ∑ j, ((if G.Adj i j then d G j / d G i else 0) +
            (if G.Adj i j then d G i / d G j else 0)) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => hpt i j
      _ = 2 * ∑ i, friendMean G i := by
          simp only [sum_add_distrib]
          rw [← hswap]
          simp only [hfm]
          ring
  linarith

end FriendshipParadox

end Econ
