/-
# Homophily: the cross-group-edge test and the Coleman index

References. D. Easley and J. Kleinberg (2010), *Networks, Crowds, and Markets*, §4.1
(the homophily test); J. S. Coleman (1958), "Relational Analysis: The Study of Social
Organizations with Survey Methods", *Human Organization* 17(4); S. Currarini,
M. O. Jackson and P. Pin (2009), "An Economic Model of Friendship: Homophily, Minorities,
and Segregation", *Econometrica* 77(4) (cited descriptively; result numbers not checked).

**Setting.** A finite simple graph `G` on agents `V`. Each agent is independently of
type `true` with probability `p` and `false` with probability `1 - p`; `weight p x` is
the probability of the type profile `x : V → Bool`.

**Results.**
* `weight_nonneg`, `sum_weight`: for `0 ≤ p ≤ 1` the weights form a probability
  distribution on profiles (the sum identity holds for every real `p`).
* `prob_cross`: two distinct agents have different types with probability `2p(1 - p)`.
* `expected_cross` (the baseline of the homophily test): the expected number of
  cross-type links is `2p(1 - p) |E|`. A network shows homophily when it has
  significantly fewer cross-type links than this.
* The inbreeding-homophily index (Currarini–Jackson–Pin form of Coleman's index) of a
  group with population share `w < 1` whose members have a share `h` of same-type friends
  is `(h - w) / (1 - w)`. These are algebraic facts about the formula (`w`, `h` are not
  computed from `G` here): `coleman_le_one` (at most `1` when
  `h ≤ 1`, with `coleman_eq_one_iff`: equality iff all friends are same-type),
  `coleman_pos_iff` (positive iff `h > w`, i.e. inbreeding homophily),
  `coleman_eq_zero_iff` (zero iff `h = w`, the random-mixing baseline).
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace Econ

namespace Homophily

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Probability of type `b` for one agent. -/
def w1 (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- Probability of the type profile `x` (independent types). -/
def weight (p : ℝ) (x : V → Bool) : ℝ := ∏ k, w1 p (x k)

omit [DecidableEq V] in
theorem weight_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : V → Bool) : 0 ≤ weight p x :=
  prod_nonneg fun k _ => by unfold w1; split_ifs <;> linarith

theorem sum_w1 (p : ℝ) : ∑ b : Bool, w1 p b = 1 := by simp [w1]

theorem sum_weight (p : ℝ) : ∑ x : V → Bool, weight p x = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun _ b => w1 p b)]
  simp [w1]

/-- Indicator of a Boolean as a real number. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

/-- Probability that `x i = true` and `x j = false`. -/
theorem prob_true_false (p : ℝ) {i j : V} (hij : i ≠ j) :
    ∑ x : V → Bool, weight p x * (ind (x i) * ind (!x j)) = p * (1 - p) := by
  let g : V → Bool → ℝ := fun k b =>
    w1 p b * (if k = i then ind b else 1) * (if k = j then ind (!b) else 1)
  have hx : ∀ x : V → Bool, weight p x * (ind (x i) * ind (!x j)) = ∏ k, g k (x k) := by
    intro x
    simp only [g, prod_mul_distrib, weight]
    rw [prod_ite_eq' univ i, prod_ite_eq' univ j]
    simp only [mem_univ, ↓reduceIte]
    ring
  have hs : ∀ k, ∑ b, g k b = (if k = i then p else 1) * (if k = j then 1 - p else 1) := by
    intro k
    by_cases hki : k = i
    · subst hki
      simp [g, hij, w1, ind]
    · by_cases hkj : k = j
      · subst hkj
        simp [g, hki, w1, ind]
      · simp [g, hki, hkj, w1]
  simp_rw [hx]
  rw [← Fintype.prod_sum g]
  simp_rw [hs]
  rw [prod_mul_distrib, prod_ite_eq' univ i, prod_ite_eq' univ j]
  simp

/-- Probability that `x i = false` and `x j = true`. -/
theorem prob_false_true (p : ℝ) {i j : V} (hij : i ≠ j) :
    ∑ x : V → Bool, weight p x * (ind (!x i) * ind (x j)) = (1 - p) * p := by
  have := prob_true_false p hij.symm
  rw [mul_comm (1 - p)] at *
  rw [← this]
  refine sum_congr rfl fun x _ => ?_
  ring

theorem ind_ne (a b : Bool) : ind (decide (a ≠ b)) = ind a * ind (!b) + ind (!a) * ind b := by
  cases a <;> cases b <;> simp [ind]

/-- **Two distinct agents have different types with probability `2p(1 - p)`.** -/
theorem prob_cross (p : ℝ) {i j : V} (hij : i ≠ j) :
    ∑ x : V → Bool, weight p x * ind (decide (x i ≠ x j)) = 2 * p * (1 - p) := by
  simp_rw [ind_ne, mul_add, sum_add_distrib, prob_true_false p hij, prob_false_true p hij]
  ring

/-- Number of ordered adjacent pairs with different types (twice the cross-type links). -/
def crossPairs (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Bool) : ℝ :=
  ∑ i, ∑ j, if G.Adj i j then ind (decide (x i ≠ x j)) else 0

/-- **The homophily baseline**: under independent types the expected number of
cross-type links is `2p(1 - p) |E|`. -/
theorem expected_cross (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) :
    (∑ x : V → Bool, weight p x * crossPairs G x) / 2 = 2 * p * (1 - p) * #G.edgeFinset := by
  have h1 : ∑ x : V → Bool, weight p x * crossPairs G x =
      ∑ i, ∑ j, if G.Adj i j then 2 * p * (1 - p) else 0 := by
    unfold crossPairs
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : G.Adj i j
    · simp only [hij, ↓reduceIte]
      exact prob_cross p hij.ne
    · simp [hij]
  rw [h1]
  have h2 : ∀ i, (∑ j, if G.Adj i j then 2 * p * (1 - p) else 0) =
      2 * p * (1 - p) * G.degree i := by
    intro i
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← G.card_neighborFinset_eq_degree]
    rw [SimpleGraph.neighborFinset_eq_filter]
    ring
  simp_rw [h2]
  rw [← mul_sum]
  have h3 := G.sum_degrees_eq_twice_card_edges
  have h4 : (∑ i, (G.degree i : ℝ)) = 2 * #G.edgeFinset := by exact_mod_cast h3
  rw [h4]
  ring

/-- The inbreeding-homophily index `(h - w) / (1 - w)`. -/
def coleman (w h : ℝ) : ℝ := (h - w) / (1 - w)

theorem coleman_le_one {w h : ℝ} (hw : w < 1) (hh : h ≤ 1) : coleman w h ≤ 1 := by
  unfold coleman
  rw [div_le_one (by linarith)]
  linarith

theorem coleman_eq_one_iff {w h : ℝ} (hw : w < 1) : coleman w h = 1 ↔ h = 1 := by
  unfold coleman
  rw [div_eq_one_iff_eq (by linarith)]
  constructor <;> intro h <;> linarith

theorem coleman_pos_iff {w h : ℝ} (hw : w < 1) : 0 < coleman w h ↔ w < h := by
  unfold coleman
  rw [div_pos_iff_of_pos_right (by linarith)]
  constructor <;> intro h <;> linarith

theorem coleman_eq_zero_iff {w h : ℝ} (hw : w < 1) : coleman w h = 0 ↔ h = w := by
  unfold coleman
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h) <;> linarith
  · intro h; left; linarith

end Homophily

end Econ
