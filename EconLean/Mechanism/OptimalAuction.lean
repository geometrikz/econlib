/-
# Myerson's revenue bound for auctions with many bidders (discrete types)

Discrete analogue, as an inequality, of Myerson (1981), *Optimal auction design*, Lemma 3
(revenue equals expected virtual surplus minus the lowest types' rents, hence revenue ≤
E[max(0, highest virtual value)]); MWG §23.F; discrete form as in
`Mechanism/OptimalMechanism.lean` (Elkind 2007). Finitely many symmetric bidders `B`, each with
a type `j < n` drawn independently with probabilities `f j > 0` (common across bidders) and
value `θ j`. The bound needs neither `θ` nondecreasing nor `∑ f = 1`: without normalization
every interim quantity is scaled by the same positive constant, which leaves IC and IR
unchanged, but then `virtualValue` is the textbook virtual value only when `∑ f = 1`
(`sum_profProb_filter` gives the probabilistic reading). A direct auction assigns each bidder
`b` a winning probability `Q b t` and a payment `P b t` at the type profile `t : B → Fin n`.

* `discInterimQ`, `discInterimP`: the interim winning probability and expected payment of bidder `b`
  with type `k`, i.e. the conditional expectations given `t b = k`.
* `IsBICAuction`, `IsIRAuction`: Bayesian IC and interim IR, every bidder's interim mechanism
  satisfies `IsICDiscrete` / `IsIRDiscrete`.
* `auctionRevenue_le_virtualSurplus` (**Myerson's bound**): expected revenue is at most the
  expected virtual surplus `E[∑_b Q_b(t) φ(t_b)]`, where `φ j = virtualWeight j / f j` is the
  discrete virtual value.
* `auctionRevenue_le_max_virtualValue`: if the object is allocated at most once
  (`Q ≥ 0`, `∑_b Q_b ≤ 1`), revenue is at most `E[max(0, max_b φ(t_b))]`.
* `sum_profProb_filter`: the marginal of the product distribution, used to interpret
  `discInterimQ` as a conditional expectation.

* `envelopeP_isIC`, `envelopeP_isIR`, `envelopeP_revenue` (single-agent building blocks for
  attainment): a nondecreasing allocation with envelope payments is IC and IR and earns
  exactly the expected virtual surplus.

Attainment (the virtual-surplus-maximizing auction with ex post envelope payments, under
regularity) is in `Mechanism/OptimalAuctionAttain.lean`; asymmetric bidders are in
`Mechanism/OptimalAuctionAsym.lean`. Not formalized: ironing.
-/
module

public import EconLean.Mechanism.OptimalMechanism
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace Econ

open Finset

variable {B : Type*} [Fintype B] [DecidableEq B] (n : ℕ) (θ f : ℕ → ℝ)

/-- Probability of the type profile `t` under independent draws from `f`. -/
def profProb (t : B → Fin n) : ℝ := ∏ b, f (t b)

/-- Interim winning probability of bidder `b` with type `k`: `E[Q_b(t) | t_b = k]`. -/
noncomputable def discInterimQ (Q : B → (B → Fin n) → ℝ) (b : B) (k : ℕ) : ℝ :=
  if h : k < n then
    (∑ t ∈ univ.filter (fun t : B → Fin n => t b = ⟨k, h⟩), profProb n f t * Q b t) / f k
  else 0

/-- Interim expected payment of bidder `b` with type `k`: `E[P_b(t) | t_b = k]`. -/
noncomputable def discInterimP (P : B → (B → Fin n) → ℝ) (b : B) (k : ℕ) : ℝ :=
  discInterimQ n f P b k

/-- **Bayesian incentive compatibility** of the auction `(Q, P)`. -/
def IsBICAuction (Q P : B → (B → Fin n) → ℝ) : Prop :=
  ∀ b, IsICDiscrete n θ (discInterimQ n f Q b) (discInterimP n f P b)

/-- **Interim individual rationality** of the auction `(Q, P)`. -/
def IsIRAuction (Q P : B → (B → Fin n) → ℝ) : Prop :=
  ∀ b, IsIRDiscrete n θ (discInterimQ n f Q b) (discInterimP n f P b)

/-- Expected revenue `E[∑_b P_b(t)]`. -/
def auctionRevenue (P : B → (B → Fin n) → ℝ) : ℝ :=
  ∑ t : B → Fin n, profProb n f t * ∑ b, P b t

/-- The discrete **virtual value** of type `j`. -/
noncomputable def virtualValue (j : ℕ) : ℝ := virtualWeight n θ f j / f j

variable {n θ f}

/-- The marginal of the product distribution: `P(t_b = k) = f k` when each `f` sums to one. -/
theorem sum_profProb_filter (hsum : ∑ j : Fin n, f j = 1) (b : B) (k : Fin n) :
    ∑ t ∈ univ.filter (fun t : B → Fin n => t b = k), profProb n f t = f k := by
  rw [sum_filter]
  set g : B → Fin n → ℝ := fun c a => if c = b then (if a = k then f a else 0) else f a
  have hg : ∀ t : B → Fin n, (if t b = k then profProb n f t else 0) = ∏ c, g c (t c) := by
    intro t
    rw [← prod_erase_mul _ _ (mem_univ b)]
    have he : ∏ c ∈ univ.erase b, g c (t c) = ∏ c ∈ univ.erase b, f (t c) :=
      prod_congr rfl fun c hc => by simp [g, ne_of_mem_erase hc]
    rw [he]
    by_cases h : t b = k
    · simp [g, h, profProb, ← prod_erase_mul _ _ (mem_univ b)]
    · simp [g, h]
  simp only [hg]
  rw [← Fintype.prod_sum g, ← prod_erase_mul _ _ (mem_univ b)]
  have he : ∏ c ∈ univ.erase b, ∑ a, g c a = 1 :=
    prod_eq_one fun c hc => by simp [g, ne_of_mem_erase hc, hsum]
  rw [he, one_mul]
  simp [g]

omit [Fintype B] [DecidableEq B] in
/-- Telescoping over an interval of types. -/
lemma sum_Ico_succ_sub (g : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ i ∈ Ico a b, (g (i + 1) - g i) = g b - g a := by
  rw [sum_Ico_eq_sub _ h, sum_range_sub, sum_range_sub]
  ring

/-- **Envelope payments**: type `k` pays `θ k q k` minus the rent floor, so every type's
payoff equals the rent implied by binding downward adjacent IC and zero rent at the bottom. -/
def envelopeP (θ q : ℕ → ℝ) (k : ℕ) : ℝ := θ k * q k - rentFloor θ q k

omit [Fintype B] [DecidableEq B] in
/-- Rent difference between two types as a sum over the types in between. -/
lemma rentFloor_sub {q : ℕ → ℝ} {a b : ℕ} (h : a ≤ b) :
    rentFloor θ q b - rentFloor θ q a = ∑ i ∈ Ico a b, (θ (i + 1) - θ i) * q i := by
  rw [rentFloor, rentFloor, sum_Ico_eq_sub _ h]

omit [Fintype B] [DecidableEq B] in
/-- **Monotone allocation + envelope payments ⟹ IC** (discrete Myerson lemma, sufficiency).
With nondecreasing values and a nondecreasing allocation, envelope payments are incentive
compatible. -/
theorem envelopeP_isIC (hθ : MonotoneOn θ (Set.Iio n)) {q : ℕ → ℝ}
    (hq : MonotoneOn q (Set.Iio n)) : IsICDiscrete n θ q (envelopeP θ q) := by
  intro j hj k hk
  simp only [envelopeP]
  rcases le_total k j with hkj | hjk
  · have hR := rentFloor_sub (θ := θ) (q := q) hkj
    have hsum : ∑ i ∈ Ico k j, (θ (i + 1) - θ i) * q k ≤
        ∑ i ∈ Ico k j, (θ (i + 1) - θ i) * q i := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hki, hij⟩ := mem_Ico.1 hi
      exact mul_le_mul_of_nonneg_left (hq (show k ∈ Set.Iio n from hk)
        (show i ∈ Set.Iio n from by simp; omega) hki)
        (sub_nonneg.2 (hθ (show i ∈ Set.Iio n from by simp; omega)
          (show i + 1 ∈ Set.Iio n from by simp; omega) (by omega)))
    rw [← sum_mul, sum_Ico_succ_sub θ hkj] at hsum
    nlinarith
  · have hR := rentFloor_sub (θ := θ) (q := q) hjk
    have hsum : ∑ i ∈ Ico j k, (θ (i + 1) - θ i) * q i ≤
        ∑ i ∈ Ico j k, (θ (i + 1) - θ i) * q k := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hji, hik⟩ := mem_Ico.1 hi
      exact mul_le_mul_of_nonneg_left (hq (show i ∈ Set.Iio n from by simp; omega)
        (show k ∈ Set.Iio n from hk) hik.le)
        (sub_nonneg.2 (hθ (show i ∈ Set.Iio n from by simp; omega)
          (show i + 1 ∈ Set.Iio n from by simp; omega) (by omega)))
    rw [← sum_mul, sum_Ico_succ_sub θ hjk] at hsum
    nlinarith

omit [Fintype B] [DecidableEq B] in
/-- Envelope payments are IR when the allocation is nonnegative and values nondecreasing. -/
theorem envelopeP_isIR (hθ : MonotoneOn θ (Set.Iio n)) {q : ℕ → ℝ} (hq0 : ∀ j < n, 0 ≤ q j) :
    IsIRDiscrete n θ q (envelopeP θ q) := by
  intro j hj
  simp only [envelopeP, sub_sub_cancel, rentFloor]
  exact sum_nonneg fun i hi => mul_nonneg
    (sub_nonneg.2 (hθ (show i ∈ Set.Iio n from by simp at hi ⊢; omega)
      (show i + 1 ∈ Set.Iio n from by simp at hi ⊢; omega) (by omega)))
    (hq0 i (by simp at hi; omega))

omit [Fintype B] [DecidableEq B] in
/-- With envelope payments revenue equals the expected virtual surplus exactly. -/
theorem envelopeP_revenue (q : ℕ → ℝ) :
    ∑ k ∈ range n, f k * envelopeP θ q k = ∑ j ∈ range n, q j * virtualWeight n θ f j := by
  rw [revenue_eq_virtual_sub (θ := θ) q]
  simp [envelopeP]

/-- Per-bidder bound: bidder `b`'s expected payment is at most its expected virtual surplus. -/
theorem bidder_revenue_le (hf : ∀ k < n, 0 < f k) {Q P : B → (B → Fin n) → ℝ}
    (hIC : IsBICAuction n θ f Q P) (hIR : IsIRAuction n θ f Q P) (b : B) :
    ∑ t : B → Fin n, profProb n f t * P b t ≤
      ∑ t : B → Fin n, profProb n f t * (Q b t * virtualValue n θ f (t b)) := by
  have h := revenue_le_virtual (fun k hk => (hf k hk).le) (hIC b) (hIR b)
  -- rewrite both sides as fiberwise sums over the type of `b`
  have hL : ∑ k ∈ range n, f k * discInterimP n f P b k =
      ∑ t : B → Fin n, profProb n f t * P b t := by
    rw [sum_range fun k => f k * discInterimP n f P b k]
    simp only [discInterimP, discInterimQ, Fin.is_lt, dite_true, Fin.eta]
    rw [← sum_fiberwise univ (fun t : B → Fin n => t b)]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_div_cancel₀ _ (hf k k.2).ne']
  have hR : ∑ j ∈ range n, discInterimQ n f Q b j * virtualWeight n θ f j =
      ∑ t : B → Fin n, profProb n f t * (Q b t * virtualValue n θ f (t b)) := by
    rw [sum_range fun j => discInterimQ n f Q b j * virtualWeight n θ f j]
    simp only [discInterimQ, Fin.is_lt, dite_true, Fin.eta]
    rw [← sum_fiberwise univ (fun t : B → Fin n => t b)]
    refine sum_congr rfl fun k _ => ?_
    rw [div_mul_eq_mul_div, mul_div_assoc, sum_mul]
    refine sum_congr rfl fun t ht => ?_
    rw [(mem_filter.1 ht).2, virtualValue]
    ring
  linarith

/-- **Myerson's revenue bound** (1981, Lemma 3): the expected revenue of a Bayesian IC and
interim IR auction is at most its expected virtual surplus `E[∑_b Q_b(t) φ(t_b)]`. -/
theorem auctionRevenue_le_virtualSurplus (hf : ∀ k < n, 0 < f k) {Q P : B → (B → Fin n) → ℝ}
    (hIC : IsBICAuction n θ f Q P) (hIR : IsIRAuction n θ f Q P) :
    auctionRevenue n f P ≤
      ∑ t : B → Fin n, profProb n f t * ∑ b, Q b t * virtualValue n θ f (t b) := by
  simp only [auctionRevenue, mul_sum]
  rw [sum_comm, sum_comm (f := fun t b => profProb n f t * (Q b t * virtualValue n θ f (t b)))]
  exact sum_le_sum fun b _ => bidder_revenue_le hf hIC hIR b

/-- The highest virtual value at `t`, floored at `0` (the seller can keep the object). -/
noncomputable def maxVirtualValue (θ f : ℕ → ℝ) (t : B → Fin n) : ℝ :=
  (insert 0 (univ.image fun b => virtualValue n θ f (t b))).max' (insert_nonempty _ _)

omit [DecidableEq B] in
theorem virtualValue_le_maxVirtualValue (t : B → Fin n) (b : B) :
    virtualValue n θ f (t b) ≤ maxVirtualValue θ f t :=
  le_max' _ (virtualValue n θ f (t b)) (mem_insert_of_mem (mem_image_of_mem
    (fun b => virtualValue n θ f (t b)) (mem_univ b)))

omit [DecidableEq B] in
theorem zero_le_maxVirtualValue (t : B → Fin n) : 0 ≤ maxVirtualValue θ f t :=
  le_max' _ 0 (mem_insert_self _ _)

/-- **Myerson's bound with a single object**: if each bidder wins with nonnegative
probability and the object is allocated at most once, the revenue of a Bayesian IC, interim IR
auction is at most `E[max(0, max_b φ(t_b))]`. -/
theorem auctionRevenue_le_max_virtualValue (hf : ∀ k < n, 0 < f k)
    {Q P : B → (B → Fin n) → ℝ} (hQ0 : ∀ b t, 0 ≤ Q b t) (hQ1 : ∀ t, ∑ b, Q b t ≤ 1)
    (hIC : IsBICAuction n θ f Q P) (hIR : IsIRAuction n θ f Q P) :
    auctionRevenue n f P ≤ ∑ t : B → Fin n, profProb n f t * maxVirtualValue θ f t := by
  refine (auctionRevenue_le_virtualSurplus hf hIC hIR).trans (sum_le_sum fun t _ => ?_)
  have hp : 0 ≤ profProb n f t := prod_nonneg fun b _ => (hf _ (t b).2).le
  refine mul_le_mul_of_nonneg_left ?_ hp
  calc ∑ b, Q b t * virtualValue n θ f (t b) ≤ ∑ b, Q b t * maxVirtualValue θ f t :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (virtualValue_le_maxVirtualValue t b) (hQ0 b t)
    _ = (∑ b, Q b t) * maxVirtualValue θ f t := by rw [sum_mul]
    _ ≤ 1 * maxVirtualValue θ f t :=
        mul_le_mul_of_nonneg_right (hQ1 t) (zero_le_maxVirtualValue t)
    _ = maxVirtualValue θ f t := one_mul _

end Econ
