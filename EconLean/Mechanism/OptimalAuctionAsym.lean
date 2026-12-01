/-
# Myerson's optimal auction with asymmetric bidders (discrete types)

Myerson (1981), *Optimal auction design*, regular case, which allows bidder-specific value
distributions; Krishna, *Auction Theory*, §5.2 (asymmetric bidders); discrete form as in
`Mechanism/OptimalMechanism.lean` (Elkind 2007). Bidder `b` has a type `j < n` drawn independently
with probabilities `f b j > 0` and value `θ b j`; both may differ across bidders. The symmetric
files `Mechanism/OptimalAuction.lean` and `Mechanism/OptimalAuctionAttain.lean` are the special
case of constant `θ`, `f`: the `_const` lemmas identify the definitions, and
`myersonQ_const`, `envelopeAuctionP_const` identify the auctions.
All declarations are in the namespace `Econ.AsymAuction`.

* `auctionRevenue_le_virtualSurplus`, `auctionRevenue_le_max_virtualValue`
  (**Myerson's bound**): the revenue of a Bayesian IC, interim IR auction is at most
  `E[∑_b Q_b(t) φ_b(t_b)]`, hence at most `E[max(0, max_b φ_b(t_b))]` if `Q ≥ 0` and at most one
  object is allocated; `φ_b` is bidder `b`'s own discrete virtual value.
* `envelopeAuction_dsic`, `envelopeAuction_expostIR`, `envelopeAuction_revenue`:
  ex post envelope payments
  `P_b(t) = θ_b(t_b) Q_b(t) − ∑_{i<t_b} (θ_b(i+1) − θ_b(i)) Q_b(i, t_{−b})`
  with an own-type-monotone allocation give dominant-strategy IC, ex post IR and revenue equal
  to the expected virtual surplus.
* `myerson_optimal_auction` (**Myerson's theorem**, asymmetric bidders): with each bidder's
  values nondecreasing and virtual values regular, the auction that sells to a bidder with the
  highest positive virtual value `φ_b(t_b)` (ties split equally) with envelope payments is
  optimal among Bayesian IC, interim IR auctions with `Q ≥ 0` allocating at most one object.
* `myerson_inefficient`: a witness where Myerson's optimal auction sells to the bidder with the
  **lower value**: with asymmetric bidders this optimal auction need not be efficient (Myerson
  1981; Krishna §5.2). (That every optimal auction misallocates there is not formalized.)

`E[·]` is with respect to the product weights `∏_b f_b(t_b)`; when `∑ f_b ≠ 1` both sides of every
revenue statement are scaled by the same constant. Not formalized: ironing, the revelation
principle (only direct mechanisms on the type space are compared).
-/
module

public import EconLean.Mechanism.OptimalAuctionAttain
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Econ.AsymAuction

open Finset Function Econ

variable {B : Type*} [Fintype B] [DecidableEq B] (n : ℕ) (θ f : B → ℕ → ℝ)

/-- Probability of the type profile `t` under independent draws `f b`. -/
def profProb (t : B → Fin n) : ℝ := ∏ b, f b (t b)

/-- Interim value of `G b` for bidder `b` with type `k`: `E[G_b(t) | t_b = k]`. -/
noncomputable def discInterimQ (G : B → (B → Fin n) → ℝ) (b : B) (k : ℕ) : ℝ :=
  if h : k < n then
    (∑ t ∈ univ.filter (fun t : B → Fin n => t b = ⟨k, h⟩), profProb n f t * G b t) / f b k
  else 0

/-- **Bayesian incentive compatibility**: bidder `b`'s interim mechanism is IC for its values. -/
def IsBICAuction (Q P : B → (B → Fin n) → ℝ) : Prop :=
  ∀ b, IsICDiscrete n (θ b) (discInterimQ n f Q b) (discInterimQ n f P b)

/-- **Interim individual rationality**. -/
def IsIRAuction (Q P : B → (B → Fin n) → ℝ) : Prop :=
  ∀ b, IsIRDiscrete n (θ b) (discInterimQ n f Q b) (discInterimQ n f P b)

/-- Expected revenue `E[∑_b P_b(t)]`. -/
def auctionRevenue (P : B → (B → Fin n) → ℝ) : ℝ :=
  ∑ t : B → Fin n, profProb n f t * ∑ b, P b t

/-- Bidder `b`'s discrete **virtual value** of type `j`. -/
noncomputable def virtualValue (b : B) (j : ℕ) : ℝ := virtualWeight n (θ b) (f b) j / f b j

/-- The highest virtual value at `t`, floored at `0`. -/
noncomputable def maxVirtualValue (t : B → Fin n) : ℝ :=
  (insert 0 (univ.image fun b => virtualValue n θ f b (t b))).max' (insert_nonempty _ _)

variable {n θ f}

/-! ### The symmetric case -/

omit [DecidableEq B] in
theorem profProb_const (g : ℕ → ℝ) (t : B → Fin n) :
    profProb n (fun _ => g) t = Econ.profProb n g t := rfl

theorem isBICAuction_const (θ₀ g : ℕ → ℝ) (Q P : B → (B → Fin n) → ℝ) :
    IsBICAuction n (fun _ => θ₀) (fun _ => g) Q P ↔ Econ.IsBICAuction n θ₀ g Q P := Iff.rfl

theorem isIRAuction_const (θ₀ g : ℕ → ℝ) (Q P : B → (B → Fin n) → ℝ) :
    IsIRAuction n (fun _ => θ₀) (fun _ => g) Q P ↔ Econ.IsIRAuction n θ₀ g Q P := Iff.rfl

theorem auctionRevenue_const (g : ℕ → ℝ) (P : B → (B → Fin n) → ℝ) :
    auctionRevenue n (fun _ => g) P = Econ.auctionRevenue n g P := rfl

omit [Fintype B] [DecidableEq B] in
theorem virtualValue_const (θ₀ g : ℕ → ℝ) (b : B) (j : ℕ) :
    virtualValue n (fun _ : B => θ₀) (fun _ => g) b j = Econ.virtualValue n θ₀ g j := rfl

omit [DecidableEq B] in
theorem maxVirtualValue_const (θ₀ g : ℕ → ℝ) (t : B → Fin n) :
    maxVirtualValue n (fun _ => θ₀) (fun _ => g) t = Econ.maxVirtualValue θ₀ g t := rfl

/-! ### Myerson's bound -/

/-- Per-bidder bound: bidder `b`'s expected payment is at most its expected virtual surplus. -/
theorem bidder_revenue_le (hf : ∀ b, ∀ k < n, 0 < f b k) {Q P : B → (B → Fin n) → ℝ}
    (hIC : IsBICAuction n θ f Q P) (hIR : IsIRAuction n θ f Q P) (b : B) :
    ∑ t : B → Fin n, profProb n f t * P b t ≤
      ∑ t : B → Fin n, profProb n f t * (Q b t * virtualValue n θ f b (t b)) := by
  have h := revenue_le_virtual (fun k hk => (hf b k hk).le) (hIC b) (hIR b)
  have hL : ∑ k ∈ range n, f b k * discInterimQ n f P b k =
      ∑ t : B → Fin n, profProb n f t * P b t := by
    rw [sum_range fun k => f b k * discInterimQ n f P b k]
    simp only [discInterimQ, Fin.is_lt, dite_true, Fin.eta]
    rw [← sum_fiberwise univ (fun t : B → Fin n => t b)]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_div_cancel₀ _ (hf b k k.2).ne']
  have hR : ∑ j ∈ range n, discInterimQ n f Q b j * virtualWeight n (θ b) (f b) j =
      ∑ t : B → Fin n, profProb n f t * (Q b t * virtualValue n θ f b (t b)) := by
    rw [sum_range fun j => discInterimQ n f Q b j * virtualWeight n (θ b) (f b) j]
    simp only [discInterimQ, Fin.is_lt, dite_true, Fin.eta]
    rw [← sum_fiberwise univ (fun t : B → Fin n => t b)]
    refine sum_congr rfl fun k _ => ?_
    rw [div_mul_eq_mul_div, mul_div_assoc, sum_mul]
    refine sum_congr rfl fun t ht => ?_
    rw [(mem_filter.1 ht).2, virtualValue]
    ring
  linarith

/-- **Myerson's revenue bound** with asymmetric bidders. -/
theorem auctionRevenue_le_virtualSurplus (hf : ∀ b, ∀ k < n, 0 < f b k)
    {Q P : B → (B → Fin n) → ℝ} (hIC : IsBICAuction n θ f Q P) (hIR : IsIRAuction n θ f Q P) :
    auctionRevenue n f P ≤
      ∑ t : B → Fin n, profProb n f t * ∑ b, Q b t * virtualValue n θ f b (t b) := by
  simp only [auctionRevenue, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun b _ => bidder_revenue_le hf hIC hIR b

omit [DecidableEq B] in
theorem virtualValue_le_maxVirtualValue (t : B → Fin n) (b : B) :
    virtualValue n θ f b (t b) ≤ maxVirtualValue n θ f t :=
  le_max' _ (virtualValue n θ f b (t b)) (mem_insert_of_mem (mem_image_of_mem
    (fun b => virtualValue n θ f b (t b)) (mem_univ b)))

omit [DecidableEq B] in
theorem zero_le_maxVirtualValue (t : B → Fin n) : 0 ≤ maxVirtualValue n θ f t :=
  le_max' _ 0 (mem_insert_self _ _)

/-- **Myerson's bound with a single object**, asymmetric bidders. -/
theorem auctionRevenue_le_max_virtualValue (hf : ∀ b, ∀ k < n, 0 < f b k)
    {Q P : B → (B → Fin n) → ℝ} (hQ0 : ∀ b t, 0 ≤ Q b t) (hQ1 : ∀ t, ∑ b, Q b t ≤ 1)
    (hIC : IsBICAuction n θ f Q P) (hIR : IsIRAuction n θ f Q P) :
    auctionRevenue n f P ≤ ∑ t : B → Fin n, profProb n f t * maxVirtualValue n θ f t := by
  refine (auctionRevenue_le_virtualSurplus hf hIC hIR).trans (sum_le_sum fun t _ => ?_)
  have hp : 0 ≤ profProb n f t := prod_nonneg fun b _ => (hf b _ (t b).2).le
  refine mul_le_mul_of_nonneg_left ?_ hp
  calc ∑ b, Q b t * virtualValue n θ f b (t b) ≤ ∑ b, Q b t * maxVirtualValue n θ f t :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (virtualValue_le_maxVirtualValue t b) (hQ0 b t)
    _ = (∑ b, Q b t) * maxVirtualValue n θ f t := by rw [sum_mul]
    _ ≤ 1 * maxVirtualValue n θ f t :=
        mul_le_mul_of_nonneg_right (hQ1 t) (zero_le_maxVirtualValue t)
    _ = maxVirtualValue n θ f t := one_mul _

/-! ### Envelope payments -/

/-- Probability of the others' types. -/
def restProb (f : B → ℕ → ℝ) (b : B) (r : {c // c ≠ b} → Fin n) : ℝ := ∏ c, f c.1 (r c)

theorem profProb_joinT (b : B) (k : Fin n) (r : {c // c ≠ b} → Fin n) :
    profProb n f (joinT b k r) = f b k * restProb f b r := by
  rw [profProb, Fintype.prod_eq_mul_prod_compl b, joinT_self, restProb]
  congr 1
  rw [prod_subtype ({b}ᶜ : Finset B) (p := fun c => c ≠ b) (by simp)]
  exact Fintype.prod_congr _ _ fun c => by simp [joinT, Equiv.piSplitAt, c.2]

theorem restProb_nonneg (hf : ∀ b, ∀ k < n, 0 < f b k) (b : B) (r : {c // c ≠ b} → Fin n) :
    0 ≤ restProb f b r :=
  prod_nonneg fun c _ => (hf c.1 _ (r c).2).le

theorem discInterimQ_eq (hf : ∀ b, ∀ k < n, 0 < f b k) (G : B → (B → Fin n) → ℝ) (b : B)
    (k : Fin n) : discInterimQ n f G b k = ∑ r, restProb f b r * G b (joinT b k r) := by
  simp only [discInterimQ, Fin.is_lt, dite_true, Fin.eta]
  rw [sum_filter, sum_split b]
  simp only [joinT_self, profProb_joinT]
  rw [sum_eq_single k (fun k' _ hk' => by simp [hk']) (by simp)]
  rw [div_eq_iff (hf b k k.2).ne', sum_mul]
  exact sum_congr rfl fun r _ => by simp only [ite_true]; ring

/-- **Ex post envelope payments** with bidder-specific values. -/
def envelopeAuctionP (θ : B → ℕ → ℝ) (Q : B → (B → Fin n) → ℝ) (b : B) (t : B → Fin n) : ℝ :=
  envelopeP (θ b) (ownQ Q b (restT b t)) (t b)

omit [Fintype B] in
theorem envelopeAuctionP_joinT (Q : B → (B → Fin n) → ℝ) (b : B) (k : Fin n)
    (r : {c // c ≠ b} → Fin n) :
    envelopeAuctionP θ Q b (joinT b k r) = envelopeP (θ b) (ownQ Q b r) k := by
  simp [envelopeAuctionP, restT_joinT, joinT_self]

omit [Fintype B] in
/-- **Dominant-strategy IC** of the envelope auction for an own-monotone allocation. -/
theorem envelopeAuction_dsic (hθ : ∀ b, MonotoneOn (θ b) (Set.Iio n))
    {Q : B → (B → Fin n) → ℝ} (hQ : IsOwnMonotone Q) (b : B) (r : {c // c ≠ b} → Fin n)
    (j k : Fin n) :
    θ b j * Q b (joinT b k r) - envelopeAuctionP θ Q b (joinT b k r) ≤
      θ b j * Q b (joinT b j r) - envelopeAuctionP θ Q b (joinT b j r) := by
  rw [envelopeAuctionP_joinT, envelopeAuctionP_joinT, ← ownQ_fin Q b r k, ← ownQ_fin Q b r j]
  exact envelopeP_isIC (hθ b) (ownQ_mono hQ b r) j j.2 k k.2

omit [Fintype B] in
/-- The envelope auction is **ex post IR**. -/
theorem envelopeAuction_expostIR (hθ : ∀ b, MonotoneOn (θ b) (Set.Iio n))
    {Q : B → (B → Fin n) → ℝ} (hQ0 : ∀ b t, 0 ≤ Q b t) (b : B) (t : B → Fin n) :
    0 ≤ θ b (t b) * Q b t - envelopeAuctionP θ Q b t := by
  have e : Q b t = ownQ Q b (restT b t) (t b) := by rw [ownQ_fin, joinT_restT]
  rw [envelopeAuctionP, envelopeP, e, sub_sub_cancel, rentFloor]
  refine sum_nonneg fun i hi => mul_nonneg ?_ ?_
  · have hi' : i + 1 < n := by have := (t b).2; simp at hi; omega
    exact sub_nonneg.2 (hθ b (show i < n by omega) hi' (by omega))
  · unfold ownQ; split_ifs <;> first | exact le_rfl | exact hQ0 _ _

/-- The envelope auction is Bayesian IC. -/
theorem envelopeAuction_isBIC (hf : ∀ b, ∀ k < n, 0 < f b k)
    (hθ : ∀ b, MonotoneOn (θ b) (Set.Iio n)) {Q : B → (B → Fin n) → ℝ} (hQ : IsOwnMonotone Q) :
    IsBICAuction n θ f Q (envelopeAuctionP θ Q) := by
  intro b j hj k hk
  rw [discInterimQ_eq hf Q b ⟨k, hk⟩, discInterimQ_eq hf _ b ⟨k, hk⟩,
    discInterimQ_eq hf Q b ⟨j, hj⟩, discInterimQ_eq hf _ b ⟨j, hj⟩, mul_sum, mul_sum,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun r _ => ?_
  have h := envelopeAuction_dsic hθ hQ b r ⟨j, hj⟩ ⟨k, hk⟩
  have hR := restProb_nonneg hf b r
  simp only at h
  nlinarith

/-- The envelope auction is interim IR when the allocation is nonnegative. -/
theorem envelopeAuction_isIR (hf : ∀ b, ∀ k < n, 0 < f b k)
    (hθ : ∀ b, MonotoneOn (θ b) (Set.Iio n)) {Q : B → (B → Fin n) → ℝ}
    (hQ0 : ∀ b t, 0 ≤ Q b t) : IsIRAuction n θ f Q (envelopeAuctionP θ Q) := by
  intro b j hj
  rw [discInterimQ_eq hf Q b ⟨j, hj⟩, discInterimQ_eq hf _ b ⟨j, hj⟩, mul_sum, ← sum_sub_distrib]
  refine sum_nonneg fun r _ => ?_
  have h := envelopeAuction_expostIR hθ hQ0 b (joinT b ⟨j, hj⟩ r)
  rw [joinT_self] at h
  have h2 := mul_nonneg (restProb_nonneg hf b r) h
  simp only at h2 ⊢
  linarith

/-- Bidder `b` pays, in expectation, the expected virtual surplus it generates. -/
theorem envelopeAuction_revenue_bidder (hf : ∀ b, ∀ k < n, 0 < f b k)
    (Q : B → (B → Fin n) → ℝ) (b : B) :
    ∑ t, profProb n f t * envelopeAuctionP θ Q b t =
      ∑ t, profProb n f t * (Q b t * virtualValue n θ f b (t b)) := by
  rw [sum_split b, sum_split b, sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  simp only [profProb_joinT, envelopeAuctionP_joinT, joinT_self]
  have h := envelopeP_revenue (n := n) (θ := θ b) (f := f b) (ownQ Q b r)
  calc ∑ k : Fin n, f b k * restProb f b r * envelopeP (θ b) (ownQ Q b r) k
      = restProb f b r * ∑ k ∈ range n, f b k * envelopeP (θ b) (ownQ Q b r) k := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => f b k * envelopeP (θ b) (ownQ Q b r) k),
          mul_sum]
        exact sum_congr rfl fun _ _ => by ring
    _ = restProb f b r * ∑ j ∈ range n, ownQ Q b r j * virtualWeight n (θ b) (f b) j := by
        rw [h]
    _ = ∑ k : Fin n, f b k * restProb f b r * (Q b (joinT b k r) * virtualValue n θ f b k) := by
        rw [← Fin.sum_univ_eq_sum_range
          (fun j => ownQ Q b r j * virtualWeight n (θ b) (f b) j), mul_sum]
        refine sum_congr rfl fun k _ => ?_
        have hk := (hf b k k.2).ne'
        rw [ownQ_fin, virtualValue, eq_comm,
          show f b k * restProb f b r *
              (Q b (joinT b k r) * (virtualWeight n (θ b) (f b) k / f b k)) =
            restProb f b r * (Q b (joinT b k r) * virtualWeight n (θ b) (f b) k) *
              (f b k / f b k) by ring,
          div_self hk, mul_one]

/-- **Revenue of the envelope auction = expected virtual surplus.** -/
theorem envelopeAuction_revenue (hf : ∀ b, ∀ k < n, 0 < f b k) (Q : B → (B → Fin n) → ℝ) :
    auctionRevenue n f (envelopeAuctionP θ Q) =
      ∑ t : B → Fin n, profProb n f t * ∑ b, Q b t * virtualValue n θ f b (t b) := by
  simp only [auctionRevenue, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun b _ => envelopeAuction_revenue_bidder hf Q b

/-! ### The optimal allocation -/

variable (n θ f) in
/-- The bidders with the highest virtual value at `t`. -/
noncomputable def vvWinners (t : B → Fin n) : Finset B :=
  univ.filter fun c => ∀ d, virtualValue n θ f d (t d) ≤ virtualValue n θ f c (t c)

variable (n θ f) in
/-- **Myerson's allocation**: sell to a bidder with the highest virtual value `φ_b(t_b)` if it
is positive; ties are split equally. -/
noncomputable def myersonQ (b : B) (t : B → Fin n) : ℝ :=
  if 0 < virtualValue n θ f b (t b) ∧ b ∈ vvWinners n θ f t then 1 / (vvWinners n θ f t).card
  else 0

theorem myersonQ_nonneg (b : B) (t : B → Fin n) : 0 ≤ myersonQ n θ f b t := by
  unfold myersonQ; split_ifs <;> positivity

theorem myersonQ_sum_le (t : B → Fin n) : ∑ b, myersonQ n θ f b t ≤ 1 := by
  calc ∑ b, myersonQ n θ f b t
      ≤ ∑ b, if b ∈ vvWinners n θ f t then 1 / ((vvWinners n θ f t).card : ℝ) else 0 :=
        sum_le_sum fun b _ => by
          unfold myersonQ
          split_ifs with h1 h2 <;> first | exact le_rfl | positivity | exact absurd h1.2 h2
    _ = (vvWinners n θ f t).card * (1 / ((vvWinners n θ f t).card : ℝ)) := by
        rw [← sum_filter, sum_const, filter_mem_eq_inter, univ_inter, nsmul_eq_mul]
    _ ≤ 1 := card_mul_inv_le_one _

theorem myersonQ_virtualSurplus (t : B → Fin n) :
    ∑ b, myersonQ n θ f b t * virtualValue n θ f b (t b) = maxVirtualValue n θ f t := by
  set v := fun b => virtualValue n θ f b (t b) with hv
  set M := maxVirtualValue n θ f t
  have hmem : M ∈ insert 0 (univ.image v) := max'_mem _ _
  have hle : ∀ b, v b ≤ M := virtualValue_le_maxVirtualValue t
  by_cases hpos : ∃ b, 0 < v b
  · obtain ⟨b0, hb0⟩ := hpos
    have hM : 0 < M := hb0.trans_le (hle b0)
    obtain ⟨c, -, hc⟩ : ∃ c ∈ univ, v c = M := by
      rcases mem_insert.1 hmem with h | h
      · exact absurd h hM.ne'
      · exact mem_image.1 h
    have hW : ∀ b, b ∈ vvWinners n θ f t ↔ v b = M := fun b => by
      simp only [vvWinners, mem_filter, mem_univ, true_and]
      exact ⟨fun h => le_antisymm (hle b) (hc ▸ h c), fun h d => (hle d).trans_eq h.symm⟩
    have hcW : c ∈ vvWinners n θ f t := (hW c).2 hc
    have hcard : (0 : ℝ) < (vvWinners n θ f t).card := by
      exact_mod_cast card_pos.2 ⟨c, hcW⟩
    calc ∑ b, myersonQ n θ f b t * v b
        = ∑ b, if b ∈ vvWinners n θ f t then 1 / ((vvWinners n θ f t).card : ℝ) * M
            else 0 := sum_congr rfl fun b _ => by
          unfold myersonQ
          by_cases hb : b ∈ vvWinners n θ f t
          · have := (hW b).1 hb
            have hp : 0 < virtualValue n θ f b (t b) := lt_of_lt_of_eq hM this.symm
            simp only [hp, hb, and_self, ↓reduceIte]
            exact congrArg _ this
          · simp [hb]
      _ = M := by
        rw [← sum_filter, sum_const, filter_mem_eq_inter, univ_inter, nsmul_eq_mul, ← mul_assoc,
          mul_one_div_cancel hcard.ne', one_mul]
  · push Not at hpos
    have hM : M = 0 := by
      rcases mem_insert.1 hmem with h | h
      · exact h
      · obtain ⟨c, -, hc⟩ := mem_image.1 h
        exact le_antisymm (hc ▸ hpos c) (zero_le_maxVirtualValue t)
    rw [hM]
    exact sum_eq_zero fun b _ => by
      have : ¬ 0 < v b := not_lt.2 (hpos b)
      simp [myersonQ, hv] at this ⊢
      simp [this]

/-- Under each bidder's regularity, Myerson's allocation is nondecreasing in the own type. -/
theorem myersonQ_mono (hreg : ∀ b, IsRegularDiscrete n (θ b) (f b)) :
    IsOwnMonotone (myersonQ (B := B) n θ f) := by
  intro b t j k hjk
  set t1 := update t b j
  set t2 := update t b k
  have hvb : virtualValue n θ f b (t1 b) ≤ virtualValue n θ f b (t2 b) := by
    simp only [t1, t2, update_self]
    exact hreg b (show (j : ℕ) < n from j.2) (show (k : ℕ) < n from k.2) hjk
  have hoth : ∀ c, c ≠ b → t1 c = t2 c := fun c hc => by simp [t1, t2, hc]
  unfold myersonQ
  by_cases h1 : 0 < virtualValue n θ f b (t1 b) ∧ b ∈ vvWinners n θ f t1
  · have hb1 := h1.2
    simp only [vvWinners, mem_filter, mem_univ, true_and] at hb1
    have hb2 : ∀ d, virtualValue n θ f d (t2 d) ≤ virtualValue n θ f b (t2 b) := fun d => by
      by_cases hd : d = b
      · rw [hd]
      · rw [← hoth d hd]; exact (hb1 d).trans hvb
    have h2 : 0 < virtualValue n θ f b (t2 b) ∧ b ∈ vvWinners n θ f t2 :=
      ⟨h1.1.trans_le hvb, by simpa [vvWinners] using hb2⟩
    have hsub : vvWinners n θ f t2 ⊆ vvWinners n θ f t1 := fun c hc => by
      simp only [vvWinners, mem_filter, mem_univ, true_and] at hc ⊢
      have hcb : virtualValue n θ f b (t1 b) ≤ virtualValue n θ f c (t2 c) := hvb.trans (hc b)
      by_cases hcb' : c = b
      · subst hcb'; exact hb1
      · rw [hoth c hcb'] at *
        intro d
        by_cases hd : d = b
        · rw [hd]; exact hcb
        · rw [hoth d hd]; exact hc d
    simp only [h1, h2, and_self, ↓reduceIte]
    have hpos : (0 : ℝ) < (vvWinners n θ f t2).card := by exact_mod_cast card_pos.2 ⟨b, h2.2⟩
    exact one_div_le_one_div_of_le hpos (by exact_mod_cast card_le_card hsub)
  · simp only [h1, ↓reduceIte]
    split_ifs <;> positivity

/-- The symmetric case: with constant values and probabilities, this is the auction of
`Mechanism/OptimalAuctionAttain`. -/
theorem myersonQ_const (θ₀ g : ℕ → ℝ) (b : B) (t : B → Fin n) :
    myersonQ n (fun _ => θ₀) (fun _ => g) b t = Econ.myersonQ n θ₀ g b t := rfl

omit [Fintype B] in
theorem envelopeAuctionP_const (θ₀ : ℕ → ℝ) (Q : B → (B → Fin n) → ℝ) (b : B)
    (t : B → Fin n) :
    envelopeAuctionP (fun _ => θ₀) Q b t = Econ.envelopeAuctionP θ₀ Q b t := rfl

/-! ### Myerson's theorem with asymmetric bidders -/

/-- **Myerson's optimal auction with asymmetric bidders** (1981), discrete types: with positive
type probabilities, nondecreasing values and regular virtual values for every bidder, the auction
selling to a bidder with the highest positive virtual value `φ_b(t_b)` (ties split equally) with
ex post envelope payments is dominant-strategy IC, ex post IR, Bayesian IC and interim IR,
allocates at most one object, earns `E[max(0, max_b φ_b(t_b))]`, and earns at least as much as
every Bayesian IC, interim IR auction that allocates at most one object. -/
theorem myerson_optimal_auction (hf : ∀ b, ∀ k < n, 0 < f b k)
    (hθ : ∀ b, MonotoneOn (θ b) (Set.Iio n)) (hreg : ∀ b, IsRegularDiscrete n (θ b) (f b)) :
    (∀ (b : B) (r : {c // c ≠ b} → Fin n) (j k : Fin n),
      θ b j * myersonQ n θ f b (joinT b k r) -
          envelopeAuctionP θ (myersonQ n θ f) b (joinT b k r) ≤
        θ b j * myersonQ n θ f b (joinT b j r) -
          envelopeAuctionP θ (myersonQ n θ f) b (joinT b j r)) ∧
    (∀ (b : B) (t : B → Fin n),
      0 ≤ θ b (t b) * myersonQ n θ f b t - envelopeAuctionP θ (myersonQ n θ f) b t) ∧
    IsBICAuction n θ f (myersonQ n θ f) (envelopeAuctionP θ (myersonQ n θ f)) ∧
    IsIRAuction n θ f (myersonQ n θ f) (envelopeAuctionP θ (myersonQ n θ f)) ∧
    (∀ t : B → Fin n, ∑ b, myersonQ n θ f b t ≤ 1) ∧
    auctionRevenue n f (envelopeAuctionP θ (myersonQ n θ f)) =
      ∑ t : B → Fin n, profProb n f t * maxVirtualValue n θ f t ∧
    ∀ Q P : B → (B → Fin n) → ℝ, (∀ (b : B) (t : B → Fin n), 0 ≤ Q b t) →
      (∀ t : B → Fin n, ∑ b, Q b t ≤ 1) →
      IsBICAuction n θ f Q P → IsIRAuction n θ f Q P →
      auctionRevenue n f P ≤ auctionRevenue n f (envelopeAuctionP θ (myersonQ n θ f)) := by
  have hrev : auctionRevenue n f (envelopeAuctionP θ (myersonQ n θ f)) =
      ∑ t : B → Fin n, profProb n f t * maxVirtualValue n θ f t := by
    rw [envelopeAuction_revenue hf]
    exact sum_congr rfl fun t _ => by rw [myersonQ_virtualSurplus]
  refine ⟨envelopeAuction_dsic hθ (myersonQ_mono hreg),
    envelopeAuction_expostIR hθ myersonQ_nonneg, envelopeAuction_isBIC hf hθ (myersonQ_mono hreg),
    envelopeAuction_isIR hf hθ myersonQ_nonneg, myersonQ_sum_le, hrev,
    fun Q P hQ0 hQ1 hIC hIR => ?_⟩
  rw [hrev]
  exact auctionRevenue_le_max_virtualValue hf hQ0 hQ1 hIC hIR

/-! ### Witness: the optimal auction is not efficient -/

/-- Bidder `0` has values `3, 5`, bidder `1` has values `1, 2`; all types equally likely. -/
noncomputable def asymθ (b : Fin 2) (j : ℕ) : ℝ :=
  if b = 0 then (if j = 0 then 3 else 5) else (j : ℝ) + 1

/-- Equal type probabilities. -/
noncomputable def asymF (_ : Fin 2) (_ : ℕ) : ℝ := 1 / 2

theorem asym_hypotheses :
    (∀ b, ∀ k < 2, 0 < asymF b k) ∧ (∀ b, MonotoneOn (asymθ b) (Set.Iio 2)) ∧
      ∀ b, IsRegularDiscrete 2 (asymθ b) (asymF b) := by
  refine ⟨fun _ _ _ => by norm_num [asymF], fun b j hj k hk hjk => ?_, fun b j hj k hk hjk => ?_⟩
  · simp only [Set.mem_Iio] at hj hk
    fin_cases b <;> interval_cases j <;> interval_cases k <;> norm_num [asymθ] at hjk ⊢
  · simp only [Set.mem_Iio] at hj hk
    fin_cases b <;> interval_cases j <;> interval_cases k <;>
      norm_num [asymθ, asymF, virtualWeight, upperMass] at hjk ⊢

/-- **The optimal auction is inefficient**: at the profile where bidder `0` has the low type
(value `3`, virtual value `1 > 0`) and bidder `1` the high type (value `2`, virtual value `2`),
Myerson's auction sells to bidder `1`, whose value is lower, although both virtual values are
positive (the weaker bidder is favored). -/
theorem myerson_inefficient :
    asymθ 1 ((![0, 1] : Fin 2 → Fin 2) 1) < asymθ 0 ((![0, 1] : Fin 2 → Fin 2) 0) ∧
      myersonQ 2 asymθ asymF 1 ![0, 1] = 1 ∧ myersonQ 2 asymθ asymF 0 ![0, 1] = 0 := by
  have h0 : virtualValue 2 asymθ asymF 0 ((![0, 1] : Fin 2 → Fin 2) 0) = 1 := by
    norm_num [virtualValue, virtualWeight, upperMass, asymθ, asymF]
  have h1 : virtualValue 2 asymθ asymF 1 ((![0, 1] : Fin 2 → Fin 2) 1) = 2 := by
    norm_num [virtualValue, virtualWeight, upperMass, asymθ, asymF]
  have h0' : virtualValue 2 asymθ asymF 0 0 = 1 := h0
  have h1' : virtualValue 2 asymθ asymF 1 1 = 2 := h1
  have hW : vvWinners 2 asymθ asymF (![0, 1] : Fin 2 → Fin 2) = {1} := by
    ext c
    simp only [vvWinners, mem_filter, mem_univ, true_and, mem_singleton, Fin.forall_fin_two]
    fin_cases c <;> norm_num [h0', h1']
  refine ⟨by norm_num [asymθ], ?_, ?_⟩
  · simp only [myersonQ, hW, h1, mem_singleton, and_true]
    norm_num
  · simp only [myersonQ, hW, h0]
    norm_num

end Econ.AsymAuction
