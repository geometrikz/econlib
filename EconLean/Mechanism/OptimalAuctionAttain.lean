/-
# Myerson's optimal auction attains the revenue bound (many bidders, discrete types)

Myerson (1981), *Optimal auction design*, regular case; continuous-type textbook versions in
MWG §23.F and Krishna, *Auction Theory*, §5.2; this discrete form follows Elkind (2007).
Setting of `Mechanism/OptimalAuction.lean`: symmetric bidders with independent types
`j < n`, masses `f j > 0`, nondecreasing values `θ j`.

* `envelopeAuctionP Q`: ex post envelope payments
  `P_b(t) = θ_{t_b} Q_b(t) − ∑_{i < t_b} (θ_{i+1} − θ_i) Q_b(i, t_{−b})`.
* `envelopeAuction_dsic`: if values are nondecreasing and each `Q_b` is nondecreasing in the own
  type, the auction with these
  payments is **dominant-strategy** IC: for every profile of the others, truth-telling is optimal;
  hence it is Bayesian IC (`envelopeAuction_isBIC`). For `Q ≥ 0` it is ex post IR
  (`envelopeAuction_expostIR`) and interim IR (`envelopeAuction_isIR`).
* `envelopeAuction_revenue`: its expected revenue equals the expected virtual surplus.
* `myersonQ`: the **optimal allocation**: give the object to a bidder with the highest virtual
  value if it is positive, splitting ties equally. Under regularity (`IsRegularDiscrete`) it is
  nondecreasing in the own type (`myersonQ_mono`), feasible, and attains
  `∑_b Q_b φ(t_b) = max(0, max_b φ(t_b))` pointwise (`myersonQ_virtualSurplus`).
* `myerson_optimal_auction` (**Myerson's theorem**, discrete types): under regularity and
  nondecreasing values, `(myersonQ, envelopeAuctionP myersonQ)` is dominant-strategy IC, ex post
  IR, Bayesian IC and interim IR,
  allocates at most one object, and its revenue `E[max(0, max_b φ(t_b))]` is at least that of
  every Bayesian IC, interim IR auction allocating at most one object.

`E[·]` is with respect to the product weights `∏_b f(t_b)`; when `∑ f ≠ 1` both sides of every
revenue statement are scaled by the same constant `(∑ f)^|B|`. Not formalized: ironing for
irregular distributions. Asymmetric bidders: `Mechanism/OptimalAuctionAsym.lean`.
-/
module

public import EconLean.Mechanism.OptimalAuction
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace Econ

open Finset Function

variable {B : Type*} [Fintype B] [DecidableEq B] {n : ℕ} {θ f : ℕ → ℝ}

/-! ### Splitting a profile into the own type and the others' types -/

/-- The profile with `b`'s type `k` and the others' types `r`. -/
def joinT (b : B) (k : Fin n) (r : {c // c ≠ b} → Fin n) : B → Fin n :=
  (Equiv.piSplitAt b fun _ => Fin n).symm (k, r)

/-- The others' types in the profile `t`. -/
def restT (b : B) (t : B → Fin n) : {c // c ≠ b} → Fin n := fun c => t c

omit [Fintype B] in
theorem joinT_self (b : B) (k : Fin n) (r : {c // c ≠ b} → Fin n) : joinT b k r b = k := by
  simp [joinT, Equiv.piSplitAt]

omit [Fintype B] in
theorem restT_joinT (b : B) (k : Fin n) (r : {c // c ≠ b} → Fin n) :
    restT b (joinT b k r) = r := by
  funext c
  simp [restT, joinT, Equiv.piSplitAt, c.2]

omit [Fintype B] in
theorem joinT_restT (b : B) (t : B → Fin n) : joinT b (t b) (restT b t) = t :=
  (Equiv.piSplitAt b fun _ => Fin n).symm_apply_apply t

omit [Fintype B] in
theorem joinT_eq_update (b : B) (t : B → Fin n) (k : Fin n) :
    joinT b k (restT b t) = update t b k := by
  funext c
  by_cases h : c = b
  · subst h; simp [joinT_self]
  · simp [joinT, Equiv.piSplitAt, h, restT]

/-- Sum over profiles = sum over the own type and the others' types. -/
theorem sum_split (b : B) (F : (B → Fin n) → ℝ) :
    ∑ t, F t = ∑ k : Fin n, ∑ r : {c // c ≠ b} → Fin n, F (joinT b k r) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.piSplitAt b fun _ => Fin n) _ _ fun t => by
    rw [← joinT_restT b t]; simp [joinT]).trans rfl

/-- Probability of the others' types. -/
def restProb (f : ℕ → ℝ) (b : B) (r : {c // c ≠ b} → Fin n) : ℝ := ∏ c, f (r c)

theorem profProb_joinT (b : B) (k : Fin n) (r : {c // c ≠ b} → Fin n) :
    profProb n f (joinT b k r) = f k * restProb f b r := by
  rw [profProb, Fintype.prod_eq_mul_prod_compl b, joinT_self, restProb]
  congr 1
  rw [prod_subtype ({b}ᶜ : Finset B) (p := fun c => c ≠ b) (by simp)]
  exact Fintype.prod_congr _ _ fun c => by simp [joinT, Equiv.piSplitAt, c.2]

theorem restProb_nonneg (hf : ∀ k < n, 0 < f k) (b : B) (r : {c // c ≠ b} → Fin n) :
    0 ≤ restProb f b r :=
  prod_nonneg fun c _ => (hf _ (r c).2).le

/-- The interim expectation as an average over the others' types. -/
theorem discInterimQ_eq (hf : ∀ k < n, 0 < f k) (G : B → (B → Fin n) → ℝ) (b : B) (k : Fin n) :
    discInterimQ n f G b k = ∑ r, restProb f b r * G b (joinT b k r) := by
  simp only [discInterimQ, Fin.is_lt, dite_true, Fin.eta]
  rw [sum_filter, sum_split b]
  simp only [joinT_self, profProb_joinT]
  rw [sum_eq_single k (fun k' _ hk' => by simp [hk']) (by simp)]
  rw [div_eq_iff (hf k k.2).ne', sum_mul]
  exact sum_congr rfl fun r _ => by simp only [ite_true]; ring

/-! ### Envelope payments -/

/-- Bidder `b`'s allocation as a function of the own type, others fixed at `r`. -/
def ownQ (Q : B → (B → Fin n) → ℝ) (b : B) (r : {c // c ≠ b} → Fin n) (j : ℕ) : ℝ :=
  if h : j < n then Q b (joinT b ⟨j, h⟩ r) else 0

/-- **Ex post envelope payments**
`P_b(t) = θ_{t_b} Q_b(t) − ∑_{i < t_b} (θ_{i+1} − θ_i) Q_b(i, t_{−b})`. -/
def envelopeAuctionP (θ : ℕ → ℝ) (Q : B → (B → Fin n) → ℝ) (b : B) (t : B → Fin n) : ℝ :=
  envelopeP θ (ownQ Q b (restT b t)) (t b)

omit [Fintype B] in
theorem ownQ_fin (Q : B → (B → Fin n) → ℝ) (b : B) (r : {c // c ≠ b} → Fin n) (k : Fin n) :
    ownQ Q b r k = Q b (joinT b k r) := by
  simp [ownQ]

omit [Fintype B] in
theorem envelopeAuctionP_joinT (Q : B → (B → Fin n) → ℝ) (b : B) (k : Fin n)
    (r : {c // c ≠ b} → Fin n) :
    envelopeAuctionP θ Q b (joinT b k r) = envelopeP θ (ownQ Q b r) k := by
  simp [envelopeAuctionP, restT_joinT, joinT_self]

/-- Own-type monotonicity of an allocation rule. -/
def IsOwnMonotone (Q : B → (B → Fin n) → ℝ) : Prop :=
  ∀ b (t : B → Fin n) (j k : Fin n), j ≤ k → Q b (update t b j) ≤ Q b (update t b k)

omit [Fintype B] in
theorem ownQ_mono {Q : B → (B → Fin n) → ℝ} (hQ : IsOwnMonotone Q) (b : B)
    (r : {c // c ≠ b} → Fin n) : MonotoneOn (ownQ Q b r) (Set.Iio n) := by
  intro j hj k hk hjk
  have hj' : j < n := hj
  have hk' : k < n := hk
  simp only [ownQ, hj', hk', dite_true]
  have := hQ b (joinT b ⟨0, by omega⟩ r) ⟨j, hj'⟩ ⟨k, hk'⟩ hjk
  rwa [← joinT_eq_update, ← joinT_eq_update, restT_joinT] at this

omit [Fintype B] in
/-- **Dominant-strategy IC**: with an own-monotone allocation and nondecreasing values, for every
profile of the others' types truth-telling is optimal under envelope payments. -/
theorem envelopeAuction_dsic (hθ : MonotoneOn θ (Set.Iio n)) {Q : B → (B → Fin n) → ℝ}
    (hQ : IsOwnMonotone Q) (b : B) (r : {c // c ≠ b} → Fin n) (j k : Fin n) :
    θ j * Q b (joinT b k r) - envelopeAuctionP θ Q b (joinT b k r) ≤
      θ j * Q b (joinT b j r) - envelopeAuctionP θ Q b (joinT b j r) := by
  rw [envelopeAuctionP_joinT, envelopeAuctionP_joinT, ← ownQ_fin Q b r k, ← ownQ_fin Q b r j]
  exact envelopeP_isIC hθ (ownQ_mono hQ b r) j j.2 k k.2

/-- Hence the envelope auction is Bayesian IC. -/
theorem envelopeAuction_isBIC (hf : ∀ k < n, 0 < f k) (hθ : MonotoneOn θ (Set.Iio n))
    {Q : B → (B → Fin n) → ℝ} (hQ : IsOwnMonotone Q) :
    IsBICAuction n θ f Q (envelopeAuctionP θ Q) := by
  intro b j hj k hk
  simp only [discInterimP]
  rw [discInterimQ_eq hf Q b ⟨k, hk⟩, discInterimQ_eq hf _ b ⟨k, hk⟩,
    discInterimQ_eq hf Q b ⟨j, hj⟩, discInterimQ_eq hf _ b ⟨j, hj⟩, mul_sum, mul_sum,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun r _ => ?_
  have h := envelopeAuction_dsic hθ hQ b r ⟨j, hj⟩ ⟨k, hk⟩
  have hR := restProb_nonneg hf b r
  simp only at h
  nlinarith

/-- The envelope auction is interim IR when the allocation is nonnegative. -/
theorem envelopeAuction_isIR (hf : ∀ k < n, 0 < f k) (hθ : MonotoneOn θ (Set.Iio n))
    {Q : B → (B → Fin n) → ℝ} (hQ0 : ∀ b t, 0 ≤ Q b t) :
    IsIRAuction n θ f Q (envelopeAuctionP θ Q) := by
  intro b j hj
  simp only [discInterimP]
  rw [discInterimQ_eq hf Q b ⟨j, hj⟩, discInterimQ_eq hf _ b ⟨j, hj⟩, mul_sum, ← sum_sub_distrib]
  refine sum_nonneg fun r _ => ?_
  have h := envelopeP_isIR hθ (q := ownQ Q b r) (fun i hi => by
    simp only [ownQ, hi, dite_true]; exact hQ0 _ _) j hj
  rw [envelopeAuctionP_joinT]
  have e : ownQ Q b r j = Q b (joinT b ⟨j, hj⟩ r) := by simp [ownQ, hj]
  have h2 := mul_nonneg (restProb_nonneg hf b r) h
  rw [e] at h2
  linarith

omit [Fintype B] in
/-- The envelope auction is **ex post IR**: every bidder's realized payoff is its rent
`∑_{i < t_b} (θ_{i+1} − θ_i) Q_b(i, t_{−b}) ≥ 0`. -/
theorem envelopeAuction_expostIR (hθ : MonotoneOn θ (Set.Iio n)) {Q : B → (B → Fin n) → ℝ}
    (hQ0 : ∀ b t, 0 ≤ Q b t) (b : B) (t : B → Fin n) :
    0 ≤ θ (t b) * Q b t - envelopeAuctionP θ Q b t := by
  have e : Q b t = ownQ Q b (restT b t) (t b) := by rw [ownQ_fin, joinT_restT]
  rw [envelopeAuctionP, envelopeP, e, sub_sub_cancel, rentFloor]
  refine sum_nonneg fun i hi => mul_nonneg ?_ ?_
  · have hi' : i + 1 < n := by have := (t b).2; simp at hi; omega
    exact sub_nonneg.2 (hθ (show i < n by omega) hi' (by omega))
  · unfold ownQ; split_ifs <;> first | exact le_rfl | exact hQ0 _ _

/-- Bidder `b` pays, in expectation, the expected virtual surplus it generates. -/
theorem envelopeAuction_revenue_bidder (hf : ∀ k < n, 0 < f k) (Q : B → (B → Fin n) → ℝ)
    (b : B) :
    ∑ t, profProb n f t * envelopeAuctionP θ Q b t =
      ∑ t, profProb n f t * (Q b t * virtualValue n θ f (t b)) := by
  rw [sum_split b, sum_split b, sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  simp only [profProb_joinT, envelopeAuctionP_joinT, joinT_self]
  have h := envelopeP_revenue (n := n) (θ := θ) (f := f) (ownQ Q b r)
  calc ∑ k : Fin n, f k * restProb f b r * envelopeP θ (ownQ Q b r) k
      = restProb f b r * ∑ k ∈ range n, f k * envelopeP θ (ownQ Q b r) k := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => f k * envelopeP θ (ownQ Q b r) k), mul_sum]
        exact sum_congr rfl fun _ _ => by ring
    _ = restProb f b r * ∑ j ∈ range n, ownQ Q b r j * virtualWeight n θ f j := by rw [h]
    _ = ∑ k : Fin n, f k * restProb f b r * (Q b (joinT b k r) * virtualValue n θ f k) := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => ownQ Q b r j * virtualWeight n θ f j),
          mul_sum]
        refine sum_congr rfl fun k _ => ?_
        have hk := (hf k k.2).ne'
        rw [ownQ_fin, virtualValue, eq_comm,
          show f k * restProb f b r * (Q b (joinT b k r) * (virtualWeight n θ f k / f k)) =
            restProb f b r * (Q b (joinT b k r) * virtualWeight n θ f k) * (f k / f k) by ring,
          div_self hk, mul_one]

/-- **Revenue of the envelope auction = expected virtual surplus.** -/
theorem envelopeAuction_revenue (hf : ∀ k < n, 0 < f k) (Q : B → (B → Fin n) → ℝ) :
    auctionRevenue n f (envelopeAuctionP θ Q) =
      ∑ t : B → Fin n, profProb n f t * ∑ b, Q b t * virtualValue n θ f (t b) := by
  simp only [auctionRevenue, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun b _ => envelopeAuction_revenue_bidder hf Q b

/-! ### The optimal allocation -/

variable (n θ f) in
/-- The bidders with the highest virtual value at `t`. -/
noncomputable def vvWinners (t : B → Fin n) : Finset B :=
  univ.filter fun c => ∀ d, virtualValue n θ f (t d) ≤ virtualValue n θ f (t c)

variable (n θ f) in
/-- **Myerson's allocation**: the object goes to a bidder with the highest virtual value if that
value is positive; ties are split equally. -/
noncomputable def myersonQ (b : B) (t : B → Fin n) : ℝ :=
  if 0 < virtualValue n θ f (t b) ∧ b ∈ vvWinners n θ f t then 1 / (vvWinners n θ f t).card
  else 0

theorem myersonQ_nonneg (b : B) (t : B → Fin n) : 0 ≤ myersonQ n θ f b t := by
  unfold myersonQ; split_ifs <;> positivity

omit [Fintype B] [DecidableEq B] in
theorem card_mul_inv_le_one (s : Finset B) : (s.card : ℝ) * (1 / s.card) ≤ 1 := by
  rcases Nat.eq_zero_or_pos s.card with h | h
  · simp [h]
  · rw [mul_one_div_cancel (by exact_mod_cast h.ne')]

/-- Myerson's allocation hands out at most one object. -/
theorem myersonQ_sum_le (t : B → Fin n) : ∑ b, myersonQ n θ f b t ≤ 1 := by
  calc ∑ b, myersonQ n θ f b t
      ≤ ∑ b, if b ∈ vvWinners n θ f t then 1 / ((vvWinners n θ f t).card : ℝ) else 0 :=
        sum_le_sum fun b _ => by
          unfold myersonQ
          split_ifs with h1 h2 <;> first | exact le_rfl | positivity | exact absurd h1.2 h2
    _ = (vvWinners n θ f t).card * (1 / ((vvWinners n θ f t).card : ℝ)) := by
        rw [← sum_filter, sum_const, filter_mem_eq_inter, univ_inter, nsmul_eq_mul]
    _ ≤ 1 := card_mul_inv_le_one _

/-- **Myerson's allocation maximizes virtual surplus**: it earns `max(0, max_b φ(t_b))`. -/
theorem myersonQ_virtualSurplus (t : B → Fin n) :
    ∑ b, myersonQ n θ f b t * virtualValue n θ f (t b) = maxVirtualValue θ f t := by
  set v := fun b => virtualValue n θ f (t b) with hv
  set M := maxVirtualValue θ f t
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
            have hp : 0 < virtualValue n θ f (t b) := lt_of_lt_of_eq hM this.symm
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

/-- Under regularity, **Myerson's allocation is nondecreasing in the own type**. -/
theorem myersonQ_mono (hreg : IsRegularDiscrete n θ f) :
    IsOwnMonotone (myersonQ (B := B) n θ f) := by
  intro b t j k hjk
  set t1 := update t b j
  set t2 := update t b k
  have hvb : virtualValue n θ f (t1 b) ≤ virtualValue n θ f (t2 b) := by
    simp only [t1, t2, update_self]
    exact hreg (show (j : ℕ) < n from j.2) (show (k : ℕ) < n from k.2) hjk
  have hoth : ∀ c, c ≠ b → t1 c = t2 c := fun c hc => by simp [t1, t2, hc]
  unfold myersonQ
  by_cases h1 : 0 < virtualValue n θ f (t1 b) ∧ b ∈ vvWinners n θ f t1
  · have hb1 := h1.2
    simp only [vvWinners, mem_filter, mem_univ, true_and] at hb1
    -- `b` still wins at the higher type, and the set of winners can only shrink
    have hb2 : ∀ d, virtualValue n θ f (t2 d) ≤ virtualValue n θ f (t2 b) := fun d => by
      by_cases hd : d = b
      · rw [hd]
      · rw [← hoth d hd]; exact (hb1 d).trans hvb
    have h2 : 0 < virtualValue n θ f (t2 b) ∧ b ∈ vvWinners n θ f t2 :=
      ⟨h1.1.trans_le hvb, by simpa [vvWinners] using hb2⟩
    have hsub : vvWinners n θ f t2 ⊆ vvWinners n θ f t1 := fun c hc => by
      simp only [vvWinners, mem_filter, mem_univ, true_and] at hc ⊢
      have hcb : virtualValue n θ f (t1 b) ≤ virtualValue n θ f (t2 c) := hvb.trans (hc b)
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

/-! ### Myerson's theorem -/

/-- **Myerson's optimal auction** (1981), discrete types, symmetric independent bidders: with
positive type probabilities, nondecreasing values and regular virtual values, the auction that
gives the object to a bidder with the highest positive virtual value (ties split equally) and
charges ex post envelope payments is dominant-strategy IC, ex post IR, Bayesian IC and interim
IR, allocates at most one object,
earns `E[max(0, max_b φ(t_b))]`, and earns at least as much as every Bayesian IC, interim IR
auction that allocates at most one object. -/
theorem myerson_optimal_auction (hf : ∀ k < n, 0 < f k) (hθ : MonotoneOn θ (Set.Iio n))
    (hreg : IsRegularDiscrete n θ f) :
    (∀ (b : B) (r : {c // c ≠ b} → Fin n) (j k : Fin n),
      θ j * myersonQ n θ f b (joinT b k r) -
          envelopeAuctionP θ (myersonQ n θ f) b (joinT b k r) ≤
        θ j * myersonQ n θ f b (joinT b j r) -
          envelopeAuctionP θ (myersonQ n θ f) b (joinT b j r)) ∧
    (∀ (b : B) (t : B → Fin n),
      0 ≤ θ (t b) * myersonQ n θ f b t - envelopeAuctionP θ (myersonQ n θ f) b t) ∧
    IsBICAuction n θ f (myersonQ (B := B) n θ f) (envelopeAuctionP θ (myersonQ n θ f)) ∧
    IsIRAuction n θ f (myersonQ (B := B) n θ f) (envelopeAuctionP θ (myersonQ n θ f)) ∧
    (∀ t, ∑ b, myersonQ (B := B) n θ f b t ≤ 1) ∧
    auctionRevenue n f (envelopeAuctionP θ (myersonQ (B := B) n θ f)) =
      ∑ t : B → Fin n, profProb n f t * maxVirtualValue θ f t ∧
    ∀ Q P : B → (B → Fin n) → ℝ, (∀ (b : B) (t : B → Fin n), 0 ≤ Q b t) →
      (∀ t : B → Fin n, ∑ b, Q b t ≤ 1) →
      IsBICAuction n θ f Q P → IsIRAuction n θ f Q P →
      auctionRevenue n f P ≤
        auctionRevenue n f (envelopeAuctionP θ (myersonQ (B := B) n θ f)) := by
  have hrev : auctionRevenue n f (envelopeAuctionP θ (myersonQ (B := B) n θ f)) =
      ∑ t : B → Fin n, profProb n f t * maxVirtualValue θ f t := by
    rw [envelopeAuction_revenue hf]
    exact sum_congr rfl fun t _ => by rw [myersonQ_virtualSurplus]
  refine ⟨envelopeAuction_dsic hθ (myersonQ_mono hreg),
    envelopeAuction_expostIR hθ myersonQ_nonneg, envelopeAuction_isBIC hf hθ (myersonQ_mono hreg),
    envelopeAuction_isIR hf hθ myersonQ_nonneg, myersonQ_sum_le, hrev,
    fun Q P hQ0 hQ1 hIC hIR => ?_⟩
  rw [hrev]
  exact auctionRevenue_le_max_virtualValue hf hQ0 hQ1 hIC hIR

/-! ### Witness -/

/-- Two equally likely types with values `1, 2`: virtual values `0, 2`, regular. -/
theorem myerson_witness_regular :
    IsRegularDiscrete 2 (fun j => (j : ℝ) + 1) (fun _ => 1 / 2) := by
  intro j hj k hk hjk
  simp only [Set.mem_Iio] at hj hk
  interval_cases j <;> interval_cases k <;> simp_all [virtualWeight, upperMass]

/-- In the witness, two bidders with the high type tie and each gets the object with
probability `1/2`. -/
theorem myerson_witness_tie (b : Fin 2) :
    myersonQ 2 (fun j => (j : ℝ) + 1) (fun _ => 1 / 2) b (fun _ => 1) = 1 / 2 := by
  have hv : 0 < virtualValue 2 (fun j => (j : ℝ) + 1) (fun _ => 1 / 2) ((1 : Fin 2) : ℕ) := by
    norm_num [virtualValue, virtualWeight, upperMass]
  have hW : vvWinners 2 (fun j => (j : ℝ) + 1) (fun _ => 1 / 2) (fun _ : Fin 2 => (1 : Fin 2)) =
      univ := by
    ext c; simp [vvWinners]
  simp only [myersonQ, hW, hv, mem_univ, and_true]
  norm_num

/-- In the witness, the low type has virtual value `0` and is never served (reserve price). -/
theorem myerson_witness_reserve (b : Fin 2) :
    myersonQ 2 (fun j => (j : ℝ) + 1) (fun _ => 1 / 2) b (fun _ => 0) = 0 := by
  have hv : virtualValue 2 (fun j => (j : ℝ) + 1) (fun _ => 1 / 2) ((0 : Fin 2) : ℕ) = 0 := by
    norm_num [virtualValue, virtualWeight, upperMass]
  simp only [myersonQ, hv, lt_irrefl, false_and, ↓reduceIte]

end Econ
