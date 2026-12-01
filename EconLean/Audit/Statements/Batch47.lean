/-
# Frozen statements: Myerson's optimal auction attains the revenue bound

Headline statements of `Mechanism/OptimalAuctionAttain`, copied after the adversarial review
recorded in `Audit/REVIEW-batch47.md`. Each is closed by the library theorem, so if a library
statement is ever weakened this file stops compiling. Do not edit a statement here without a new
review.
-/
module

public import EconLean.Mechanism.OptimalAuctionAttain

@[expose] public section

namespace Econ.Audit

open Econ Finset

variable {B : Type*} [Fintype B] [DecidableEq B] {n : ℕ} {θ f : ℕ → ℝ}

omit [Fintype B] in
theorem frozen_b47_envelopeAuction_dsic (hθ : MonotoneOn θ (Set.Iio n))
    {Q : B → (B → Fin n) → ℝ} (hQ : IsOwnMonotone Q) (b : B) (r : {c // c ≠ b} → Fin n)
    (j k : Fin n) :
    θ j * Q b (joinT b k r) - envelopeAuctionP θ Q b (joinT b k r) ≤
      θ j * Q b (joinT b j r) - envelopeAuctionP θ Q b (joinT b j r) :=
  envelopeAuction_dsic hθ hQ b r j k

theorem frozen_b47_envelopeAuction_isBIC (hf : ∀ k < n, 0 < f k)
    (hθ : MonotoneOn θ (Set.Iio n)) {Q : B → (B → Fin n) → ℝ} (hQ : IsOwnMonotone Q) :
    IsBICAuction n θ f Q (envelopeAuctionP θ Q) :=
  envelopeAuction_isBIC hf hθ hQ

theorem frozen_b47_envelopeAuction_isIR (hf : ∀ k < n, 0 < f k)
    (hθ : MonotoneOn θ (Set.Iio n)) {Q : B → (B → Fin n) → ℝ} (hQ0 : ∀ b t, 0 ≤ Q b t) :
    IsIRAuction n θ f Q (envelopeAuctionP θ Q) :=
  envelopeAuction_isIR hf hθ hQ0

omit [Fintype B] in
theorem frozen_b47_envelopeAuction_expostIR (hθ : MonotoneOn θ (Set.Iio n))
    {Q : B → (B → Fin n) → ℝ} (hQ0 : ∀ b t, 0 ≤ Q b t) (b : B) (t : B → Fin n) :
    0 ≤ θ (t b) * Q b t - envelopeAuctionP θ Q b t :=
  envelopeAuction_expostIR hθ hQ0 b t

theorem frozen_b47_envelopeAuction_revenue (hf : ∀ k < n, 0 < f k)
    (Q : B → (B → Fin n) → ℝ) :
    auctionRevenue n f (envelopeAuctionP θ Q) =
      ∑ t : B → Fin n, profProb n f t * ∑ b, Q b t * virtualValue n θ f (t b) :=
  envelopeAuction_revenue hf Q

theorem frozen_b47_myersonQ_mono (hreg : IsRegularDiscrete n θ f) :
    IsOwnMonotone (myersonQ (B := B) n θ f) :=
  myersonQ_mono hreg

theorem frozen_b47_myersonQ_virtualSurplus (t : B → Fin n) :
    ∑ b, myersonQ n θ f b t * virtualValue n θ f (t b) = maxVirtualValue θ f t :=
  myersonQ_virtualSurplus t

theorem frozen_b47_myerson_optimal_auction (hf : ∀ k < n, 0 < f k)
    (hθ : MonotoneOn θ (Set.Iio n)) (hreg : IsRegularDiscrete n θ f) :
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
        auctionRevenue n f (envelopeAuctionP θ (myersonQ (B := B) n θ f)) :=
  myerson_optimal_auction hf hθ hreg

end Econ.Audit
