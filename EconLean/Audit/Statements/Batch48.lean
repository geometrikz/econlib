/-
# Frozen statements: Myerson's optimal auction with asymmetric bidders

Headline statements of `Mechanism/OptimalAuctionAsym`, copied after the adversarial review
recorded in `Audit/REVIEW-batch48.md`. Each is closed by the library theorem, so if a library
statement is ever weakened this file stops compiling. Do not edit a statement here without a new
review.
-/
module

public import EconLean.Mechanism.OptimalAuctionAsym

@[expose] public section

namespace Econ.AsymAuction.Audit

open Finset

variable {B : Type*} [Fintype B] [DecidableEq B] {n : ℕ} {θ f : B → ℕ → ℝ}

theorem frozen_b48_auctionRevenue_le_virtualSurplus (hf : ∀ b, ∀ k < n, 0 < f b k)
    {Q P : B → (B → Fin n) → ℝ} (hIC : IsBICAuction n θ f Q P) (hIR : IsIRAuction n θ f Q P) :
    auctionRevenue n f P ≤
      ∑ t : B → Fin n, profProb n f t * ∑ b, Q b t * virtualValue n θ f b (t b) :=
  Econ.AsymAuction.auctionRevenue_le_virtualSurplus hf hIC hIR

theorem frozen_b48_auctionRevenue_le_max_virtualValue (hf : ∀ b, ∀ k < n, 0 < f b k)
    {Q P : B → (B → Fin n) → ℝ} (hQ0 : ∀ b t, 0 ≤ Q b t) (hQ1 : ∀ t, ∑ b, Q b t ≤ 1)
    (hIC : IsBICAuction n θ f Q P) (hIR : IsIRAuction n θ f Q P) :
    auctionRevenue n f P ≤ ∑ t : B → Fin n, profProb n f t * maxVirtualValue n θ f t :=
  Econ.AsymAuction.auctionRevenue_le_max_virtualValue hf hQ0 hQ1 hIC hIR

theorem frozen_b48_envelopeAuction_revenue (hf : ∀ b, ∀ k < n, 0 < f b k)
    (Q : B → (B → Fin n) → ℝ) :
    auctionRevenue n f (envelopeAuctionP θ Q) =
      ∑ t : B → Fin n, profProb n f t * ∑ b, Q b t * virtualValue n θ f b (t b) :=
  Econ.AsymAuction.envelopeAuction_revenue hf Q

theorem frozen_b48_myersonQ_mono (hreg : ∀ b, IsRegularDiscrete n (θ b) (f b)) :
    IsOwnMonotone (myersonQ (B := B) n θ f) :=
  Econ.AsymAuction.myersonQ_mono hreg

theorem frozen_b48_myerson_optimal_auction (hf : ∀ b, ∀ k < n, 0 < f b k)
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
      auctionRevenue n f P ≤ auctionRevenue n f (envelopeAuctionP θ (myersonQ n θ f)) :=
  Econ.AsymAuction.myerson_optimal_auction hf hθ hreg

theorem frozen_b48_myerson_inefficient :
    asymθ 1 ((![0, 1] : Fin 2 → Fin 2) 1) < asymθ 0 ((![0, 1] : Fin 2 → Fin 2) 0) ∧
      myersonQ 2 asymθ asymF 1 ![0, 1] = 1 ∧ myersonQ 2 asymθ asymF 0 ![0, 1] = 0 :=
  Econ.AsymAuction.myerson_inefficient

theorem frozen_b48_asym_hypotheses :
    (∀ b, ∀ k < 2, 0 < asymF b k) ∧ (∀ b, MonotoneOn (asymθ b) (Set.Iio 2)) ∧
      ∀ b, IsRegularDiscrete 2 (asymθ b) (asymF b) :=
  Econ.AsymAuction.asym_hypotheses

theorem frozen_b48_isBICAuction_const (θ₀ g : ℕ → ℝ) (Q P : B → (B → Fin n) → ℝ) :
    IsBICAuction n (fun _ => θ₀) (fun _ => g) Q P ↔ Econ.IsBICAuction n θ₀ g Q P :=
  Econ.AsymAuction.isBICAuction_const θ₀ g Q P

end Econ.AsymAuction.Audit
