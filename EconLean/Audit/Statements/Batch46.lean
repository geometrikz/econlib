/-
# Frozen statements: Myerson's revenue bound for auctions with many bidders

Headline statements of `Mechanism/OptimalAuction`, copied after the adversarial review recorded
in `Audit/REVIEW-batch46.md`. Each is closed by the library theorem, so if a library statement
is ever weakened this file stops compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Mechanism.OptimalAuction

@[expose] public section

namespace Econ.Audit

open Econ Finset

variable {B : Type*} [Fintype B] [DecidableEq B] {n : ℕ} {θ f : ℕ → ℝ}

theorem frozen_b46_auctionRevenue_le_virtualSurplus (hf : ∀ k < n, 0 < f k)
    {Q P : B → (B → Fin n) → ℝ}
    (hIC : IsBICAuction n θ f Q P) (hIR : IsIRAuction n θ f Q P) :
    auctionRevenue n f P ≤
      ∑ t : B → Fin n, profProb n f t * ∑ b, Q b t * virtualValue n θ f (t b) :=
  auctionRevenue_le_virtualSurplus hf hIC hIR

theorem frozen_b46_auctionRevenue_le_max_virtualValue (hf : ∀ k < n, 0 < f k)
    {Q P : B → (B → Fin n) → ℝ} (hQ0 : ∀ b t, 0 ≤ Q b t) (hQ1 : ∀ t, ∑ b, Q b t ≤ 1)
    (hIC : IsBICAuction n θ f Q P) (hIR : IsIRAuction n θ f Q P) :
    auctionRevenue n f P ≤ ∑ t : B → Fin n, profProb n f t * maxVirtualValue θ f t :=
  auctionRevenue_le_max_virtualValue hf hQ0 hQ1 hIC hIR

theorem frozen_b46_sum_profProb_filter (hsum : ∑ j : Fin n, f j = 1) (b : B) (k : Fin n) :
    ∑ t ∈ univ.filter (fun t : B → Fin n => t b = k), profProb n f t = f k :=
  sum_profProb_filter hsum b k

theorem frozen_b46_envelopeP_isIC (hθ : MonotoneOn θ (Set.Iio n)) {q : ℕ → ℝ}
    (hq : MonotoneOn q (Set.Iio n)) : IsICDiscrete n θ q (envelopeP θ q) :=
  envelopeP_isIC hθ hq

end Econ.Audit
