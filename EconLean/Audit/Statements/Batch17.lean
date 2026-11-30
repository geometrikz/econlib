/-
# Frozen statements: the perfect folk theorem, revenue equivalence for auctions

Headline statements of `Games/PerfectFolk` and `Mechanism/AuctionRevenue`, copied after the
adversarial review recorded in `Audit/REVIEW-batch17.md`. Each is closed by the library theorem,
so if a library statement is ever weakened this file stops compiling. Do not edit a statement
here without a new review.
-/
module

public import EconLean.Games.PerfectFolk
public import EconLean.Mechanism.AuctionRevenue

@[expose] public section

namespace Econ.Audit

open Finset Function Filter Topology Set Econ

theorem frozen_fmProfile_isSPE {I : Type*} [DecidableEq I] {S : I → Type*} {a m : ∀ j, S j}
    {L : ℕ} {u : I → (∀ j, S j) → ℝ} {δ M : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ i b, |u i b| ≤ M) {v : I → ℝ} (hpun : ∀ i (s : S i), u i (update m i s) ≤ v i)
    (hma : ∀ i, u i m ≤ u i a)
    (hcoop : ∀ i (s : S i), (1 - δ) * u i (update a i s) + δ * fmValue u δ a m i L ≤ u i a)
    (hpunish : ∀ i, v i ≤ fmValue u δ a m i L) :
    IsRepeatedSPE u δ (fmProfile a m L) :=
  fmProfile_isSPE hδ0 hδ1 hM hpun hma hcoop hpunish

theorem frozen_perfect_folk_mutualMinmax {I : Type*} [DecidableEq I] [Finite I] {S : I → Type*}
    {a m : ∀ j, S j} {u : I → (∀ j, S j) → ℝ} {M : ℝ} (hM : ∀ i b, |u i b| ≤ M) {v : I → ℝ}
    (hpun : ∀ i (s : S i), u i (update m i s) ≤ v i) (hgain : ∀ i, v i < u i a) :
    ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∃ L : ℕ, IsRepeatedSPE u δ (fmProfile a m L) ∧
      ∀ t, pathFrom (fmProfile a m L) [] t = a :=
  perfect_folk_mutualMinmax hM hpun hgain

theorem frozen_perfect_folk_twoPlayer {S : Bool → Type*} [∀ j, Fintype (S j)]
    [∀ j, Nonempty (S j)] {u : Bool → (∀ j, S j) → ℝ} {a : ∀ j, S j}
    (hgain : ∀ i, pureMinmax u i < u i a) :
    ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∃ σ : RepeatedProfile S, IsRepeatedSPE u δ σ ∧
      ∀ t, pathFrom σ [] t = a :=
  perfect_folk_twoPlayer hgain

theorem frozen_prodExpect_resample {I : Type*} [Fintype I] [DecidableEq I]
    {F : I → SimpleLottery} (i : I) (g : (I → ℝ) → ℝ) :
    prodExpect F g = (F i).expect fun x => prodExpect F fun θ => g (update θ i x) :=
  prodExpect_resample i g

theorem frozen_auction_revenue_equivalence {I : Type*} [Fintype I] [DecidableEq I]
    {F : I → SimpleLottery} {a b : ℝ} (hF : ∀ j, ∀ x ∈ (F j).prob.support, x ∈ Icc a b)
    {Q Q' P P' : I → (I → ℝ) → ℝ}
    (hIC : IsAuctionBIC F Q P a b) (hIC' : IsAuctionBIC F Q' P' a b)
    (hQ : ∀ i, ∀ x ∈ Icc a b, interimQ F Q i x = interimQ F Q' i x)
    (hU : ∀ i, infoRent (interimQ F Q i) (interimP F P i) a =
      infoRent (interimQ F Q' i) (interimP F P' i) a) :
    expectedRevenue F P = expectedRevenue F P' :=
  auction_revenue_equivalence hF hIC hIC' hQ hU

theorem frozen_isAuctionBIC_of_expostIC {I : Type*} [Fintype I] [DecidableEq I]
    {F : I → SimpleLottery} {Q P : I → (I → ℝ) → ℝ} {a b : ℝ} (h : IsExPostIC Q P a b) :
    IsAuctionBIC F Q P a b :=
  isAuctionBIC_of_expostIC h

end Econ.Audit
