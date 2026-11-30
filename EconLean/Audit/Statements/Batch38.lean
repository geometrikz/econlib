/-
# Frozen statements: stable strategy-proof matching exists iff one side has at most two agents

Headline statements of `Matching/StableStrategyProofSmall`, copied after the adversarial review
recorded in `Audit/REVIEW-batch38.md`. Each is closed by the library theorem, so if a library
statement is ever weakened this file stops compiling. Do not edit a statement here without a new
review.
-/
module

public import EconLean.Matching.StableStrategyProofSmall

@[expose] public section

namespace Econ.Audit

open Econ

theorem frozen_daMatching_women_strategyproof_of_card_le_two {M W : Type*} [Fintype M]
    [Fintype W] [DecidableEq W] [DecidableEq M] (hM : Fintype.card M ≤ 2) (um : M → W → ℝ)
    (uw uw' : W → M → ℝ) (hum : ∀ m, Function.Injective (um m))
    (huw : ∀ w, Function.Injective (uw w)) {w : W} (huw'w : Function.Injective (uw' w))
    (hsame : ∀ w'', w'' ≠ w → uw' w'' = uw w'') :
    ¬ WImproves uw (daMatching um uw) (daMatching um uw') w :=
  daMatching_women_strategyproof_of_card_le_two hM um uw uw' hum huw huw'w hsame

theorem frozen_womenDA_isMatchingStrategyProof_of_card_le_two {M W : Type*} [Fintype M]
    [Fintype W] [DecidableEq W] [DecidableEq M] (hW : Fintype.card W ≤ 2) :
    IsStableMatchingMechanism (womenDA (M := M) (W := W)) ∧
      IsMatchingStrategyProof (womenDA (M := M) (W := W)) :=
  ⟨isStableMatchingMechanism_womenDA, womenDA_isMatchingStrategyProof_of_card_le_two hW⟩

theorem frozen_exists_stable_strategyproof_iff {M W : Type*} [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] :
    (∃ Φ : (M → W → ℝ) → (W → M → ℝ) → M → Option W,
      IsStableMatchingMechanism Φ ∧ IsMatchingStrategyProof Φ) ↔
      Fintype.card M ≤ 2 ∨ Fintype.card W ≤ 2 :=
  exists_stable_strategyproof_iff

end Econ.Audit
