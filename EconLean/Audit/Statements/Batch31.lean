/-
# Frozen statements: no stable matching mechanism is strategy-proof

Headline statements of `Matching/StableImpossibility`, copied after the adversarial review
recorded in `Audit/REVIEW-batch31.md`. Each is closed by the library theorem, so if a library
statement is ever weakened this file stops compiling. Do not edit a statement here without a new
review.
-/
module

public import EconLean.Matching.StableImpossibility

@[expose] public section

namespace Econ.Audit

open Econ

theorem frozen_wImproves_def {M W : Type*} (uw : W → M → ℝ) (μ μ' : M → Option W) (w : W) :
    WImproves uw μ μ' w ↔ ∃ m', μ' m' = some w ∧ ∀ m, μ m = some w → uw w m < uw w m' :=
  Iff.rfl

theorem frozen_isStableMatchingMechanism_def {M W : Type*}
    (Φ : (M → W → ℝ) → (W → M → ℝ) → M → Option W) :
    IsStableMatchingMechanism Φ ↔ ∀ um uw, (∀ m, Function.Injective (um m)) →
      (∀ w, Function.Injective (uw w)) → IsStableMatching um uw (Φ um uw) :=
  Iff.rfl

theorem frozen_isMatchingStrategyProof_def {M W : Type*}
    (Φ : (M → W → ℝ) → (W → M → ℝ) → M → Option W) :
    IsMatchingStrategyProof Φ ↔ ∀ um uw, (∀ m, Function.Injective (um m)) →
      (∀ w, Function.Injective (uw w)) →
      (∀ m um', (∀ m'', m'' ≠ m → um' m'' = um m'') → Function.Injective (um' m) →
        ¬ Improves um (Φ um uw) (Φ um' uw) m) ∧
      (∀ w uw', (∀ w'', w'' ≠ w → uw' w'' = uw w'') → Function.Injective (uw' w) →
        ¬ WImproves uw (Φ um uw) (Φ um uw') w) :=
  Iff.rfl

theorem frozen_isStableMatchingMechanism_daMatching {M W : Type*} [Fintype M] [Fintype W]
    [DecidableEq W] : IsStableMatchingMechanism (daMatching (M := M) (W := W)) :=
  isStableMatchingMechanism_daMatching

theorem frozen_isMatchingStrategyProof_const {M W : Type*} (μ : M → Option W) :
    IsMatchingStrategyProof (fun _ _ => μ) :=
  isMatchingStrategyProof_const μ

theorem frozen_not_stable_strategyproof
    (Φ : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Option (Fin 3))
    (hΦ : IsStableMatchingMechanism Φ) : ¬ IsMatchingStrategyProof Φ :=
  not_stable_strategyproof Φ hΦ

theorem frozen_daMatching_women_manipulable :
    daMatching (natU rothMen) (natU rothWomen) = rothMenOpt ∧
      daMatching (natU rothMen) (natU rothWomen') = rothWomenOpt ∧
      (∀ w, w ≠ 0 → natU rothWomen' w = natU rothWomen w) ∧
      Function.Injective (natU rothWomen' 0) ∧
      WImproves (natU rothWomen) (daMatching (natU rothMen) (natU rothWomen))
        (daMatching (natU rothMen) (natU rothWomen')) 0 :=
  daMatching_women_manipulable

theorem frozen_not_matchingStrategyProof_daMatching :
    ¬ IsMatchingStrategyProof (daMatching (M := Fin 3) (W := Fin 3)) :=
  not_matchingStrategyProof_daMatching

end Econ.Audit
