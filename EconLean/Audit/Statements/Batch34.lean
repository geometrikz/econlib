/-
# Frozen statements: Roth's impossibility on every market with at least three agents per side

Headline statements of `Matching/StableImpossibilityGeneral`, copied after the adversarial review
recorded in `Audit/REVIEW-batch34.md`. Each is closed by the library theorem, so if a library
statement is ever weakened this file stops compiling. Do not edit a statement here without a new
review.
-/
module

public import EconLean.Matching.StableImpossibilityGeneral

@[expose] public section

namespace Econ.Audit

open Econ

theorem frozen_not_stable_strategyproof_of_embedding {M W : Type*} [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] (eM : Fin 3 ↪ M) (eW : Fin 3 ↪ W)
    (Φ : (M → W → ℝ) → (W → M → ℝ) → M → Option W)
    (hΦ : IsStableMatchingMechanism Φ) : ¬ IsMatchingStrategyProof Φ :=
  not_stable_strategyproof_of_embedding eM eW Φ hΦ

theorem frozen_extU_restrict_stable {M W : Type*} [Fintype M] [Fintype W] [DecidableEq W]
    (eM : Fin 3 ↪ M) (eW : Fin 3 ↪ W) (a b : Fin 3 → Fin 3 → ℕ) {μ : M → Option W}
    (hμ : IsStableMatching (extU eM eW a) (extU eW eM b) μ) :
    ∃ ν : Fin 3 → Option (Fin 3), IsStableMatching (natU a) (natU b) ν ∧
      (∀ i j, ν i = some j ↔ μ (eM i) = some (eW j)) ∧
      ∀ m j, μ m = some (eW j) → ∃ i, m = eM i ∧ ν i = some j :=
  extU_restrict_stable eM eW a b hμ

theorem frozen_not_stable_strategyproof_of_card {M W : Type*} [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] (hM : 3 ≤ Fintype.card M) (hW : 3 ≤ Fintype.card W)
    (Φ : (M → W → ℝ) → (W → M → ℝ) → M → Option W)
    (hΦ : IsStableMatchingMechanism Φ) : ¬ IsMatchingStrategyProof Φ :=
  not_stable_strategyproof_of_card hM hW Φ hΦ

end Econ.Audit
