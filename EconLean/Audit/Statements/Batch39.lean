/-
# Frozen statements: Myerson–Satterthwaite with separate type supports

Headline statements of `Mechanism/MyersonSatterthwaiteSupports`, copied after the adversarial
review recorded in `Audit/REVIEW-batch39.md`. Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling. Do not edit a statement here
without a new review.
-/
module

public import EconLean.Mechanism.MyersonSatterthwaiteSupports

@[expose] public section

namespace Econ.Audit

open Econ MeasureTheory Set

theorem frozen_myerson_satterthwaite_supports {aB bB aS bS : ℝ} (μB μS : Measure ℝ)
    [IsProbabilityMeasure μB] [IsProbabilityMeasure μS]
    (hB : ∀ᵐ v ∂μB, v ∈ Icc aB bB) (hS : ∀ᵐ c ∂μS, c ∈ Icc aS bS)
    (hBna : ∀ v, μB {v} = 0) (hSna : ∀ c, μS {c} = 0)
    (hgain : ∫ c, (if c < aB then aB - c else 0) ∂μS + ∫ v, (if bS < v then v - bS else 0) ∂μB <
      ∫ v, ∫ c, (if c < v then v - c else 0) ∂μS ∂μB)
    (M : TradeMechanism) (he : M.IsEfficientOn aB bB aS bS) (hIC : M.IsBICOn μB μS aB bB aS bS)
    (hIR : M.IsInterimIROn μB μS aB bB aS bS) (hBB : M.IsExAnteBudgetBalanced μB μS) :
    False :=
  myerson_satterthwaite_supports μB μS hB hS hBna hSna hgain M he hIC hIR hBB

theorem frozen_postedPrice_ok {aB bB aS bS p : ℝ} (μB μS : Measure ℝ) [IsProbabilityMeasure μB]
    [IsProbabilityMeasure μS] (hp₁ : bS ≤ p) (hp₂ : p ≤ aB) :
    (postedPrice p).IsEfficientOn aB bB aS bS ∧ (postedPrice p).IsBICOn μB μS aB bB aS bS ∧
      (postedPrice p).IsInterimIROn μB μS aB bB aS bS ∧
      (postedPrice p).IsExAnteBudgetBalanced μB μS :=
  postedPrice_ok μB μS hp₁ hp₂

theorem frozen_gains_pos_of_separated {aB bB aS bS : ℝ} (μB μS : Measure ℝ)
    [IsProbabilityMeasure μB] [IsProbabilityMeasure μS] (hB : ∀ᵐ v ∂μB, v ∈ Icc aB bB)
    (hS : ∀ᵐ c ∂μS, c ∈ Icc aS bS) (h : bS < aB) :
    0 < ∫ v, ∫ c, (if c < v then v - c else 0) ∂μS ∂μB :=
  gains_pos_of_separated μB μS hB hS h

end Econ.Audit
