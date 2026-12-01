/-
# Frozen statements: the converse of Myerson–Satterthwaite (VCG with participation fees)

Headline statements of `Mechanism/MyersonSatterthwaiteConverse`, copied after the adversarial
review recorded in `Audit/REVIEW-batch40.md`. Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling. Do not edit a statement here
without a new review.
-/
module

public import EconLean.Mechanism.MyersonSatterthwaiteConverse

@[expose] public section

namespace Econ.Audit

open Econ MeasureTheory Set

theorem frozen_exists_efficient_mechanism_iff {aB bB aS bS : ℝ} (μB μS : Measure ℝ)
    [IsProbabilityMeasure μB] [IsProbabilityMeasure μS]
    (hB : ∀ᵐ v ∂μB, v ∈ Icc aB bB) (hS : ∀ᵐ c ∂μS, c ∈ Icc aS bS)
    (hBna : ∀ v, μB {v} = 0) (hSna : ∀ c, μS {c} = 0) :
    (∃ M : TradeMechanism, M.IsEfficientOn aB bB aS bS ∧ M.IsBICOn μB μS aB bB aS bS ∧
      M.IsInterimIROn μB μS aB bB aS bS ∧ M.IsExAnteBudgetBalanced μB μS) ↔
      ∫ v, ∫ c, (if c < v then v - c else 0) ∂μS ∂μB ≤
        ∫ c, (if c < aB then aB - c else 0) ∂μS + ∫ v, (if bS < v then v - bS else 0) ∂μB :=
  exists_efficient_mechanism_iff μB μS hB hS hBna hSna

theorem frozen_vcgFees_budget_iff {aB bB aS bS : ℝ} (μB μS : Measure ℝ)
    [IsProbabilityMeasure μB] [IsProbabilityMeasure μS]
    (hB : ∀ᵐ v ∂μB, v ∈ Icc aB bB) (hS : ∀ᵐ c ∂μS, c ∈ Icc aS bS) (FB FS : ℝ) :
    (vcgFees FB FS).IsExAnteBudgetBalanced μB μS ↔
      ∫ v, ∫ c, (if c < v then v - c else 0) ∂μS ∂μB ≤ FB + FS :=
  vcgFees_budget_iff μB μS hB hS FB FS

theorem frozen_exists_efficient_mechanism_exact {aB bB aS bS : ℝ} (μB μS : Measure ℝ)
    [IsProbabilityMeasure μB] [IsProbabilityMeasure μS]
    (hB : ∀ᵐ v ∂μB, v ∈ Icc aB bB) (hS : ∀ᵐ c ∂μS, c ∈ Icc aS bS)
    (h : ∫ v, ∫ c, (if c < v then v - c else 0) ∂μS ∂μB ≤
        ∫ c, (if c < aB then aB - c else 0) ∂μS + ∫ v, (if bS < v then v - bS else 0) ∂μB) :
    ∃ M : TradeMechanism, M.IsEfficientOn aB bB aS bS ∧ M.IsBICOn μB μS aB bB aS bS ∧
      M.IsInterimIROn μB μS aB bB aS bS ∧
      ∫ c, M.RS μB c ∂μS = ∫ v, M.PB μS v ∂μB :=
  exists_efficient_mechanism_exact μB μS hB hS h

end Econ.Audit
