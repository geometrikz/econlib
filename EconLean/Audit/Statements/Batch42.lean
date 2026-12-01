/-
# Frozen statements: Myerson–Satterthwaite with ex post budget balance (AGV)

Headline statements of `Mechanism/MyersonSatterthwaiteExPost`, copied after the adversarial
review recorded in `Audit/REVIEW-batch42.md`. Each is closed by the library theorem, so if a
library statement is ever weakened this file stops compiling. Do not edit a statement here
without a new review.
-/
module

public import EconLean.Mechanism.MyersonSatterthwaiteExPost

@[expose] public section

namespace Econ.Audit

open Econ MeasureTheory Set

theorem frozen_exists_efficient_mechanism_expost_iff {aB bB aS bS : ℝ} (μB μS : Measure ℝ)
    [IsProbabilityMeasure μB] [IsProbabilityMeasure μS]
    (hB : ∀ᵐ v ∂μB, v ∈ Icc aB bB) (hS : ∀ᵐ c ∂μS, c ∈ Icc aS bS)
    (hBna : ∀ v, μB {v} = 0) (hSna : ∀ c, μS {c} = 0) :
    (∃ M : TradeMechanism, M.IsEfficientOn aB bB aS bS ∧ M.IsBICOn μB μS aB bB aS bS ∧
      M.IsInterimIROn μB μS aB bB aS bS ∧ (∀ v c, M.tB v c = M.tS v c) ∧
      Integrable (fun p : ℝ × ℝ => M.tB p.1 p.2) (μB.prod μS)) ↔
      ∫ v, ∫ c, (if c < v then v - c else 0) ∂μS ∂μB ≤
        ∫ c, (if c < aB then aB - c else 0) ∂μS + ∫ v, (if bS < v then v - bS else 0) ∂μB :=
  exists_efficient_mechanism_expost_iff μB μS hB hS hBna hSna

theorem frozen_exists_efficient_mechanism_expost_of_le {aB bB aS bS : ℝ} (μB μS : Measure ℝ)
    [IsProbabilityMeasure μB] [IsProbabilityMeasure μS]
    (hB : ∀ᵐ v ∂μB, v ∈ Icc aB bB) (hS : ∀ᵐ c ∂μS, c ∈ Icc aS bS)
    (h : ∫ v, ∫ c, (if c < v then v - c else 0) ∂μS ∂μB ≤
        ∫ c, (if c < aB then aB - c else 0) ∂μS + ∫ v, (if bS < v then v - bS else 0) ∂μB) :
    ∃ M : TradeMechanism, M.IsEfficientOn aB bB aS bS ∧ M.IsBICOn μB μS aB bB aS bS ∧
      M.IsInterimIROn μB μS aB bB aS bS ∧ (∀ v c, M.tB v c = M.tS v c) ∧
      Integrable (fun p : ℝ × ℝ => M.tB p.1 p.2) (μB.prod μS) ∧
      (∀ v, Integrable (M.tB v) μS) ∧ ∀ c, Integrable (fun v => M.tS v c) μB :=
  exists_efficient_mechanism_expost_of_le μB μS hB hS h

theorem frozen_agv_isBICOn (M : TradeMechanism) (μB μS : Measure ℝ) [IsProbabilityMeasure μB]
    [IsProbabilityMeasure μS] {aB bB aS bS : ℝ} (hPB : Integrable (M.PB μS) μB)
    (hRS : Integrable (M.RS μB) μS) (hIC : M.IsBICOn μB μS aB bB aS bS) :
    (M.agv μB μS).IsBICOn μB μS aB bB aS bS :=
  M.agv_isBICOn μB μS hPB hRS hIC

theorem frozen_agv_isInterimIROn (M : TradeMechanism) (μB μS : Measure ℝ)
    [IsProbabilityMeasure μB] [IsProbabilityMeasure μS] {aB bB aS bS : ℝ}
    (hPB : Integrable (M.PB μS) μB) (hRS : Integrable (M.RS μB) μS)
    (hBB : M.IsExAnteBudgetBalanced μB μS) (hIR : M.IsInterimIROn μB μS aB bB aS bS) :
    (M.agv μB μS).IsInterimIROn μB μS aB bB aS bS :=
  M.agv_isInterimIROn μB μS hPB hRS hBB hIR

theorem frozen_agv_RS (M : TradeMechanism) (μB μS : Measure ℝ) [IsProbabilityMeasure μB]
    (hPB : Integrable (M.PB μS) μB) (c : ℝ) : (M.agv μB μS).RS μB c = M.RS μB c :=
  M.agv_RS μB μS hPB c

end Econ.Audit
