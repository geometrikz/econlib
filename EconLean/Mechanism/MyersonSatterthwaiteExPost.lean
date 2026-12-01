/-
# The converse of Myerson–Satterthwaite with exact ex post budget balance

d'Aspremont and Gérard-Varet (1979), Arrow (1979); Krishna, *Auction Theory*, Ch. 5 (the budget
can be balanced ex post at no cost); Williams (1999). Setting of
`Mechanism/MyersonSatterthwaiteConverse.lean`: independent values `v ∈ [aB, bB]` and costs
`c ∈ [aS, bS]`.

* `TradeMechanism.agv M` (AGV-style balancing: the standard step from ex ante to ex post budget
  balance through interim transfers, here giving the designer's surplus to the buyer) keeps the
  allocation of `M` and sets both transfers to `PB(v) + RS(c) − E[PB]`, where `PB` and `RS` are
  the interim payment of the buyer and receipt of the seller in `M`. The buyer pays exactly what
  the seller receives at every report profile.
* `agv_PB`, `agv_RS`: interim, the seller receives what it did in `M` and the buyer pays what it
  did in `M` minus the expected surplus `E[PB] − E[RS]` of `M`, a constant.
* `agv_isBICOn`, `agv_isInterimIROn`, `agv_isEfficientOn`: hence the conversion keeps efficiency
  and Bayesian IC, and keeps interim IR when `M` is ex ante (weakly) budget balanced.
* `exists_efficient_mechanism_expost_of_le`: under `E[(v − c)⁺] ≤ E[(aB − c)⁺] + E[(v − bS)⁺]`,
  an efficient, Bayesian IC, interim IR mechanism with `tB = tS` everywhere exists: AGV applied
  to VCG with fees. Its transfers are jointly integrable and every section is integrable, so the
  interim payments are genuine expectations at every type.
* `exists_efficient_mechanism_expost_iff`: with atomless distributions this is an equivalence
  (the converse is `myerson_satterthwaite_supports_expost`), closing the item left open in
  `Mechanism/MyersonSatterthwaiteConverse.lean`.

Scope: individual rationality stays interim; the AGV transfers can make a trader lose ex post.
Joint integrability of the transfers is a regularity condition in the equivalence (without it the
Bochner integral's junk value `0` would make the existence side trivial). Budget balance is
imposed at every report profile in `ℝ²`; restricting it to the type intervals would sharpen the
impossibility side slightly.
-/
module

public import EconLean.Mechanism.MyersonSatterthwaiteConverse

@[expose] public section

namespace Econ

open MeasureTheory Set Filter

namespace TradeMechanism

variable (M : TradeMechanism) (μB μS : Measure ℝ)

/-- **AGV transfers** for `M`: same allocation; the buyer pays and the seller receives
`PB(v) + RS(c) − E[PB]`. -/
noncomputable def agv : TradeMechanism where
  x := M.x
  tB := fun v c => M.PB μS v + M.RS μB c - ∫ v', M.PB μS v' ∂μB
  tS := fun v c => M.PB μS v + M.RS μB c - ∫ v', M.PB μS v' ∂μB

/-- AGV transfers balance the budget at every report profile. -/
theorem agv_tB_eq_tS (v c : ℝ) : (M.agv μB μS).tB v c = (M.agv μB μS).tS v c := rfl

theorem agv_QB (v : ℝ) : (M.agv μB μS).QB μS v = M.QB μS v := rfl

theorem agv_QS (c : ℝ) : (M.agv μB μS).QS μB c = M.QS μB c := rfl

variable [IsProbabilityMeasure μB] [IsProbabilityMeasure μS]

omit [IsProbabilityMeasure μB] in
/-- Interim, the buyer pays what it paid in `M`, minus `M`'s expected surplus. -/
theorem agv_PB (hRS : Integrable (M.RS μB) μS) (v : ℝ) :
    (M.agv μB μS).PB μS v =
      M.PB μS v - (∫ v', M.PB μS v' ∂μB - ∫ c, M.RS μB c ∂μS) := by
  simp only [PB, agv]
  have : (fun c => (∫ c', M.tB v c' ∂μS) + M.RS μB c - ∫ v', ∫ c', M.tB v' c' ∂μS ∂μB) =
      fun c => M.RS μB c + ((∫ c', M.tB v c' ∂μS) - ∫ v', ∫ c', M.tB v' c' ∂μS ∂μB) := by
    funext c; ring
  rw [this, integral_add hRS (integrable_const _), integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

omit [IsProbabilityMeasure μS] in
/-- Interim, the seller receives exactly what it received in `M`. -/
theorem agv_RS (hPB : Integrable (M.PB μS) μB) (c : ℝ) :
    (M.agv μB μS).RS μB c = M.RS μB c := by
  simp only [RS, agv]
  have : (fun v => M.PB μS v + (∫ v', M.tS v' c ∂μB) - ∫ v', M.PB μS v' ∂μB) =
      fun v => M.PB μS v + ((∫ v', M.tS v' c ∂μB) - ∫ v', M.PB μS v' ∂μB) := by
    funext v; ring
  rw [this, integral_add hPB (integrable_const _), integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

variable {aB bB aS bS : ℝ}

omit [IsProbabilityMeasure μB] [IsProbabilityMeasure μS] in
theorem agv_isEfficientOn (he : M.IsEfficientOn aB bB aS bS) :
    (M.agv μB μS).IsEfficientOn aB bB aS bS := he

/-- AGV transfers keep Bayesian IC (the buyer's interim payment moves by a constant). -/
theorem agv_isBICOn (hPB : Integrable (M.PB μS) μB) (hRS : Integrable (M.RS μB) μS)
    (hIC : M.IsBICOn μB μS aB bB aS bS) : (M.agv μB μS).IsBICOn μB μS aB bB aS bS := by
  refine ⟨fun θ hθ r hr => ?_, fun c hc c' hc' => ?_⟩
  · rw [agv_QB, agv_QB, agv_PB M μB μS hRS, agv_PB M μB μS hRS]
    linarith [hIC.1 θ hθ r hr]
  · rw [agv_QS, agv_QS, agv_RS M μB μS hPB, agv_RS M μB μS hPB]
    exact hIC.2 c hc c' hc'

/-- AGV transfers keep interim IR when `M` is ex ante (weakly) budget balanced: the buyer's
interim payment falls by `M`'s expected surplus, the seller's receipt is unchanged. -/
theorem agv_isInterimIROn (hPB : Integrable (M.PB μS) μB) (hRS : Integrable (M.RS μB) μS)
    (hBB : M.IsExAnteBudgetBalanced μB μS) (hIR : M.IsInterimIROn μB μS aB bB aS bS) :
    (M.agv μB μS).IsInterimIROn μB μS aB bB aS bS := by
  refine ⟨fun v hv => ?_, fun c hc => ?_⟩
  · rw [agv_QB, agv_PB M μB μS hRS]
    unfold IsExAnteBudgetBalanced at hBB
    linarith [hIR.1 v hv]
  · rw [agv_QS, agv_RS M μB μS hPB]
    exact hIR.2 c hc

/-- AGV transfers are jointly integrable when the interim transfers of `M` are integrable. -/
theorem agv_integrable (hPB : Integrable (M.PB μS) μB) (hRS : Integrable (M.RS μB) μS) :
    Integrable (fun p : ℝ × ℝ => (M.agv μB μS).tB p.1 p.2) (μB.prod μS) :=
  ((hPB.comp_fst μS).add (hRS.comp_snd μB)).sub (integrable_const _)

/-- Every section of the AGV transfers is integrable, so interim payments are genuine
expectations at every type, not junk values. -/
theorem agv_sections_integrable (hPB : Integrable (M.PB μS) μB) (hRS : Integrable (M.RS μB) μS) :
    (∀ v, Integrable ((M.agv μB μS).tB v) μS) ∧
      ∀ c, Integrable (fun v => (M.agv μB μS).tS v c) μB :=
  ⟨fun _ => ((integrable_const _).add hRS).sub (integrable_const _),
    fun _ => (hPB.add (integrable_const _)).sub (integrable_const _)⟩

end TradeMechanism

open TradeMechanism

section

variable {aB bB aS bS : ℝ} (μB μS : Measure ℝ) [IsProbabilityMeasure μB]
  [IsProbabilityMeasure μS] (hB : ∀ᵐ v ∂μB, v ∈ Icc aB bB) (hS : ∀ᵐ c ∂μS, c ∈ Icc aS bS)

include hS in
/-- The buyer's interim payment in VCG with fees is integrable. -/
theorem vcgFees_PB_integrable (FB FS : ℝ) : Integrable ((vcgFees FB FS).PB μS) μB := by
  have hF : Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then p.2 else 0) (μB.prod μS) := by
    refine Integrable.of_bound ?_ (|aS| + |bS|) ?_
    · exact (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_snd
        measurable_const).aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hS] with p hp
      split_ifs
      · exact norm_le_of_mem_Icc hp
      · simp only [norm_zero]; positivity
  refine (hF.integral_prod_left.add (integrable_const FB)).congr
    (Eventually.of_forall fun v => ?_)
  have hc : Integrable (fun c => if c < v then c else 0) μS := by
    simpa using integrable_ite_lin hS (P := fun c => c < v) measurableSet_Iio 1 0
  simp only [TradeMechanism.PB, vcgFees]
  rw [integral_add hc (integrable_const _), integral_const]
  simp

include hB in
/-- The seller's interim receipt in VCG with fees is integrable. -/
theorem vcgFees_RS_integrable (FB FS : ℝ) : Integrable ((vcgFees FB FS).RS μB) μS := by
  have hG : Integrable (fun p : ℝ × ℝ => if p.1 < p.2 then p.2 else 0) (μS.prod μB) := by
    refine Integrable.of_bound ?_ (|aB| + |bB|) ?_
    · exact (Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_snd
        measurable_const).aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hB] with p hp
      split_ifs
      · exact norm_le_of_mem_Icc hp
      · simp only [norm_zero]; positivity
  refine (hG.integral_prod_left.sub (integrable_const FS)).congr
    (Eventually.of_forall fun c => ?_)
  have hv : Integrable (fun v => if c < v then v else 0) μB := by
    simpa using integrable_ite_lin hB (P := fun v => c < v) measurableSet_Ioi 1 0
  simp only [TradeMechanism.RS, vcgFees]
  rw [integral_sub hv (integrable_const _), integral_const]
  simp

end

/-- **Existence with exact ex post budget balance** (d'Aspremont–Gérard-Varet; Krishna, Ch. 5).
If the expected gains from trade are at most the worst types' VCG rents, there is a mechanism
that is ex post efficient, Bayesian IC and interim IR on the type intervals, in which the buyer
pays exactly what the seller receives at every report profile, with integrable transfers. -/
theorem exists_efficient_mechanism_expost_of_le {aB bB aS bS : ℝ} (μB μS : Measure ℝ)
    [IsProbabilityMeasure μB] [IsProbabilityMeasure μS]
    (hB : ∀ᵐ v ∂μB, v ∈ Icc aB bB) (hS : ∀ᵐ c ∂μS, c ∈ Icc aS bS)
    (h : ∫ v, ∫ c, (if c < v then v - c else 0) ∂μS ∂μB ≤
        ∫ c, (if c < aB then aB - c else 0) ∂μS + ∫ v, (if bS < v then v - bS else 0) ∂μB) :
    ∃ M : TradeMechanism, M.IsEfficientOn aB bB aS bS ∧ M.IsBICOn μB μS aB bB aS bS ∧
      M.IsInterimIROn μB μS aB bB aS bS ∧ (∀ v c, M.tB v c = M.tS v c) ∧
      Integrable (fun p : ℝ × ℝ => M.tB p.1 p.2) (μB.prod μS) ∧
      (∀ v, Integrable (M.tB v) μS) ∧ ∀ c, Integrable (fun v => M.tS v c) μB := by
  set N := vcgFees (∫ c, (if c < aB then aB - c else 0) ∂μS)
    (∫ v, (if bS < v then v - bS else 0) ∂μB)
  have hPB := vcgFees_PB_integrable μB μS hS (∫ c, (if c < aB then aB - c else 0) ∂μS)
    (∫ v, (if bS < v then v - bS else 0) ∂μB)
  have hRS := vcgFees_RS_integrable μB μS hB (∫ c, (if c < aB then aB - c else 0) ∂μS)
    (∫ v, (if bS < v then v - bS else 0) ∂μB)
  exact ⟨N.agv μB μS, N.agv_isEfficientOn μB μS (vcgFees_efficient _ _),
    N.agv_isBICOn μB μS hPB hRS (vcgFees_isBIC μB μS hB hS _ _),
    N.agv_isInterimIROn μB μS hPB hRS ((vcgFees_budget_iff μB μS hB hS _ _).2 h)
      (vcgFees_isInterimIR μB μS hB hS le_rfl le_rfl),
    N.agv_tB_eq_tS μB μS, N.agv_integrable μB μS hPB hRS, N.agv_sections_integrable μB μS hPB hRS⟩

/-- **Myerson–Satterthwaite with ex post budget balance, both directions.** With independent
atomless values in `[aB, bB]` and costs in `[aS, bS]`, a mechanism that is ex post efficient,
Bayesian IC and interim IR on these intervals, with the buyer paying exactly what the seller
receives at every report profile (integrable transfers), exists iff
`E[(v − c)⁺] ≤ E[(aB − c)⁺] + E[(v − bS)⁺]`. -/
theorem exists_efficient_mechanism_expost_iff {aB bB aS bS : ℝ} (μB μS : Measure ℝ)
    [IsProbabilityMeasure μB] [IsProbabilityMeasure μS]
    (hB : ∀ᵐ v ∂μB, v ∈ Icc aB bB) (hS : ∀ᵐ c ∂μS, c ∈ Icc aS bS)
    (hBna : ∀ v, μB {v} = 0) (hSna : ∀ c, μS {c} = 0) :
    (∃ M : TradeMechanism, M.IsEfficientOn aB bB aS bS ∧ M.IsBICOn μB μS aB bB aS bS ∧
      M.IsInterimIROn μB μS aB bB aS bS ∧ (∀ v c, M.tB v c = M.tS v c) ∧
      Integrable (fun p : ℝ × ℝ => M.tB p.1 p.2) (μB.prod μS)) ↔
      ∫ v, ∫ c, (if c < v then v - c else 0) ∂μS ∂μB ≤
        ∫ c, (if c < aB then aB - c else 0) ∂μS + ∫ v, (if bS < v then v - bS else 0) ∂μB := by
  constructor
  · rintro ⟨M, he, hIC, hIR, hBB, hint⟩
    by_contra h
    exact myerson_satterthwaite_supports_expost μB μS hB hS hBna hSna (not_le.1 h) M he hIC
      hIR hBB hint
  · intro h
    obtain ⟨M, he, hIC, hIR, hBB, hint, -⟩ := exists_efficient_mechanism_expost_of_le μB μS hB hS h
    exact ⟨M, he, hIC, hIR, hBB, hint⟩

end Econ
