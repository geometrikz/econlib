/-
# The converse of Myerson–Satterthwaite: VCG with participation fees

Krishna, *Auction Theory*, Ch. 5 (an efficient, IC, IR mechanism balancing the budget exists iff
VCG with participation fees runs no expected deficit); Williams (1999). Setting of
`Mechanism/MyersonSatterthwaiteSupports.lean`: independent atomless values `v ∈ [aB, bB]` and
costs `c ∈ [aS, bS]`, constraints imposed on these intervals, ex ante (weak) budget balance.

`vcgFees FB FS` trades iff `c < v`; the buyer pays the cost plus a fee `FB`, the seller receives
the value minus a fee `FS`. With `FB = E[(aB − c)⁺]` and `FS = E[(v − bS)⁺]`, the worst types'
VCG rents, it is efficient, Bayesian IC and interim IR (`vcgFees_efficient`, `vcgFees_isBIC`,
`vcgFees_isInterimIR`), and it is ex ante budget balanced iff `E[(v − c)⁺] ≤ FB + FS`
(`vcgFees_budget_iff`).

The worst types are the interval endpoints `aB`, `bS`; with intervals wider than the supports
the condition is stricter (see the remark on hulls in `Mechanism/MyersonSatterthwaiteSupports`).

Main result, `exists_efficient_mechanism_iff`: an efficient, Bayesian IC, interim IR and ex ante
budget-balanced mechanism exists iff `E[(v − c)⁺] ≤ E[(aB − c)⁺] + E[(v − bS)⁺]`. The impossibility
direction is `myerson_satterthwaite_supports`.

Scope: budget balance is ex ante and weak (the buyer's expected payment covers the seller's
expected receipt; any surplus is kept by the designer). This is no loss: rebating the surplus
through the buyer's fee keeps IC and IR and gives exact ex ante balance
(`exists_efficient_mechanism_exact`). Exact ex post balance (via AGV transfers) is
`exists_efficient_mechanism_expost_iff` in `Mechanism/MyersonSatterthwaiteExPost.lean`; the
impossibility direction's ex post form is `myerson_satterthwaite_supports_expost`.
The existence direction needs no atomlessness (`exists_efficient_mechanism_of_le`).

Both sides of the equivalence occur: with `v, c ~ U[0, 1]` the rents vanish and the gains are
`1/6` (`uniform_satisfies_hypotheses`), so no mechanism exists; with `v ~ U[2, 3]`,
`c ~ U[0, 1]` the rents are `3/2 + 3/2` against gains `2`, and indeed a posted price works
(`postedPrice_ok`).
-/
module

public import EconLean.Mechanism.MyersonSatterthwaiteSupports

@[expose] public section

namespace Econ

open MeasureTheory Set Filter

/-- **VCG with participation fees**: trade iff `c < v`; the buyer pays `c + FB` when trading
and `FB` otherwise, the seller receives `v − FS` when trading and `−FS` otherwise. The constant
fees stand in for Krishna's ex post payments `max(c, aB)` and `min(v, bS)`; the two agree at the
interim level on the type intervals. -/
noncomputable def vcgFees (FB FS : ℝ) : TradeMechanism where
  x := fun v c => if c < v then 1 else 0
  tB := fun v c => (if c < v then c else 0) + FB
  tS := fun v c => (if c < v then v else 0) - FS

section

variable {aB bB aS bS : ℝ} (μB μS : Measure ℝ) [IsProbabilityMeasure μB]
  [IsProbabilityMeasure μS] (hB : ∀ᵐ v ∂μB, v ∈ Icc aB bB) (hS : ∀ᵐ c ∂μS, c ∈ Icc aS bS)

omit [IsProbabilityMeasure μB] [IsProbabilityMeasure μS] in
/-- VCG with fees is ex post efficient. -/
theorem vcgFees_efficient (FB FS : ℝ) : (vcgFees FB FS).IsEfficientOn aB bB aS bS :=
  fun v _ c _ => ⟨fun h => by simp [vcgFees, h], fun h => by simp [vcgFees, not_lt.2 h.le]⟩

/-- Bounded measurable "trade" integrands are integrable. -/
lemma integrable_ite_lin {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hsupp : ∀ᵐ x ∂μ, x ∈ Icc a b) {P : ℝ → Prop} [DecidablePred P] (hP : MeasurableSet {x | P x})
    (α β : ℝ) : Integrable (fun x => if P x then α * x + β else 0) μ := by
  refine Integrable.of_bound ?_ (|α| * (|a| + |b|) + |β|) (hsupp.mono fun x hx => ?_)
  · exact (Measurable.ite hP ((measurable_id.const_mul α).add_const β)
      measurable_const).aestronglyMeasurable
  · split_ifs
    · calc ‖α * x + β‖ ≤ ‖α * x‖ + ‖β‖ := norm_add_le _ _
        _ = |α| * ‖x‖ + |β| := by simp only [norm_mul, Real.norm_eq_abs]
        _ ≤ |α| * (|a| + |b|) + |β| := by
          gcongr; exact norm_le_of_mem_Icc hx
    · simp only [norm_zero]; positivity

include hS in
/-- The buyer's interim payoff in VCG with fees, at true value `θ` and report `r`. -/
lemma vcgFees_buyer (FB FS θ r : ℝ) :
    θ * (vcgFees FB FS).QB μS r - (vcgFees FB FS).PB μS r =
      ∫ c, (if c < r then θ - c else 0) ∂μS - FB := by
  have hm : MeasurableSet {c : ℝ | c < r} := measurableSet_Iio
  have h1 := integrable_ite_lin hS hm 0 1
  have h2 := integrable_ite_lin hS hm 1 0
  have h3 := integrable_ite_lin hS hm (-1) θ
  simp only [zero_mul, zero_add, one_mul, add_zero] at h1 h2
  simp only [TradeMechanism.QB, TradeMechanism.PB, vcgFees]
  rw [integral_add h2 (integrable_const _), integral_const, ← integral_const_mul]
  have : ∫ c, (if c < r then θ - c else 0) ∂μS =
      ∫ c, θ * (if c < r then (1 : ℝ) else 0) ∂μS - ∫ c, (if c < r then c else 0) ∂μS := by
    rw [← integral_sub (h1.const_mul θ) h2]
    congr 1; funext c; split_ifs <;> ring
  rw [this]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

include hB in
/-- The seller's interim payoff in VCG with fees, at true cost `c` and report `s`. -/
lemma vcgFees_seller (FB FS c s : ℝ) :
    (vcgFees FB FS).RS μB s - c * (vcgFees FB FS).QS μB s =
      ∫ v, (if s < v then v - c else 0) ∂μB - FS := by
  have hm : MeasurableSet {v : ℝ | s < v} := measurableSet_Ioi
  have h1 := integrable_ite_lin hB hm 0 1
  have h2 := integrable_ite_lin hB hm 1 0
  simp only [zero_mul, zero_add, one_mul, add_zero] at h1 h2
  simp only [TradeMechanism.QS, TradeMechanism.RS, vcgFees]
  rw [integral_sub h2 (integrable_const _), integral_const, ← integral_const_mul]
  have : ∫ v, (if s < v then v - c else 0) ∂μB =
      ∫ v, (if s < v then v else 0) ∂μB - ∫ v, c * (if s < v then (1 : ℝ) else 0) ∂μB := by
    rw [← integral_sub h2 (h1.const_mul c)]
    congr 1; funext v; split_ifs <;> ring
  rw [this]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

include hB hS in
/-- VCG with fees is Bayesian incentive compatible (constant fees do not affect incentives). -/
theorem vcgFees_isBIC (FB FS : ℝ) : (vcgFees FB FS).IsBICOn μB μS aB bB aS bS := by
  constructor
  · intro θ _ r _
    rw [vcgFees_buyer μS hS, vcgFees_buyer μS hS]
    have := integral_mono (μ := μS)
      (integrable_ite_lin hS (P := fun c => c < r) measurableSet_Iio (-1) θ)
      (integrable_ite_lin hS (P := fun c => c < θ) measurableSet_Iio (-1) θ) fun c => by
        simp only
        split_ifs with h1 h2 h2 <;> linarith
    have e : ∀ r, (fun c : ℝ => if c < r then -1 * c + θ else 0) =
        fun c => if c < r then θ - c else 0 := fun r => by funext c; split_ifs <;> ring
    rw [e, e] at this
    linarith
  · intro c _ s _
    rw [vcgFees_seller μB hB, vcgFees_seller μB hB]
    have := integral_mono (μ := μB)
      (integrable_ite_lin hB (P := fun v => s < v) measurableSet_Ioi 1 (-c))
      (integrable_ite_lin hB (P := fun v => c < v) measurableSet_Ioi 1 (-c)) fun v => by
        simp only
        split_ifs with h1 h2 h2 <;> linarith
    have e : ∀ s, (fun v : ℝ => if s < v then 1 * v + -c else 0) =
        fun v => if s < v then v - c else 0 := fun s => by funext v; split_ifs <;> ring
    rw [e, e] at this
    linarith

include hB hS in
/-- With fees at most the worst types' VCG rents, VCG with fees is interim IR (conversely IR at
the endpoints `aB`, `bS` forces these fee bounds). -/
theorem vcgFees_isInterimIR {FB FS : ℝ} (hFB : FB ≤ ∫ c, (if c < aB then aB - c else 0) ∂μS)
    (hFS : FS ≤ ∫ v, (if bS < v then v - bS else 0) ∂μB) :
    (vcgFees FB FS).IsInterimIROn μB μS aB bB aS bS := by
  constructor
  · intro v hv
    rw [vcgFees_buyer μS hS]
    have := integral_mono (μ := μS)
      (integrable_ite_lin hS (P := fun c => c < aB) measurableSet_Iio (-1) aB)
      (integrable_ite_lin hS (P := fun c => c < v) measurableSet_Iio (-1) v) fun c => by
        simp only
        split_ifs with h1 h2 h2 <;> linarith [hv.1]
    have e : ∀ r, (fun c : ℝ => if c < r then -1 * c + r else 0) =
        fun c => if c < r then r - c else 0 := fun r => by funext c; split_ifs <;> ring
    rw [e, e] at this
    linarith
  · intro c hc
    rw [vcgFees_seller μB hB]
    have := integral_mono (μ := μB)
      (integrable_ite_lin hB (P := fun v => bS < v) measurableSet_Ioi 1 (-bS))
      (integrable_ite_lin hB (P := fun v => c < v) measurableSet_Ioi 1 (-c)) fun v => by
        simp only
        split_ifs with h1 h2 h2 <;> linarith [hc.2]
    have e : ∀ r, (fun v : ℝ => if r < v then 1 * v + -r else 0) =
        fun v => if r < v then v - r else 0 := fun r => by funext v; split_ifs <;> ring
    rw [e, e] at this
    linarith

include hB hS in
/-- **Budget of VCG with fees**: the designer's expected surplus is `FB + FS − E[(v − c)⁺]`. -/
theorem vcgFees_budget_eq (FB FS : ℝ) :
    ∫ v, (vcgFees FB FS).PB μS v ∂μB - ∫ c, (vcgFees FB FS).RS μB c ∂μS =
      FB + FS - ∫ v, ∫ c, (if c < v then v - c else 0) ∂μS ∂μB := by
  have hF : Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then p.2 else 0) (μB.prod μS) := by
    refine Integrable.of_bound ?_ (|aS| + |bS|) ?_
    · exact (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_snd
        measurable_const).aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hS] with p hp
      split_ifs
      · exact norm_le_of_mem_Icc hp
      · simp only [norm_zero]; positivity
  have hG : Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then p.1 else 0) (μB.prod μS) := by
    refine Integrable.of_bound ?_ (|aB| + |bB|) ?_
    · exact (Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_fst
        measurable_const).aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hB] with p hp
      split_ifs
      · exact norm_le_of_mem_Icc hp
      · simp only [norm_zero]; positivity
  have hG' : Integrable (fun p : ℝ × ℝ => if p.1 < p.2 then p.2 else 0) (μS.prod μB) :=
    hG.swap
  have hI : Integrable (fun v => ∫ c, (if c < v then c else 0) ∂μS) μB := hF.integral_prod_left
  have hIv : Integrable (fun v => ∫ c, (if c < v then v else 0) ∂μS) μB :=
    hG.integral_prod_left
  have hJ : Integrable (fun c => ∫ v, (if c < v then v else 0) ∂μB) μS :=
    hG'.integral_prod_left
  have hc : ∀ v, Integrable (fun c => if c < v then c else 0) μS := fun v => by
    simpa using integrable_ite_lin hS (P := fun c => c < v) measurableSet_Iio 1 0
  have hv : ∀ c, Integrable (fun v => if c < v then v else 0) μB := fun c => by
    simpa using integrable_ite_lin hB (P := fun v => c < v) measurableSet_Ioi 1 0
  have hvc : ∀ v, Integrable (fun c => if c < v then v else 0) μS := fun v => by
    simpa using integrable_ite_lin hS (P := fun c => c < v) measurableSet_Iio 0 v
  have ePB : ∀ v, (vcgFees FB FS).PB μS v = ∫ c, (if c < v then c else 0) ∂μS + FB := by
    intro v
    simp only [TradeMechanism.PB, vcgFees]
    rw [integral_add (hc v) (integrable_const _), integral_const]
    simp
  have eRS : ∀ c, (vcgFees FB FS).RS μB c = ∫ v, (if c < v then v else 0) ∂μB - FS := by
    intro c
    simp only [TradeMechanism.RS, vcgFees]
    rw [integral_sub (hv c) (integrable_const _), integral_const]
    simp
  have hPB : ∫ v, (vcgFees FB FS).PB μS v ∂μB =
      ∫ v, ∫ c, (if c < v then c else 0) ∂μS ∂μB + FB := by
    simp only [ePB]
    rw [integral_add hI (integrable_const _), integral_const]
    simp
  have hRS : ∫ c, (vcgFees FB FS).RS μB c ∂μS =
      ∫ v, ∫ c, (if c < v then v else 0) ∂μS ∂μB - FS := by
    simp only [eRS]
    rw [integral_sub hJ (integrable_const _), integral_const,
      integral_integral_swap (μ := μS) (ν := μB) (f := fun c v => if c < v then v else 0) hG']
    simp
  have hdef : ∫ v, ∫ c, (if c < v then v - c else 0) ∂μS ∂μB =
      ∫ v, ∫ c, (if c < v then v else 0) ∂μS ∂μB - ∫ v, ∫ c, (if c < v then c else 0) ∂μS ∂μB := by
    rw [← integral_sub hIv hI]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only
    rw [← integral_sub (hvc v) (hc v)]
    congr 1; funext c; split_ifs <;> ring
  rw [hPB, hRS, hdef]
  ring

include hB hS in
/-- VCG with fees is ex ante budget balanced iff the expected gains from trade are at most the
total fees, `E[(v − c)⁺] ≤ FB + FS`. -/
theorem vcgFees_budget_iff (FB FS : ℝ) :
    (vcgFees FB FS).IsExAnteBudgetBalanced μB μS ↔
      ∫ v, ∫ c, (if c < v then v - c else 0) ∂μS ∂μB ≤ FB + FS := by
  have := vcgFees_budget_eq μB μS hB hS FB FS
  unfold TradeMechanism.IsExAnteBudgetBalanced
  constructor <;> intro h <;> linarith

end

/-- **Existence**: if the expected gains from trade are at most the worst types' VCG rents, VCG
with these fees is efficient, Bayesian IC, interim IR and ex ante (weakly) budget balanced. No
atomlessness is needed. -/
theorem exists_efficient_mechanism_of_le {aB bB aS bS : ℝ} (μB μS : Measure ℝ)
    [IsProbabilityMeasure μB] [IsProbabilityMeasure μS]
    (hB : ∀ᵐ v ∂μB, v ∈ Icc aB bB) (hS : ∀ᵐ c ∂μS, c ∈ Icc aS bS)
    (h : ∫ v, ∫ c, (if c < v then v - c else 0) ∂μS ∂μB ≤
        ∫ c, (if c < aB then aB - c else 0) ∂μS + ∫ v, (if bS < v then v - bS else 0) ∂μB) :
    ∃ M : TradeMechanism, M.IsEfficientOn aB bB aS bS ∧ M.IsBICOn μB μS aB bB aS bS ∧
      M.IsInterimIROn μB μS aB bB aS bS ∧ M.IsExAnteBudgetBalanced μB μS :=
  ⟨vcgFees _ _, vcgFees_efficient _ _, vcgFees_isBIC μB μS hB hS _ _,
    vcgFees_isInterimIR μB μS hB hS le_rfl le_rfl, (vcgFees_budget_iff μB μS hB hS _ _).2 h⟩

/-- **Exact budget balance**: under the same condition, lowering the buyer's fee to
`E[(v − c)⁺] − E[(v − bS)⁺]` gives a mechanism that is efficient, Bayesian IC, interim IR and
**exactly** ex ante budget balanced (the designer keeps nothing). -/
theorem exists_efficient_mechanism_exact {aB bB aS bS : ℝ} (μB μS : Measure ℝ)
    [IsProbabilityMeasure μB] [IsProbabilityMeasure μS]
    (hB : ∀ᵐ v ∂μB, v ∈ Icc aB bB) (hS : ∀ᵐ c ∂μS, c ∈ Icc aS bS)
    (h : ∫ v, ∫ c, (if c < v then v - c else 0) ∂μS ∂μB ≤
        ∫ c, (if c < aB then aB - c else 0) ∂μS + ∫ v, (if bS < v then v - bS else 0) ∂μB) :
    ∃ M : TradeMechanism, M.IsEfficientOn aB bB aS bS ∧ M.IsBICOn μB μS aB bB aS bS ∧
      M.IsInterimIROn μB μS aB bB aS bS ∧
      ∫ c, M.RS μB c ∂μS = ∫ v, M.PB μS v ∂μB := by
  set FS := ∫ v, (if bS < v then v - bS else 0) ∂μB
  set G := ∫ v, ∫ c, (if c < v then v - c else 0) ∂μS ∂μB
  refine ⟨vcgFees (G - FS) FS, vcgFees_efficient _ _, vcgFees_isBIC μB μS hB hS _ _,
    vcgFees_isInterimIR μB μS hB hS (by linarith) le_rfl, ?_⟩
  have := vcgFees_budget_eq μB μS hB hS (G - FS) FS
  linarith

/-- **Myerson–Satterthwaite, both directions** (Krishna, Ch. 5). With independent
atomless values in `[aB, bB]` and costs in `[aS, bS]`, a mechanism that is ex post efficient,
Bayesian IC and interim IR on these intervals and ex ante (weakly) budget balanced exists iff
`E[(v − c)⁺] ≤ E[(aB − c)⁺] + E[(v − bS)⁺]`; VCG with these fees is one. -/
theorem exists_efficient_mechanism_iff {aB bB aS bS : ℝ} (μB μS : Measure ℝ)
    [IsProbabilityMeasure μB] [IsProbabilityMeasure μS]
    (hB : ∀ᵐ v ∂μB, v ∈ Icc aB bB) (hS : ∀ᵐ c ∂μS, c ∈ Icc aS bS)
    (hBna : ∀ v, μB {v} = 0) (hSna : ∀ c, μS {c} = 0) :
    (∃ M : TradeMechanism, M.IsEfficientOn aB bB aS bS ∧ M.IsBICOn μB μS aB bB aS bS ∧
      M.IsInterimIROn μB μS aB bB aS bS ∧ M.IsExAnteBudgetBalanced μB μS) ↔
      ∫ v, ∫ c, (if c < v then v - c else 0) ∂μS ∂μB ≤
        ∫ c, (if c < aB then aB - c else 0) ∂μS + ∫ v, (if bS < v then v - bS else 0) ∂μB := by
  constructor
  · rintro ⟨M, he, hIC, hIR, hBB⟩
    by_contra h
    exact myerson_satterthwaite_supports μB μS hB hS hBna hSna (not_le.1 h) M he hIC hIR hBB
  · exact exists_efficient_mechanism_of_le μB μS hB hS

end Econ
