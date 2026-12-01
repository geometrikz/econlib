/-
# Myerson–Satterthwaite with separate type supports

Myerson & Satterthwaite (1983), Thm. 1 and its corollary; Krishna, *Auction Theory*, Ch. 5
(the VCG comparison). Setting and notation of `Mechanism/MyersonSatterthwaite.lean`, except that
the buyer's values lie in `[aB, bB]` and the seller's costs in `[aS, bS]`, and efficiency,
incentive compatibility and individual rationality are imposed only on these intervals, which
contain the supports (the result is sharpest when they are the convex hulls of the supports).

Main result, `myerson_satterthwaite_supports`: with independent atomless types, no mechanism is
ex post efficient, Bayesian incentive compatible, interim individually rational and ex ante
budget balanced when
`E[(aB − c)⁺] + E[(v − bS)⁺] < E[(v − c)⁺]`,
i.e. when the expected gains from trade exceed the rents that the VCG (pivot) mechanism leaves
to the worst buyer type `aB` and the worst seller type `bS`. These two rents vanish when
`aB ≤ aS` and `bB ≤ bS` (e.g. a common support `[a, b]`), recovering the classical theorem
(`myerson_satterthwaite_supports_of_common`). When the buyer's support lies entirely above the
seller's (`bS ≤ aB`) they absorb all gains: a posted price in `[bS, aB]` is efficient, IC, IR
and budget balanced (`postedPrice_ok`) although the expected gains from trade are positive
(`gains_pos_of_separated`), so positive expected gains alone do not suffice. The converse
(an efficient mechanism exists when the condition fails; Krishna, Ch. 5) is
`exists_efficient_mechanism_iff` in `Mechanism/MyersonSatterthwaiteConverse.lean`.

Non-vacuity: with a common support `[0, 1]` and uniform types the hypotheses of
`myerson_satterthwaite_supports_of_common` hold (`uniform_satisfies_hypotheses`). The condition
also covers overlapping but different supports, e.g. `v ~ U[1, 3]`, `c ~ U[0, 2]` (rents
`1/4 + 1/4` against gains `25/24`); that computation is not formalized.

Proof: by Myerson's lemma the interim payments of an efficient IC mechanism equal those of VCG
up to the worst types' rents relative to VCG; individual rationality and budget balance then
bound the gains from trade by the VCG rents of the worst types.
-/
module

public import EconLean.Mechanism.MyersonSatterthwaite

@[expose] public section

namespace Econ

open MeasureTheory Set Filter

section VCG

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
  {a' b' : ℝ}

/-- The interim VCG mechanism (trade iff `f c < v`, pay `f c`) is IC on every interval. -/
lemma vcg_isICMech_any (hf : Measurable f) (hsupp : ∀ᵐ c ∂μ, f c ∈ Icc a' b') (a b : ℝ) :
    IsICMech (fun v => ∫ c, (if f c < v then (1 : ℝ) else 0) ∂μ)
      (fun v => ∫ c, (if f c < v then f c else 0) ∂μ) a b := by
  intro θ _ r _
  have hI : ∀ s, Integrable (fun c => if f c < s then θ - f c else 0) μ := fun s =>
    (((integrable_ite_one hf s).const_mul θ).sub (integrable_ite_self hf hsupp s)).congr
      (Eventually.of_forall fun c => by simp only [Pi.sub_apply]; split_ifs <;> ring)
  have e : ∀ s, θ * (∫ c, (if f c < s then (1 : ℝ) else 0) ∂μ) -
      ∫ c, (if f c < s then f c else 0) ∂μ = ∫ c, (if f c < s then θ - f c else 0) ∂μ := by
    intro s
    rw [← integral_const_mul, ← integral_sub ((integrable_ite_one hf s).const_mul θ)
      (integrable_ite_self hf hsupp s)]
    congr 1; funext c; split_ifs <;> ring
  simp only
  rw [e, e]
  refine integral_mono (hI r) (hI θ) fun c => ?_
  simp only
  split_ifs with h1 h2 h2 <;> linarith

/-- The VCG rent of type `θ`: `θ · P(f c < θ) − E[f c; f c < θ] = E[(θ − f c)⁺]`. -/
lemma vcg_rent_eq (hf : Measurable f) (hsupp : ∀ᵐ c ∂μ, f c ∈ Icc a' b') (θ : ℝ) :
    infoRent (fun v => ∫ c, (if f c < v then (1 : ℝ) else 0) ∂μ)
      (fun v => ∫ c, (if f c < v then f c else 0) ∂μ) θ =
      ∫ c, (if f c < θ then θ - f c else 0) ∂μ := by
  unfold infoRent
  rw [← integral_const_mul, ← integral_sub ((integrable_ite_one hf θ).const_mul θ)
    (integrable_ite_self hf hsupp θ)]
  congr 1; funext c; split_ifs <;> ring

/-- **Payments are VCG's up to the worst type's rent relative to VCG.** If `(q, p)` is IC on
`[a, b]` with VCG's allocation, then `p = P_VCG − (U(a) − U_VCG(a))` on `[a, b]`, where the
other side's "price" `f c` may have any bounded support. -/
lemma payment_eq_vcg_gen (hf : Measurable f) (hsupp : ∀ᵐ c ∂μ, f c ∈ Icc a' b') {a b : ℝ}
    {q p : ℝ → ℝ} (hq : ∀ v ∈ Icc a b, q v = ∫ c, (if f c < v then (1 : ℝ) else 0) ∂μ)
    (hIC : IsICMech q p a b) :
    ∀ v ∈ Icc a b, p v = ∫ c, (if f c < v then f c else 0) ∂μ - infoRent q p a +
      ∫ c, (if f c < a then a - f c else 0) ∂μ := by
  intro v hv
  set P := fun v => ∫ c, (if f c < v then f c else 0) ∂μ
  have hIC' : IsICMech q P a b := by
    intro θ hθ r hr
    rw [hq θ hθ, hq r hr]
    exact vcg_isICMech_any hf hsupp a b θ hθ r hr
  have ha : a ∈ Icc a b := ⟨le_rfl, hv.1.trans hv.2⟩
  have h1 := (myerson_ic_iff.1 hIC).2 v hv
  have h2 := (myerson_ic_iff.1 hIC').2 v hv
  have h3 : infoRent q P a = ∫ c, (if f c < a then a - f c else 0) ∂μ := by
    have := vcg_rent_eq hf hsupp (μ := μ) a
    unfold infoRent at this ⊢
    rw [hq a ha]; exact this
  rw [← h3]
  simp only [infoRent] at h1 h2 ⊢
  linarith

end VCG

namespace TradeMechanism

variable (M : TradeMechanism) (μB μS : Measure ℝ) (aB bB aS bS : ℝ)

/-- Ex post efficiency on the supports: trade iff `c < v` (ties free), for `v ∈ [aB, bB]` and
`c ∈ [aS, bS]`. -/
def IsEfficientOn : Prop :=
  ∀ v ∈ Icc aB bB, ∀ c ∈ Icc aS bS, (c < v → M.x v c = 1) ∧ (v < c → M.x v c = 0)

/-- Bayesian IC for the buyer on `[aB, bB]` and for the seller on `[aS, bS]`. -/
def IsBICOn : Prop :=
  IsICMech (M.QB μS) (M.PB μS) aB bB ∧
    ∀ c ∈ Icc aS bS, ∀ c' ∈ Icc aS bS,
      M.RS μB c' - c * M.QS μB c' ≤ M.RS μB c - c * M.QS μB c

/-- Interim IR for the buyer on `[aB, bB]` and for the seller on `[aS, bS]`. -/
def IsInterimIROn : Prop :=
  (∀ v ∈ Icc aB bB, 0 ≤ v * M.QB μS v - M.PB μS v) ∧
    ∀ c ∈ Icc aS bS, 0 ≤ M.RS μB c - c * M.QS μB c

end TradeMechanism

open TradeMechanism

/-- **Myerson–Satterthwaite with separate supports.** Independent atomless values in `[aB, bB]`
and costs in `[aS, bS]`. If the expected gains from trade exceed the VCG rents of the worst
buyer type `aB` and the worst seller type `bS`,
`E[(aB − c)⁺] + E[(v − bS)⁺] < E[(v − c)⁺]`, then no mechanism is efficient, Bayesian IC and
interim IR on the supports and ex ante budget balanced. -/
theorem myerson_satterthwaite_supports {aB bB aS bS : ℝ} (μB μS : Measure ℝ)
    [IsProbabilityMeasure μB] [IsProbabilityMeasure μS]
    (hB : ∀ᵐ v ∂μB, v ∈ Icc aB bB) (hS : ∀ᵐ c ∂μS, c ∈ Icc aS bS)
    (hBna : ∀ v, μB {v} = 0) (hSna : ∀ c, μS {c} = 0)
    (hgain : ∫ c, (if c < aB then aB - c else 0) ∂μS + ∫ v, (if bS < v then v - bS else 0) ∂μB <
      ∫ v, ∫ c, (if c < v then v - c else 0) ∂μS ∂μB)
    (M : TradeMechanism) (he : M.IsEfficientOn aB bB aS bS) (hIC : M.IsBICOn μB μS aB bB aS bS)
    (hIR : M.IsInterimIROn μB μS aB bB aS bS) (hBB : M.IsExAnteBudgetBalanced μB μS) :
    False := by
  obtain ⟨v₀, hv₀⟩ := hB.exists
  obtain ⟨c₀, hc₀⟩ := hS.exists
  have haB : aB ∈ Icc aB bB := ⟨le_rfl, hv₀.1.trans hv₀.2⟩
  have hbS : bS ∈ Icc aS bS := ⟨hc₀.1.trans hc₀.2, le_rfl⟩
  -- Buyer side.
  have hqB : ∀ v ∈ Icc aB bB, M.QB μS v = ∫ c, (if id c < v then (1 : ℝ) else 0) ∂μS := by
    intro v hv
    refine integral_congr_ae ?_
    filter_upwards [hS, measure_eq_zero_iff_ae_notMem.1 (hSna v)] with c hc hne
    rcases lt_or_gt_of_ne (show c ≠ v from hne) with h | h
    · simp [(he v hv c hc).1 h, h]
    · simp [(he v hv c hc).2 h, not_lt.2 h.le]
  have hPB := payment_eq_vcg_gen (f := id) measurable_id hS hqB hIC.1
  set UB := infoRent (M.QB μS) (M.PB μS) aB
  have hUB : 0 ≤ UB := hIR.1 aB haB
  -- Seller side, as a buyer with type `θ = −c ∈ [−bS, −aS]`.
  set q' : ℝ → ℝ := fun θ => M.QS μB (-θ)
  set p' : ℝ → ℝ := fun θ => -M.RS μB (-θ)
  have hmem : ∀ θ ∈ Icc (-bS) (-aS), -θ ∈ Icc aS bS := fun θ hθ =>
    ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hIC' : IsICMech q' p' (-bS) (-aS) := by
    intro θ hθ r hr
    have := hIC.2 (-θ) (hmem θ hθ) (-r) (hmem r hr)
    simp only [q', p', neg_mul] at this ⊢
    linarith
  have hqS : ∀ θ ∈ Icc (-bS) (-aS), q' θ = ∫ v, (if -v < θ then (1 : ℝ) else 0) ∂μB := by
    intro θ hθ
    refine integral_congr_ae ?_
    filter_upwards [hB, measure_eq_zero_iff_ae_notMem.1 (hBna (-θ))] with v hv hne
    rcases lt_or_gt_of_ne (show v ≠ -θ from hne) with h | h
    · simp [(he v hv (-θ) (hmem θ hθ)).2 h, show ¬ -v < θ by linarith]
    · simp [(he v hv (-θ) (hmem θ hθ)).1 h, show -v < θ by linarith]
  have hsuppS : ∀ᵐ v ∂μB, -v ∈ Icc (-bB) (-aB) :=
    hB.mono fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hRS0 := payment_eq_vcg_gen (f := fun v => -v) measurable_neg hsuppS hqS hIC'
  set US := infoRent q' p' (-bS)
  have hUS : 0 ≤ US := by
    have := hIR.2 bS hbS
    simp only [US, infoRent, q', p', neg_neg]
    linarith
  have hVS : ∫ v, (if -v < -bS then -bS - -v else 0) ∂μB =
      ∫ v, (if bS < v then v - bS else 0) ∂μB := by
    congr 1; funext v
    by_cases h : bS < v
    · simp [h, show -v < -bS by linarith]; ring
    · simp [h, show ¬ -v < -bS by linarith]
  have hRS : ∀ c ∈ Icc aS bS, M.RS μB c = ∫ v, (if c < v then v else 0) ∂μB + US -
      ∫ v, (if bS < v then v - bS else 0) ∂μB := by
    intro c hc
    have h := hRS0 (-c) ⟨by linarith [hc.2], by linarith [hc.1]⟩
    simp only [p', neg_neg] at h
    have : ∫ v, (if -v < -c then -v else 0) ∂μB = -∫ v, (if c < v then v else 0) ∂μB := by
      rw [← integral_neg]
      congr 1; funext v
      by_cases hcv : c < v
      · simp [hcv]
      · simp [hcv, show ¬ -v < -c by linarith]
    rw [hVS] at h
    linarith
  -- Integrability on the product.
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
  have hI : Integrable (fun v => ∫ c, (if c < v then c else 0) ∂μS) μB :=
    hF.integral_prod_left
  have hJ : Integrable (fun c => ∫ v, (if c < v then v else 0) ∂μB) μS :=
    hG'.integral_prod_left
  -- Expected payments.
  have hEPB : ∫ v, M.PB μS v ∂μB = ∫ v, ∫ c, (if c < v then c else 0) ∂μS ∂μB - UB +
      ∫ c, (if c < aB then aB - c else 0) ∂μS := by
    simp only [id] at hPB
    have e : ∀ᵐ v ∂μB, M.PB μS v = (∫ c, (if c < v then c else 0) ∂μS) +
        ((∫ c, (if c < aB then aB - c else 0) ∂μS) - UB) :=
      hB.mono fun v hv => by rw [hPB v hv]; ring
    rw [integral_congr_ae e, integral_add hI (integrable_const _), integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  have hERS : ∫ c, M.RS μB c ∂μS = ∫ v, ∫ c, (if c < v then v else 0) ∂μS ∂μB + US -
      ∫ v, (if bS < v then v - bS else 0) ∂μB := by
    have hswap := integral_integral_swap (μ := μS) (ν := μB)
      (f := fun c v => if c < v then v else 0) hG'
    have e : ∀ᵐ c ∂μS, M.RS μB c = (∫ v, (if c < v then v else 0) ∂μB) +
        (US - ∫ v, (if bS < v then v - bS else 0) ∂μB) :=
      hS.mono fun c hc => by rw [hRS c hc]; ring
    rw [← hswap, integral_congr_ae e, integral_add hJ (integrable_const _), integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  have hdef : ∫ v, ∫ c, (if c < v then c else 0) ∂μS ∂μB -
      ∫ v, ∫ c, (if c < v then v else 0) ∂μS ∂μB =
        -∫ v, ∫ c, (if c < v then v - c else 0) ∂μS ∂μB := by
    rw [← integral_sub hF.integral_prod_left hG.integral_prod_left, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only
    rw [← integral_sub, ← integral_neg]
    · congr 1; funext c; split_ifs <;> ring
    · exact integrable_ite_self (f := id) measurable_id hS v
    · exact (integrable_ite_one (μ := μS) (f := id) measurable_id v).const_mul v |>.congr
        (Eventually.of_forall fun c => by simp only [id]; split_ifs <;> ring)
  have := hBB
  unfold IsExAnteBudgetBalanced at this
  rw [hEPB, hERS] at this
  linarith

/-- **Separate supports, ex post budget-balanced form** (`tB = tS`, integrable transfers). -/
theorem myerson_satterthwaite_supports_expost {aB bB aS bS : ℝ} (μB μS : Measure ℝ)
    [IsProbabilityMeasure μB] [IsProbabilityMeasure μS]
    (hB : ∀ᵐ v ∂μB, v ∈ Icc aB bB) (hS : ∀ᵐ c ∂μS, c ∈ Icc aS bS)
    (hBna : ∀ v, μB {v} = 0) (hSna : ∀ c, μS {c} = 0)
    (hgain : ∫ c, (if c < aB then aB - c else 0) ∂μS + ∫ v, (if bS < v then v - bS else 0) ∂μB <
      ∫ v, ∫ c, (if c < v then v - c else 0) ∂μS ∂μB)
    (M : TradeMechanism) (he : M.IsEfficientOn aB bB aS bS) (hIC : M.IsBICOn μB μS aB bB aS bS)
    (hIR : M.IsInterimIROn μB μS aB bB aS bS) (hBB : ∀ v c, M.tB v c = M.tS v c)
    (hint : Integrable (fun p : ℝ × ℝ => M.tB p.1 p.2) (μB.prod μS)) : False :=
  myerson_satterthwaite_supports μB μS hB hS hBna hSna hgain M he hIC hIR
    (M.isExAnteBudgetBalanced_of_expost μB μS hBB hint)

/-- **Classical case**: if the buyer's support starts no later and ends no later than the seller's
(`aB ≤ aS`, `bB ≤ bS`; e.g. a common support), the VCG rents of the worst types vanish and
positive expected gains from trade suffice. -/
theorem myerson_satterthwaite_supports_of_common {aB bB aS bS : ℝ} (μB μS : Measure ℝ)
    [IsProbabilityMeasure μB] [IsProbabilityMeasure μS] (ha : aB ≤ aS) (hb : bB ≤ bS)
    (hB : ∀ᵐ v ∂μB, v ∈ Icc aB bB) (hS : ∀ᵐ c ∂μS, c ∈ Icc aS bS)
    (hBna : ∀ v, μB {v} = 0) (hSna : ∀ c, μS {c} = 0)
    (hgain : 0 < ∫ v, ∫ c, (if c < v then v - c else 0) ∂μS ∂μB)
    (M : TradeMechanism) (he : M.IsEfficientOn aB bB aS bS) (hIC : M.IsBICOn μB μS aB bB aS bS)
    (hIR : M.IsInterimIROn μB μS aB bB aS bS) (hBB : M.IsExAnteBudgetBalanced μB μS) :
    False := by
  have h1 : ∫ c, (if c < aB then aB - c else 0) ∂μS = 0 :=
    integral_eq_zero_of_ae (hS.mono fun c hc => by
      simp [show ¬ c < aB by linarith [hc.1]])
  have h2 : ∫ v, (if bS < v then v - bS else 0) ∂μB = 0 :=
    integral_eq_zero_of_ae (hB.mono fun v hv => by
      simp [show ¬ bS < v by linarith [hv.2]])
  exact myerson_satterthwaite_supports μB μS hB hS hBna hSna (by rw [h1, h2]; simpa using hgain)
    M he hIC hIR hBB

/-- The **posted-price mechanism**: always trade at price `p`. -/
def postedPrice (p : ℝ) : TradeMechanism where
  x := fun _ _ => 1
  tB := fun _ _ => p
  tS := fun _ _ => p

/-- **The rent condition cannot be dropped**: if the supports do not overlap (`bS ≤ aB`), a
posted price `p ∈ [bS, aB]` is efficient, Bayesian IC and interim IR on the supports and budget
balanced, for any type distributions (e.g. `v ~ U[2, 3]`, `c ~ U[0, 1]`, where the expected
gains from trade are positive). -/
theorem postedPrice_ok {aB bB aS bS p : ℝ} (μB μS : Measure ℝ) [IsProbabilityMeasure μB]
    [IsProbabilityMeasure μS] (hp₁ : bS ≤ p) (hp₂ : p ≤ aB) :
    (postedPrice p).IsEfficientOn aB bB aS bS ∧ (postedPrice p).IsBICOn μB μS aB bB aS bS ∧
      (postedPrice p).IsInterimIROn μB μS aB bB aS bS ∧
      (postedPrice p).IsExAnteBudgetBalanced μB μS := by
  have hQB : ∀ v, (postedPrice p).QB μS v = 1 := fun v => by simp [TradeMechanism.QB, postedPrice]
  have hPB : ∀ v, (postedPrice p).PB μS v = p := fun v => by simp [TradeMechanism.PB, postedPrice]
  have hQS : ∀ c, (postedPrice p).QS μB c = 1 := fun c => by simp [TradeMechanism.QS, postedPrice]
  have hRS : ∀ c, (postedPrice p).RS μB c = p := fun c => by simp [TradeMechanism.RS, postedPrice]
  refine ⟨fun v hv c hc => ⟨fun _ => rfl, fun h => ?_⟩, ⟨fun θ _ r _ => ?_, fun c _ c' _ => ?_⟩,
    ⟨fun v hv => ?_, fun c hc => ?_⟩, ?_⟩
  · linarith [hv.1, hc.2]
  · simp only [hQB, hPB, le_refl]
  · simp only [hQS, hRS, le_refl]
  · rw [hQB, hPB]; linarith [hv.1]
  · rw [hQS, hRS]; linarith [hc.2]
  · unfold TradeMechanism.IsExAnteBudgetBalanced
    simp only [hRS, hPB, integral_const, probReal_univ, smul_eq_mul, one_mul, le_refl]

/-- With the buyer's support strictly above the seller's (`bS < aB`), the expected gains from
trade are positive (at least `aB − bS`); together with `postedPrice_ok` this shows that positive
gains alone do not rule out an efficient mechanism. -/
theorem gains_pos_of_separated {aB bB aS bS : ℝ} (μB μS : Measure ℝ) [IsProbabilityMeasure μB]
    [IsProbabilityMeasure μS] (hB : ∀ᵐ v ∂μB, v ∈ Icc aB bB) (hS : ∀ᵐ c ∂μS, c ∈ Icc aS bS)
    (h : bS < aB) : 0 < ∫ v, ∫ c, (if c < v then v - c else 0) ∂μS ∂μB := by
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
  have hH : Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then p.1 - p.2 else 0) (μB.prod μS) :=
    (hG.sub hF).congr (Eventually.of_forall fun p => by
      simp only [Pi.sub_apply]; split_ifs <;> ring)
  have hinner : ∀ v, Integrable (fun c => if c < v then v - c else 0) μS := fun v =>
    ((integrable_ite_one (μ := μS) (f := id) measurable_id v).const_mul v).sub
      (integrable_ite_self (f := id) measurable_id hS v) |>.congr
      (Eventually.of_forall fun c => by simp only [Pi.sub_apply, id]; split_ifs <;> ring)
  have hlow : ∀ᵐ v ∂μB, aB - bS ≤ ∫ c, (if c < v then v - c else 0) ∂μS :=
    hB.mono fun v hv => by
      have := integral_mono_ae (integrable_const (aB - bS)) (hinner v)
        (hS.mono fun c hc => by
          simp only [show c < v by linarith [hc.2, hv.1], ↓reduceIte]
          linarith [hc.2, hv.1])
      simpa using this
  have := integral_mono_ae (integrable_const (aB - bS)) hH.integral_prod_left hlow
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
  linarith

end Econ
