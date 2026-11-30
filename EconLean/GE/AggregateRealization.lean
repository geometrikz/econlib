/-
# Aumann's population with only the mean endowment positive

Carries `GE/DistributionalRealization.lean` over to the weaker hypothesis of
`GE/AggregateEndowment.lean`: endowments `ω t ≥ 0` with `∫ ω dν ≫ 0`.

## Main results

* `inCore_iff_typeEconomy_of_integral_pos`: core equivalence (Aumann 1964) in
  the type economy on `[0, 1]` whenever the type assignment has distribution `ν`
  and the mean endowment is strictly positive.
* `exists_typeEconomy_core_of_integral_pos`: every such type distribution is
  realized on Aumann's population by a measurable `τ` whose economy has a
  Walrasian equilibrium with `p ≫ 0`, a nonempty core, and core equal to the
  Walrasian allocations.
* Witnesses with non-convex types `x₀² + x₁² + t x₀`:
  `uTilt_endowOneT_exists_typeEconomy_core` (endowment `(1, t)`) and
  `uTilt_endowSplit_exists_typeEconomy_core`, where **no** trader has a strictly
  positive endowment (`not_positivePrices_endowSplit`): type `t < 1/2` owns only
  good `0`, type `t > 1/2` only good `1`, type `1/2` nothing.

## Scope

As in `GE/DistributionalRealization.lean`, the type assignment is constructed;
Aumann (1966) for a given assignment needs a purification step.
-/
module

public import EconLean.GE.AggregateEndowment
public import EconLean.GE.DistributionalRealization

@[expose] public section

noncomputable section

namespace Econ

namespace DistExistence

open MeasureTheory Set Filter Continuum

variable {ι : Type*} [Fintype ι]

/-- **Core equivalence with only the mean endowment positive**: if the type
assignment `τ` has distribution `ν` and `∫ ω dν ≫ 0`, the core of the type
economy is the set of Walrasian allocations. -/
theorem inCore_iff_typeEconomy_of_integral_pos [Nonempty ι] {K : Type*} [MetricSpace K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) (hmono : ∀ t, StronglyMonotone (prefOf (U t)))
    {ω : K → ι → ℝ} (hω : Continuous ω) (hω0 : ∀ t, 0 ≤ ω t) {τ : ℝ → K} (hτ : Measurable τ)
    {ν : Measure K} (hτν : (volume.restrict (Icc (0 : ℝ) 1)).map τ = ν)
    (hagg : ∀ i, 0 < ∫ t, ω t i ∂ν) (x : ℝ → ι → ℝ) :
    (typeEconomy U hω hω0 hτ).InCore x ↔ ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧
      (typeEconomy U hω hω0 hτ).IsWalrasianEquilibrium p x := by
  set E := typeEconomy U hω hω0 hτ
  have hUt : ∀ t, Continuous (U t) := fun t => hU.comp (Continuous.prodMk_right t)
  have he : ∀ i, 0 < (∫ a, E.endow a ∂E.μ) i := by
    intro i
    rw [eval_integral (fun j => E.endow_integrable.eval j)]
    change 0 < ∫ a, ω (τ a) i ∂(volume.restrict (Icc (0 : ℝ) 1))
    have := integral_map (μ := volume.restrict (Icc (0 : ℝ) 1)) (f := fun t => ω t i)
      hτ.aemeasurable ((continuous_apply i).comp hω).measurable.aestronglyMeasurable
    rw [hτν] at this
    rw [← this]
    exact hagg i
  exact ContinuumEconomy.inCore_iff_of_continuousPref (nonatomic_typeEconomy _ _ hτ) he
    (Eventually.of_forall fun a => (represents_prefOf _).rational)
    (Eventually.of_forall fun a => hmono (τ a))
    (Eventually.of_forall fun a => continuousPref_prefOf (hUt (τ a)))
    (measurableSet_P_typeEconomy hω _ hτ hU) x

/-- **Existence, nonempty core and core equivalence on Aumann's population with
only the mean endowment positive** (Hildenbrand 1974, ch. 2, with Aumann's 1964
core equivalence). The type assignment `τ` is constructed; Aumann (1966) for a
given `τ` is not covered. -/
theorem exists_typeEconomy_core_of_integral_pos [Nonempty ι] [DecidableEq ι] {K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) (hmono : ∀ t, StronglyMonotone (prefOf (U t)))
    {ω : K → ι → ℝ} (hω : Continuous ω) (hω0 : ∀ t, 0 ≤ ω t)
    (ν : Measure K) [IsProbabilityMeasure ν] (hagg : ∀ i, 0 < ∫ t, ω t i ∂ν) :
    ∃ (τ : ℝ → K) (hτ : Measurable τ), (volume.restrict (Icc (0 : ℝ) 1)).map τ = ν ∧
      (∃ p x, PositivePrices p ∧ (typeEconomy U hω hω0 hτ).IsWalrasianEquilibrium p x) ∧
      (∃ x, (typeEconomy U hω hω0 hτ).InCore x) ∧
      ∀ x, (typeEconomy U hω hω0 hτ).InCore x ↔ ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧
        (typeEconomy U hω hω0 hτ).IsWalrasianEquilibrium p x := by
  obtain ⟨p, ρ, hp, hρ, hm, hd, hi, he⟩ :=
    exists_equilibriumDistribution_of_integral_pos hU hmono hω hω0 ν hagg
  obtain ⟨τ, hτ, x, hx, hmap, heq⟩ := exists_realization_of_nonneg hω hω0 ρ hd hi (hm ▸ he)
  have hτν : (volume.restrict (Icc (0 : ℝ) 1)).map τ = ν := by
    rw [← hm, ← hmap, Measure.map_map measurable_fst (hτ.prodMk hx)]
    rfl
  exact ⟨τ, hτ, hτν, ⟨p, x, hp, heq⟩, ⟨x, heq.inCore⟩,
    inCore_iff_typeEconomy_of_integral_pos hU hmono hω hω0 hτ hτν hagg⟩

/-- **Witness.** Non-convex types `x₀² + x₁² + t x₀`, uniformly distributed,
with endowment `(1, t)`: type `0` owns none of good `1`. -/
theorem uTilt_endowOneT_exists_typeEconomy_core :
    ∃ (τ : ℝ → unitInterval) (hτ : Measurable τ),
      (volume.restrict (Icc (0 : ℝ) 1)).map τ = (volume : Measure unitInterval) ∧
      (∃ p x, PositivePrices p ∧ (typeEconomy uTilt continuous_endowOneT endowOneT_nonneg
        hτ).IsWalrasianEquilibrium p x) ∧
      (∃ x, (typeEconomy uTilt continuous_endowOneT endowOneT_nonneg hτ).InCore x) ∧
      ∀ x, (typeEconomy uTilt continuous_endowOneT endowOneT_nonneg hτ).InCore x ↔
        ∃ p : Fin 2 → ℝ, (∀ i, 0 < p i) ∧
          (typeEconomy uTilt continuous_endowOneT endowOneT_nonneg hτ).IsWalrasianEquilibrium p x :=
  exists_typeEconomy_core_of_integral_pos continuous_uTilt stronglyMonotone_uTilt
    continuous_endowOneT endowOneT_nonneg volume integral_endowOneT_pos

/-- Endowment `(max 0 (1 - 2t), max 0 (2t - 1))` of type `t ∈ [0,1]`: **every**
trader lacks at least one good (and type `1/2` owns nothing). -/
def endowSplit (t : unitInterval) : Fin 2 → ℝ :=
  ![max 0 (1 - 2 * (t : ℝ)), max 0 (2 * (t : ℝ) - 1)]

theorem continuous_endowSplit : Continuous endowSplit := by
  unfold endowSplit; refine continuous_pi fun i => ?_; fin_cases i <;> simp <;> fun_prop

theorem endowSplit_nonneg (t : unitInterval) : 0 ≤ endowSplit t := fun i => by
  fin_cases i <;> simp [endowSplit]

/-- No trader's endowment is strictly positive. -/
theorem not_positivePrices_endowSplit (t : unitInterval) : ¬ PositivePrices (endowSplit t) := by
  intro h; have h0 := h 0; have h1 := h 1
  simp [endowSplit] at h0 h1; linarith

/-- The mean endowment is strictly positive. -/
theorem integral_endowSplit_pos (i : Fin 2) :
    0 < ∫ t, endowSplit t i ∂(volume : Measure unitInterval) := by
  have hc : Continuous fun t => endowSplit t i := (continuous_apply i).comp continuous_endowSplit
  refine (integral_pos_iff_support_of_nonneg (fun t => endowSplit_nonneg t i)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).2 ?_
  rw [unitInterval.volume_def, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
  fin_cases i
  · refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo (0:ℝ) (1/2)) ?_)
    · simp
    · intro r hr
      refine ⟨⟨r, hr.1.le, by linarith [hr.2]⟩, ?_, rfl⟩
      simp [endowSplit]; linarith [hr.2]
  · refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo (1/2:ℝ) 1) ?_)
    · simp; norm_num
    · intro r hr
      refine ⟨⟨r, by linarith [hr.1], hr.2.le⟩, ?_, rfl⟩
      simp [endowSplit]; linarith [hr.1]

/-- **Witness where no trader has a strictly positive endowment.** Non-convex
types `x₀² + x₁² + t x₀`, uniformly distributed, endowment `endowSplit t`. -/
theorem uTilt_endowSplit_exists_typeEconomy_core :
    ∃ (τ : ℝ → unitInterval) (hτ : Measurable τ),
      (volume.restrict (Icc (0 : ℝ) 1)).map τ = (volume : Measure unitInterval) ∧
      (∃ p x, PositivePrices p ∧ (typeEconomy uTilt continuous_endowSplit endowSplit_nonneg
        hτ).IsWalrasianEquilibrium p x) ∧
      (∃ x, (typeEconomy uTilt continuous_endowSplit endowSplit_nonneg hτ).InCore x) ∧
      ∀ x, (typeEconomy uTilt continuous_endowSplit endowSplit_nonneg hτ).InCore x ↔
        ∃ p : Fin 2 → ℝ, (∀ i, 0 < p i) ∧
          (typeEconomy uTilt continuous_endowSplit endowSplit_nonneg hτ).IsWalrasianEquilibrium
            p x :=
  exists_typeEconomy_core_of_integral_pos continuous_uTilt stronglyMonotone_uTilt
    continuous_endowSplit endowSplit_nonneg volume integral_endowSplit_pos

end DistExistence

end Econ
