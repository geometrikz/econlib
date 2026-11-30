/-
# Aumann (1966) on an arbitrary nonatomic population of traders

`GE/AumannGivenTypes.lean` proves existence for any type assignment on the
traders `[0, 1]` with Lebesgue measure. Aumann's theorem allows **any** finite
nonatomic measure space of traders. This file removes the restriction to
`[0, 1]`.

## Main results

* `typeEconomyOn μ U hω hω0 hτ`: the continuum economy on a measure space
  `(Ω, μ)` in which trader `a` has type `τ a`.
* `exists_isWalrasianEquilibrium_typeEconomyOn`: for every finite nonatomic
  `μ`, every measurable `τ : Ω → K`, and strictly positive mean endowment
  `∫ ω (τ a) dμ ≫ 0`, a Walrasian equilibrium with `p ≫ 0` exists.
* `typeEconomyOn_core`: its core is nonempty and equals the set of Walrasian
  allocations (Aumann 1964).
* `nonatomic_prod`: a product with a nonatomic first factor is nonatomic.
* Witnesses: `idType_uTilt_endowSplit_massTwo_core` (total mass `2`, not a
  probability space) and `square_uTilt_endowSplit_core` (traders form the unit
  square, each type held by a continuum of traders); non-convex types, no
  trader holding both goods.

## Proof

For a probability measure the purification proof of
`exists_isWalrasianEquilibrium_typeEconomy` works verbatim, using Lyapunov's
convexity on `(Ω, μ)`. A finite nonzero `μ` is rescaled to a probability: the
rescaled population is still nonatomic and has the same equilibria.

## Scope

This is Aumann's theorem for **bounded** endowments and preferences
parametrized by a compact metric type space: utilities and endowments are
continuous in the type, so endowments are uniformly bounded, and preferences
are strongly monotone. Aumann (1966) allows arbitrary measurable
characteristics and unbounded integrable endowments.
-/
module

public import EconLean.GE.AumannGivenTypes

@[expose] public section

noncomputable section

namespace Econ

namespace DistExistence

open MeasureTheory Set Filter Continuum ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- The economy on a finite measure space of traders `(Ω, μ)`: trader `a` has
type `τ a`, utility `U (τ a)` and endowment `ω (τ a)`. -/
def typeEconomyOn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [OpensMeasurableSpace K] (U : K → (ι → ℝ) → ℝ) {ω : K → ι → ℝ} (hω : Continuous ω)
    (hω0 : ∀ t, 0 ≤ ω t) {τ : Ω → K} (hτ : Measurable τ) : ContinuumEconomy Ω ι where
  μ := μ
  pref a := prefOf (U (τ a))
  endow a := ω (τ a)
  endow_nonneg a := hω0 (τ a)
  endow_integrable := by
    obtain ⟨C, hC⟩ := (isCompact_range hω).isBounded.exists_norm_le
    exact Integrable.of_bound (hω.measurable.comp hτ).aestronglyMeasurable C
      (Eventually.of_forall fun a => hC _ ⟨τ a, rfl⟩)

/-- Existence on a nonatomic **probability** space of traders. -/
theorem exists_isWalrasianEquilibrium_typeEconomyOn_prob [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) (hmono : ∀ t, StronglyMonotone (prefOf (U t)))
    {ω : K → ι → ℝ} (hω : Continuous ω) (hω0 : ∀ t, 0 ≤ ω t) {τ : Ω → K} (hτ : Measurable τ)
    (hagg : ∀ i, 0 < ∫ a, ω (τ a) i ∂μ) :
    ∃ p x, PositivePrices p ∧ (typeEconomyOn μ U hω hω0 hτ).IsWalrasianEquilibrium p x := by
  classical
  set ν : Measure K := μ.map τ with hν
  have hνprob : IsProbabilityMeasure ν := inferInstance
  have hωi : ∀ i, Continuous fun t => ω t i := fun i => (continuous_apply i).comp hω
  have hagg' : ∀ i, 0 < ∫ t, ω t i ∂ν := fun i => by
    rw [hν, integral_map hτ.aemeasurable (hωi i).aestronglyMeasurable]; exact hagg i
  obtain ⟨p, ρ, hp, hρ, hm, hd, hi, he⟩ :=
    exists_equilibriumDistribution_of_integral_pos hU hmono hω hω0 ν hagg'
  have hΩne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := measure_univ (μ := μ)
    rw [Set.univ_eq_empty_iff.2 h, measure_empty] at this
    exact zero_ne_one this
  have hKne : Nonempty K := ⟨τ (Classical.arbitrary Ω)⟩
  -- the demand graph at `p` is closed
  set D : Set (K × (ι → ℝ)) := {z | z.2 ∈ demand (prefOf (U z.1)) p (cost p (ω z.1))}
    with hD
  have hDc : IsClosed D := by
    have h1 := isClosed_demand_graph_of_nonneg hU hω hω0 (P := {p}) isClosed_singleton
      (fun q hq => by rw [hq]; exact hp)
    have h2 := h1.preimage (continuous_const.prodMk (continuous_fst.prodMk continuous_snd) :
      Continuous fun z : K × (ι → ℝ) => (p, z.1, z.2))
    convert h2 using 1
    ext z
    simp [hD]
  have hDm : MeasurableSet D := hDc.measurableSet
  -- demanded bundles are bounded
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min p
  have hwc : Continuous fun t => cost p (ω t) := by
    unfold cost
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (hωi j)
  obtain ⟨t₁, -, ht₁⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hwc.continuousOn
  set C : ℝ := cost p (ω t₁) / p i₀ with hCdef
  have hC0 : 0 ≤ C := div_nonneg (Finset.sum_nonneg fun j _ =>
    mul_nonneg (hp j).le (hω0 t₁ j)) (hp i₀).le
  have hbound : ∀ z ∈ D, ‖z.2‖ ≤ C := by
    intro z hz
    refine (pi_norm_le_iff_of_nonneg hC0).2 fun j => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hz.1.1 j)]
    have h1 : p j * z.2 j ≤ cost p z.2 :=
      Finset.single_le_sum (f := fun m => p m * z.2 m)
        (fun m _ => mul_nonneg (hp m).le (hz.1.1 m)) (Finset.mem_univ j)
    have h2 : cost p (ω z.1) ≤ cost p (ω t₁) := ht₁ (mem_univ z.1)
    have h3 : p i₀ * z.2 j ≤ p j * z.2 j := mul_le_mul_of_nonneg_right (hi₀ j) (hz.1.1 j)
    rw [hCdef, le_div_iff₀ (hp i₀)]
    linarith [hz.1.2]
  -- disintegrate the equilibrium distribution and represent the kernel on `[0, 1]`
  have hdis : ν ⊗ₘ ρ.condKernel = ρ := by
    have := Measure.disintegrate ρ ρ.condKernel
    rwa [show ρ.fst = ν from hm] at this
  obtain ⟨g, hg, hgκ⟩ := Kernel.exists_measurable_map_eq_unitInterval ρ.condKernel
  have hgt : ∀ t, Measurable (g t) := fun t => hg.comp measurable_prodMk_left
  set g' : K → unitInterval → (ι → ℝ) := fun t u => if (t, g t u) ∈ D then g t u else 0
    with hg'def
  have hDpre : MeasurableSet {z : K × unitInterval | (z.1, g z.1 z.2) ∈ D} :=
    (measurable_fst.prodMk hg) hDm
  have hg' : Measurable (Function.uncurry g') := Measurable.ite hDpre hg measurable_const
  have hg'D : ∀ t u, (t, g t u) ∈ D → g' t u = g t u := fun t u h => ite_eq_left_iff.2 fun h' => absurd h h'
  have hg'b : ∀ t u, ‖g' t u‖ ≤ C := by
    intro t u
    by_cases h : (t, g t u) ∈ D
    · rw [hg'D t u h]; exact hbound _ h
    · simp only [hg'def, h, ite_false, norm_zero]; exact hC0
  -- almost every kernel draw is a demand pair
  have hgood : ∀ᵐ t ∂ν, ∀ᵐ u ∂(volume : Measure unitInterval), (t, g t u) ∈ D := by
    have hd' : ∀ᵐ z ∂(ν ⊗ₘ ρ.condKernel), z ∈ D := by rw [hdis]; exact hd
    filter_upwards [(Measure.ae_compProd_iff hDm).1 hd'] with t ht
    rw [← hgκ t] at ht
    exact ae_of_ae_map (hgt t).aemeasurable ht
  have hkint : ∀ᵐ t ∂ν, ∫ u, g' t u = ∫ y, y ∂(ρ.condKernel t) := by
    filter_upwards [hgood] with t ht
    have hmap := integral_map (μ := (volume : Measure unitInterval)) (hgt t).aemeasurable
      (f := fun y : ι → ℝ => y) aestronglyMeasurable_id
    rw [← hgκ t, hmap]
    exact integral_congr_ae (ht.mono fun u hu => hg'D t u hu)
  have hmeanρ : ∫ z, z.2 ∂ρ = ∫ t, ∫ u, g' t u ∂volume ∂ν := by
    have hi' : Integrable (fun z : K × (ι → ℝ) => z.2) (ν ⊗ₘ ρ.condKernel) := by
      rw [hdis]; exact hi
    rw [← hdis, Measure.integral_compProd hi']
    exact integral_congr_ae (hkint.mono fun t ht => ht.symm)
  -- transport to the given population
  set G : Ω → unitInterval → (ι → ℝ) := fun a u => g' (τ a) u with hGdef
  have hGm : Measurable (Function.uncurry G) :=
    hg'.comp ((hτ.comp measurable_fst).prodMk measurable_snd)
  have hGb : ∀ a u, ‖G a u‖ ≤ C := fun a u => hg'b _ _
  have hgoodpop : ∀ᵐ u ∂(volume : Measure unitInterval), ∀ᵐ a ∂μ, (τ a, g (τ a) u) ∈ D := by
    have h1 : ∀ᵐ a ∂μ, ∀ᵐ u ∂(volume : Measure unitInterval), (τ a, g (τ a) u) ∈ D :=
      ae_of_ae_map hτ.aemeasurable hgood
    have hset : MeasurableSet {x : Ω × unitInterval | (τ x.1, g (τ x.1) x.2) ∈ D} :=
      ((hτ.comp measurable_fst).prodMk (hg.comp ((hτ.comp measurable_fst).prodMk
        measurable_snd))) hDm
    exact (Measure.ae_ae_comm hset).1 h1
  -- each draw `u` gives a selection; their integrals form a convex set (Lyapunov)
  set F : Ω → Set (ι → ℝ) := fun a => demand (prefOf (U (τ a))) p (cost p (ω (τ a))) with hF
  set S := Lyapunov.selectionIntegral μ F with hS
  have hSc : Convex ℝ S := Lyapunov.convex_selectionIntegral hμ F
  have hGint : ∀ u, Integrable (fun a => G a u) μ := fun u =>
    Integrable.of_bound (hGm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable C
      (Eventually.of_forall fun a => hGb a u)
  set v : unitInterval → ι → ℝ := fun u => ∫ a, G a u ∂μ with hvdef
  have hvS : ∀ᵐ u ∂(volume : Measure unitInterval), v u ∈ S := by
    filter_upwards [hgoodpop] with u hu
    refine ⟨fun a => G a u, hGint u, hu.mono fun a ha => ?_, rfl⟩
    show g' (τ a) u ∈ F a
    rw [hg'D _ _ ha]
    exact ha
  have hvint : Integrable v (volume : Measure unitInterval) := by
    refine Integrable.of_bound (hGm.stronglyMeasurable.integral_prod_left).aestronglyMeasurable C
      (Eventually.of_forall fun u => ?_)
    have := norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall fun a => hGb a u)
    simpa using this
  obtain ⟨x, hxint, hxF, hxeq⟩ := Barycenter.integral_mem_of_ae_mem hSc hvint hvS
  -- the integral of the draws is the mean endowment
  have hGprod : Integrable (Function.uncurry G) (μ.prod (volume : Measure unitInterval)) :=
    Integrable.of_bound hGm.aestronglyMeasurable C (Eventually.of_forall fun z => hGb z.1 z.2)
  have hval : ∫ u, v u ∂(volume : Measure unitInterval) = ∫ a, ω (τ a) ∂μ := by
    have h1 : ∫ u, v u ∂(volume : Measure unitInterval) =
        ∫ a, ∫ u, G a u ∂(volume : Measure unitInterval) ∂μ :=
      (integral_integral_swap hGprod).symm
    have h2 : ∫ a, ∫ u, G a u ∂(volume : Measure unitInterval) ∂μ =
        ∫ t, ∫ u, g' t u ∂(volume : Measure unitInterval) ∂ν := by
      rw [hν, integral_map hτ.aemeasurable
        (hg'.stronglyMeasurable.integral_prod_right).aestronglyMeasurable]
    rw [h1, h2, ← hmeanρ, he, hν, integral_map hτ.aemeasurable hω.aestronglyMeasurable]
  refine ⟨p, x, hp, ⟨hxint, hxF.mono fun a ha => ha.1.1, ?_⟩, hxF⟩
  change ∫ a, x a ∂μ = ∫ a, ω (τ a) ∂μ
  rw [← hxeq, hval]


/-- **Aumann (1966) on any nonatomic population** (type-space case, bounded
endowments). For every
finite nonatomic measure space of traders `(Ω, μ)` and every measurable
assignment `τ` of (possibly non-convex) types with strictly positive mean
endowment, there is a Walrasian equilibrium with `p ≫ 0`. -/
theorem exists_isWalrasianEquilibrium_typeEconomyOn [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) (hmono : ∀ t, StronglyMonotone (prefOf (U t)))
    {ω : K → ι → ℝ} (hω : Continuous ω) (hω0 : ∀ t, 0 ≤ ω t) {τ : Ω → K} (hτ : Measurable τ)
    (hagg : ∀ i, 0 < ∫ a, ω (τ a) i ∂μ) :
    ∃ p x, PositivePrices p ∧ (typeEconomyOn μ U hω hω0 hτ).IsWalrasianEquilibrium p x := by
  have hc0 : μ univ ≠ 0 := by
    intro h
    rw [Measure.measure_univ_eq_zero] at h
    have := hagg (Classical.arbitrary ι)
    simp [h] at this
  have hctop : μ univ ≠ ⊤ := measure_ne_top μ univ
  set μ' : Measure Ω := (μ univ)⁻¹ • μ with hμ'
  have hcinv0 : (μ univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hctop
  have hcinvtop : (μ univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hc0
  have hμ'prob : IsProbabilityMeasure μ' := ⟨by
    simp only [hμ', smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hc0 hctop⟩
  have hμ'na : Lyapunov.Nonatomic μ' :=
    Lyapunov.Nonatomic.of_absolutelyContinuous hμ (Measure.smul_absolutelyContinuous)
  have hr : 0 < ((μ univ)⁻¹).toReal := ENNReal.toReal_pos hcinv0 hcinvtop
  have hagg' : ∀ i, 0 < ∫ a, ω (τ a) i ∂μ' := fun i => by
    rw [hμ', integral_smul_measure, smul_eq_mul]
    exact mul_pos hr (hagg i)
  have hae : ∀ {P : Ω → Prop}, (∀ᵐ a ∂μ', P a) → ∀ᵐ a ∂μ, P a := fun h => by
    rw [ae_iff] at h ⊢
    simpa [hμ', hcinv0] using h
  obtain ⟨p, x, hp, ⟨hxint, hx0, hxeq⟩, hxd⟩ :=
    exists_isWalrasianEquilibrium_typeEconomyOn_prob hμ'na hU hmono hω hω0 hτ hagg'
  refine ⟨p, x, hp, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (integrable_smul_measure hcinv0 hcinvtop).1 hxint
  · exact hae hx0
  · change ∫ a, x a ∂μ' = ∫ a, ω (τ a) ∂μ' at hxeq
    change ∫ a, x a ∂μ = ∫ a, ω (τ a) ∂μ
    rw [hμ', integral_smul_measure, integral_smul_measure] at hxeq
    exact smul_right_injective _ hr.ne' hxeq
  · exact hae hxd

/-- **Aumann's core equivalence and nonempty core on any nonatomic population**
(type-space case of Aumann 1964, 1966). -/
theorem typeEconomyOn_core [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) (hmono : ∀ t, StronglyMonotone (prefOf (U t)))
    {ω : K → ι → ℝ} (hω : Continuous ω) (hω0 : ∀ t, 0 ≤ ω t) {τ : Ω → K} (hτ : Measurable τ)
    (hagg : ∀ i, 0 < ∫ a, ω (τ a) i ∂μ) :
    (∃ x, (typeEconomyOn μ U hω hω0 hτ).InCore x) ∧
      ∀ x, (typeEconomyOn μ U hω hω0 hτ).InCore x ↔ ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧
        (typeEconomyOn μ U hω hω0 hτ).IsWalrasianEquilibrium p x := by
  set E := typeEconomyOn μ U hω hω0 hτ with hE
  obtain ⟨p, x, -, hx⟩ :=
    exists_isWalrasianEquilibrium_typeEconomyOn hμ hU hmono hω hω0 hτ hagg
  refine ⟨⟨x, hx.inCore⟩, fun y => ?_⟩
  have hfin : IsFiniteMeasure E.μ := ‹IsFiniteMeasure μ›
  have hUt : ∀ t, Continuous (U t) := fun t => hU.comp (Continuous.prodMk_right t)
  have he : ∀ i, 0 < (∫ a, E.endow a ∂E.μ) i := by
    intro i
    rw [eval_integral (fun j => E.endow_integrable.eval j)]
    exact hagg i
  have hR : MeasurableSet {q : Ω × (ι → ℝ) × (ι → ℝ) | P (E.pref q.1) q.2.1 q.2.2} := by
    have hm : ∀ j : Ω × (ι → ℝ) × (ι → ℝ) → (ι → ℝ), Measurable j →
        Measurable fun q : Ω × (ι → ℝ) × (ι → ℝ) => U (τ q.1) (j q) := fun j hj =>
      hU.measurable.comp ((hτ.comp measurable_fst).prodMk hj)
    have h1 := hm _ (measurable_fst.comp measurable_snd)
    have h2 := hm _ (measurable_snd.comp measurable_snd)
    exact (measurableSet_le h2 h1).inter (measurableSet_le h1 h2).compl
  exact ContinuumEconomy.inCore_iff_of_continuousPref hμ he
    (Eventually.of_forall fun a => (represents_prefOf _).rational)
    (Eventually.of_forall fun a => hmono (τ a))
    (Eventually.of_forall fun a => continuousPref_prefOf (hUt (τ a))) hR y

instance : IsFiniteMeasure ((2 : ENNReal) • volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by
    rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
    simp only [sub_zero, ENNReal.ofReal_one, smul_eq_mul, mul_one]
    exact ENNReal.ofNat_lt_top⟩

/-- A population of total mass `2`: Lebesgue measure on `[0, 1]` doubled. -/
theorem nonatomic_two_smul_volume_Icc :
    Lyapunov.Nonatomic ((2 : ENNReal) • volume.restrict (Icc (0 : ℝ) 1)) :=
  Lyapunov.Nonatomic.of_absolutelyContinuous Lyapunov.nonatomic_volume_Icc
    Measure.smul_absolutelyContinuous

/-- **Witness on a population that is not a probability space.** Traders form
`[0, 1]` with mass `2`, trader `a` has her own non-convex type `a` (utility
`x₀² + x₁² + a x₀`) and endowment `endowSplit a`: equilibrium exists and the core
is nonempty and Walrasian. -/
theorem idType_uTilt_endowSplit_massTwo_core :
    (∃ x, (typeEconomyOn ((2 : ENNReal) • volume.restrict (Icc (0 : ℝ) 1)) uTilt
        continuous_endowSplit endowSplit_nonneg measurable_idType).InCore x) ∧
      ∀ x, (typeEconomyOn ((2 : ENNReal) • volume.restrict (Icc (0 : ℝ) 1)) uTilt
        continuous_endowSplit endowSplit_nonneg measurable_idType).InCore x ↔
        ∃ p : Fin 2 → ℝ, (∀ i, 0 < p i) ∧
          (typeEconomyOn ((2 : ENNReal) • volume.restrict (Icc (0 : ℝ) 1)) uTilt
            continuous_endowSplit endowSplit_nonneg measurable_idType).IsWalrasianEquilibrium
              p x := by
  refine typeEconomyOn_core nonatomic_two_smul_volume_Icc continuous_uTilt
    stronglyMonotone_uTilt continuous_endowSplit endowSplit_nonneg measurable_idType fun i => ?_
  rw [integral_smul_measure, smul_eq_mul]
  have := integral_map (μ := volume.restrict (Icc (0 : ℝ) 1)) measurable_idType.aemeasurable
    (f := fun t => endowSplit t i)
    ((continuous_apply i).comp continuous_endowSplit).aestronglyMeasurable
  rw [map_idType] at this
  rw [← this]
  exact mul_pos (by norm_num) (integral_endowSplit_pos i)

/-- **A product with a nonatomic first factor is nonatomic.** -/
theorem nonatomic_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : Lyapunov.Nonatomic μ) :
    Lyapunov.Nonatomic (μ.prod ν) := by
  intro s hs hpos
  set m : Measure α := ((μ.prod ν).restrict s).map Prod.fst with hm
  have hmA : ∀ A, MeasurableSet A → m A = (μ.prod ν) (s ∩ Prod.fst ⁻¹' A) := fun A hA => by
    rw [hm, Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA),
      inter_comm]
  have hmfin : IsFiniteMeasure m := inferInstance
  have hac : m ≪ μ := by
    intro A hA0
    obtain ⟨B, hAB, hB, hB0⟩ := exists_measurable_superset_of_null hA0
    refine measure_mono_null hAB ?_
    rw [hmA B hB]
    refine measure_mono_null inter_subset_right ?_
    rw [show Prod.fst ⁻¹' B = B ×ˢ (univ : Set β) by ext; simp,
      Measure.prod_prod, hB0, zero_mul]
  have hmna := Lyapunov.Nonatomic.of_absolutelyContinuous hμ hac
  have hmuniv : m univ = (μ.prod ν) s := by rw [hmA univ MeasurableSet.univ]; simp
  obtain ⟨A, -, hA, hA0, hAlt⟩ := hmna univ MeasurableSet.univ (by rw [hmuniv]; exact hpos)
  refine ⟨s ∩ Prod.fst ⁻¹' A, inter_subset_left, hs.inter (measurable_fst hA), ?_, ?_⟩
  · rw [← hmA A hA]; exact hA0
  · rw [← hmA A hA, ← hmuniv]; exact hAlt

/-- **Witness on a two-dimensional population.** Traders `(a, b)` form the unit
square (Lebesgue measure on `[0,1]` times the uniform measure on `[0,1]`); trader
`(a, b)` has type `a`, so every type is held by a continuum of traders. -/
theorem square_uTilt_endowSplit_core :
    (∃ x, (typeEconomyOn ((volume.restrict (Icc (0 : ℝ) 1)).prod
        (volume : Measure unitInterval)) uTilt continuous_endowSplit endowSplit_nonneg
        (measurable_idType.comp measurable_fst)).InCore x) ∧
      ∀ x, (typeEconomyOn ((volume.restrict (Icc (0 : ℝ) 1)).prod
        (volume : Measure unitInterval)) uTilt continuous_endowSplit endowSplit_nonneg
        (measurable_idType.comp measurable_fst)).InCore x ↔
        ∃ p : Fin 2 → ℝ, (∀ i, 0 < p i) ∧
          (typeEconomyOn ((volume.restrict (Icc (0 : ℝ) 1)).prod
            (volume : Measure unitInterval)) uTilt continuous_endowSplit endowSplit_nonneg
            (measurable_idType.comp measurable_fst)).IsWalrasianEquilibrium p x := by
  refine typeEconomyOn_core (nonatomic_prod Lyapunov.nonatomic_volume_Icc) continuous_uTilt
    stronglyMonotone_uTilt continuous_endowSplit endowSplit_nonneg _ fun i => ?_
  have hfst := integral_fun_fst (μ := volume.restrict (Icc (0 : ℝ) 1))
    (ν := (volume : Measure unitInterval)) (fun r => endowSplit (idType r) i)
  simp only [Function.comp_apply]
  rw [hfst]
  simp only [probReal_univ, one_smul]
  have := integral_map (μ := volume.restrict (Icc (0 : ℝ) 1)) measurable_idType.aemeasurable
    (f := fun t => endowSplit t i)
    ((continuous_apply i).comp continuous_endowSplit).aestronglyMeasurable
  rw [map_idType] at this
  rw [← this]
  simpa using integral_endowSplit_pos i

end DistExistence

end Econ
