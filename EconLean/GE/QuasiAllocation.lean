/-
# Quasi-equilibrium allocations with possibly zero prices

`GE.QuasiEquilibrium` proves Hildenbrand's quasi-equilibrium theorem for
distributions of characteristics. This file derives the allocation-level
(Aumann-style) statement: on any finite nonatomic population with a measurable
characteristic map, there are prices in the simplex and an integrable allocation
in which almost every trader's bundle is in her quasi-demand, total consumption
is at most total endowment, and every good in excess supply is free.

## Main results

* `IsQuasiEquilibrium`, `IsFreeDisposalEquilibrium`: the allocation-level notions
  (prices in the simplex, `∫ x ≤ ∫ e`, `pᵢ (∫ eᵢ - ∫ xᵢ) = 0`).
* `exists_quasiEquilibrium_charEconomyOn`: existence for a compact metric family
  of jointly continuous monotone utilities, measurable characteristics,
  integrable endowments with `∫ e ≫ 0`.
* `exists_freeDisposalEquilibrium_charEconomyOn`: if moreover `e ≫ 0` a.e.,
  almost every bundle is in the demand.
* Witness: a population of Leontief traders owning `(1, 2)` has a free-disposal
  equilibrium allocation (`leontief_allocation_exists`) but no Walrasian
  equilibrium with `p ≫ 0` (`leontief_allocation_no_positive`). Exact clearing
  is attainable at `p = (1, 0)` (`leontief_allocation_exact`), so the witness
  shows that zero prices are needed, not that free disposal is.

## Proof

Push the population forward to a distribution of characteristics, take a
quasi-equilibrium distribution `ρ`, disintegrate it and represent the kernel by
a map `g` on `[0, 1]`. For almost every draw `u`, `a ↦ g (c a) u` is an
integrable selection of the quasi-demand (Fubini; zero prices mean demand is not
bounded by wealth, so integrability comes from `∫ ‖x‖ dρ < ∞`). The integrals of
the selections form a convex set (Lyapunov), which therefore contains their
average `∫ x dρ`.

## Scope

As in `GE.QuasiEquilibrium`, preferences come from a compact metric family of
jointly continuous monotone utilities.
-/
module

public import EconLean.GE.QuasiEquilibrium
public import EconLean.GE.IntegrableAllocation

@[expose] public section

noncomputable section

namespace Econ

namespace DistExistence

open MeasureTheory Set Filter Continuum ProbabilityTheory TopologicalSpace

variable {ι : Type*} [Fintype ι]

/-- `(p, x)` is a **quasi-equilibrium with free disposal**: prices in the
simplex; `x` integrable; almost every bundle in the quasi-demand; total
consumption at most total endowment; goods in excess supply are free. -/
def IsQuasiEquilibrium {Ω : Type*} [MeasurableSpace Ω] (E : ContinuumEconomy Ω ι)
    (p : ι → ℝ) (x : Ω → ι → ℝ) : Prop :=
  p ∈ priceSimplex ι ∧ Integrable x E.μ ∧
    (∀ᵐ a ∂E.μ, x a ∈ quasiDemand (E.pref a) p (cost p (E.endow a))) ∧
    (∀ i, ∫ a, x a i ∂E.μ ≤ ∫ a, E.endow a i ∂E.μ) ∧
    ∀ i, p i * (∫ a, E.endow a i ∂E.μ - ∫ a, x a i ∂E.μ) = 0

/-- `(p, x)` is a **Walrasian equilibrium with free disposal**: as above, with
almost every bundle in the demand. -/
def IsFreeDisposalEquilibrium {Ω : Type*} [MeasurableSpace Ω] (E : ContinuumEconomy Ω ι)
    (p : ι → ℝ) (x : Ω → ι → ℝ) : Prop :=
  p ∈ priceSimplex ι ∧ Integrable x E.μ ∧
    (∀ᵐ a ∂E.μ, x a ∈ demand (E.pref a) p (cost p (E.endow a))) ∧
    (∀ i, ∫ a, x a i ∂E.μ ≤ ∫ a, E.endow a i ∂E.μ) ∧
    ∀ i, p i * (∫ a, E.endow a i ∂E.μ - ∫ a, x a i ∂E.μ) = 0

/-- Existence of a quasi-equilibrium allocation on a nonatomic **probability**
space of traders. -/
theorem exists_quasiEquilibrium_charEconomyOn_prob [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) (hmono : ∀ t, MonotonePref (prefOf (U t)))
    {c : Ω → K × (ι → ℝ)} (hc : Measurable c) (hc0 : ∀ a, 0 ≤ (c a).2)
    (hint : Integrable (fun a => (c a).2) μ) (hagg : ∀ i, 0 < ∫ a, (c a).2 i ∂μ) :
    ∃ p x, IsQuasiEquilibrium (charEconomyOn μ U hc0 hint) p x := by
  classical
  set ν : Measure (K × (ι → ℝ)) := μ.map c with hν
  have hsnd : Continuous fun t : K × (ι → ℝ) => t.2 := continuous_snd
  have hν0 : ∀ᵐ t ∂ν, 0 ≤ t.2 :=
    (ae_map_iff hc.aemeasurable (isClosed_le continuous_const hsnd).measurableSet).2
      (Eventually.of_forall hc0)
  have hνint : Integrable (fun t : K × (ι → ℝ) => t.2) ν :=
    (integrable_map_measure hsnd.aestronglyMeasurable hc.aemeasurable).2 hint
  have hecoord : ∀ i, ∫ t, t.2 i ∂ν = ∫ a, (c a).2 i ∂μ := fun i => by
    have := integral_map (μ := μ) hc.aemeasurable (f := fun t : K × (ι → ℝ) => t.2 i)
      ((continuous_apply i).comp hsnd).aestronglyMeasurable
    rw [hν, this]
  have hagg' : ∀ i, 0 < ∫ t, t.2 i ∂ν := fun i => by rw [hecoord]; exact hagg i
  obtain ⟨p, ρ, hp, hρ, hm, hq, -, hi, hle, hfd⟩ :=
    exists_quasiEquilibriumDistribution hU hmono ν hν0 hνint hagg'
  -- the quasi-demand graph at `p`
  set D : Set ((K × (ι → ℝ)) × (ι → ℝ)) :=
    {z | z.2 ∈ quasiDemand (prefOf (U z.1.1)) p (cost p z.1.2)} with hD
  have hDc : IsClosed D := by
    have h1 := isClosed_quasiDemand_graph (K := K × (ι → ℝ)) (U := fun t => U t.1)
      (hU.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      (ω := fun t => t.2) continuous_snd
    exact h1.preimage (continuous_const.prodMk (continuous_fst.prodMk continuous_snd) :
      Continuous fun z : (K × (ι → ℝ)) × (ι → ℝ) => (p, z.1, z.2))
  have hDm : MeasurableSet D := hDc.measurableSet
  -- disintegrate and represent the kernel on `[0, 1]`
  have hdis : ν ⊗ₘ ρ.condKernel = ρ := by
    have := Measure.disintegrate ρ ρ.condKernel
    rwa [show ρ.fst = ν from hm] at this
  obtain ⟨g, hg, hgκ⟩ := Kernel.exists_measurable_map_eq_unitInterval ρ.condKernel
  have hgt : ∀ t, Measurable (g t) := fun t => hg.comp measurable_prodMk_left
  set g' : K × (ι → ℝ) → unitInterval → (ι → ℝ) :=
    fun t u => if (t, g t u) ∈ D then g t u else 0 with hg'def
  have hDpre : MeasurableSet {z : (K × (ι → ℝ)) × unitInterval | (z.1, g z.1 z.2) ∈ D} :=
    (measurable_fst.prodMk hg) hDm
  have hg' : Measurable (Function.uncurry g') := Measurable.ite hDpre hg measurable_const
  have hg'D : ∀ t u, (t, g t u) ∈ D → g' t u = g t u := fun t u h =>
    ite_eq_left_iff.2 fun h' => absurd h h'
  have hg'le : ∀ t u, ‖g' t u‖ ≤ ‖g t u‖ := by
    intro t u
    by_cases h : (t, g t u) ∈ D
    · rw [hg'D t u h]
    · simp only [hg'def, h, ite_false, norm_zero]; exact norm_nonneg _
  have hgood : ∀ᵐ t ∂ν, ∀ᵐ u ∂(volume : Measure unitInterval), (t, g t u) ∈ D := by
    have hd' : ∀ᵐ z ∂(ν ⊗ₘ ρ.condKernel), z ∈ D := by rw [hdis]; exact hq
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
    have hi' : Integrable (fun z : (K × (ι → ℝ)) × (ι → ℝ) => z.2) (ν ⊗ₘ ρ.condKernel) := by
      rw [hdis]; exact hi
    rw [← hdis, Measure.integral_compProd hi']
    exact integral_congr_ae (hkint.mono fun t ht => ht.symm)
  -- the draws are jointly integrable (consumption may be unbounded at zero prices)
  have hgint : Integrable (Function.uncurry g) (ν.prod (volume : Measure unitInterval)) := by
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    have h2 : ∀ t, ∫⁻ u, ‖g t u‖ₑ ∂(volume : Measure unitInterval) =
        ∫⁻ y, ‖y‖ₑ ∂(ρ.condKernel t) := fun t => by
      rw [← hgκ t, lintegral_map measurable_eNorm (hgt t)]
    show ∫⁻ z, ‖Function.uncurry g z‖ₑ ∂(ν.prod volume) < ⊤
    calc ∫⁻ z, ‖Function.uncurry g z‖ₑ ∂(ν.prod volume)
        = ∫⁻ t, ∫⁻ u, ‖g t u‖ₑ ∂(volume : Measure unitInterval) ∂ν :=
          lintegral_prod _ hg.eNorm.aemeasurable
      _ = ∫⁻ t, ∫⁻ y, ‖y‖ₑ ∂(ρ.condKernel t) ∂ν := lintegral_congr fun t => h2 t
      _ = ∫⁻ z, ‖z.2‖ₑ ∂ρ := by
          rw [← Measure.lintegral_compProd measurable_snd.eNorm, hdis]
      _ < ⊤ := hi.2
  have hg'int : Integrable (Function.uncurry g') (ν.prod (volume : Measure unitInterval)) :=
    hgint.mono hg'.aestronglyMeasurable (Eventually.of_forall fun z => hg'le z.1 z.2)
  -- transport to the given population
  set G : Ω → unitInterval → (ι → ℝ) := fun a u => g' (c a) u with hGdef
  have hΦ : Measurable fun z : Ω × unitInterval => (c z.1, z.2) :=
    (hc.comp measurable_fst).prodMk measurable_snd
  have hmapΦ : (μ.prod (volume : Measure unitInterval)).map (fun z => (c z.1, z.2)) =
      ν.prod (volume : Measure unitInterval) := by
    have := Measure.map_prod_map μ (volume : Measure unitInterval) hc measurable_id
    rw [Measure.map_id] at this
    rw [hν, this]
    rfl
  have hGprod : Integrable (Function.uncurry G) (μ.prod (volume : Measure unitInterval)) := by
    rw [← hmapΦ] at hg'int
    exact (integrable_map_measure hg'int.1 hΦ.aemeasurable).1 hg'int
  have hgoodpop : ∀ᵐ u ∂(volume : Measure unitInterval), ∀ᵐ a ∂μ, (c a, g (c a) u) ∈ D := by
    have h1 : ∀ᵐ a ∂μ, ∀ᵐ u ∂(volume : Measure unitInterval), (c a, g (c a) u) ∈ D :=
      ae_of_ae_map hc.aemeasurable hgood
    have hset : MeasurableSet {x : Ω × unitInterval | (c x.1, g (c x.1) x.2) ∈ D} :=
      ((hc.comp measurable_fst).prodMk (hg.comp ((hc.comp measurable_fst).prodMk
        measurable_snd))) hDm
    exact (Measure.ae_ae_comm hset).1 h1
  -- Lyapunov: the integrals of quasi-demand selections form a convex set
  set F : Ω → Set (ι → ℝ) := fun a => quasiDemand (prefOf (U (c a).1)) p (cost p (c a).2) with hF
  set S := Lyapunov.selectionIntegral μ F with hS
  have hSc : Convex ℝ S := Lyapunov.convex_selectionIntegral hμ F
  set v : unitInterval → ι → ℝ := fun u => ∫ a, G a u ∂μ with hvdef
  have hvS : ∀ᵐ u ∂(volume : Measure unitInterval), v u ∈ S := by
    filter_upwards [hgoodpop, hGprod.prod_left_ae] with u hu hiu
    refine ⟨fun a => G a u, hiu, hu.mono fun a ha => ?_, rfl⟩
    show g' (c a) u ∈ F a
    rw [hg'D _ _ ha]
    exact ha
  have hvint : Integrable v (volume : Measure unitInterval) := hGprod.integral_prod_right
  obtain ⟨x, hxint, hxF, hxeq⟩ := Barycenter.integral_mem_of_ae_mem hSc hvint hvS
  have hval : ∫ u, v u ∂(volume : Measure unitInterval) = ∫ z, z.2 ∂ρ := by
    have h1 : ∫ u, v u ∂(volume : Measure unitInterval) =
        ∫ a, ∫ u, G a u ∂(volume : Measure unitInterval) ∂μ :=
      (integral_integral_swap hGprod).symm
    have h2 : ∫ a, ∫ u, G a u ∂(volume : Measure unitInterval) ∂μ =
        ∫ t, ∫ u, g' t u ∂(volume : Measure unitInterval) ∂ν := by
      rw [hν, integral_map hc.aemeasurable
        (hg'.stronglyMeasurable.integral_prod_right).aestronglyMeasurable]
    rw [h1, h2, ← hmeanρ]
  have hxcoord : ∀ i, ∫ a, x a i ∂μ = ∫ z, z.2 i ∂ρ := fun i => by
    rw [← eval_integral (fun j => hxint.eval j), ← eval_integral (fun j => hi.eval j),
      ← hxeq, hval]
  refine ⟨p, x, hp, hxint, hxF, fun i => ?_, fun i => ?_⟩
  · show ∫ a, x a i ∂μ ≤ ∫ a, (c a).2 i ∂μ
    rw [hxcoord, ← hecoord]; exact hle i
  · show p i * (∫ a, (c a).2 i ∂μ - ∫ a, x a i ∂μ) = 0
    rw [hxcoord, ← hecoord]; exact hfd i

/-- **Quasi-equilibrium allocations with possibly zero prices** (Hildenbrand
1974, allocation form). Preferences come from a compact metric family `K` of
jointly continuous monotone utilities (Leontief, linear, Cobb–Douglas; no
free-good property, no convexity). For every finite nonatomic measure space of
traders and every measurable characteristic map `c` with `(c a).2 ≥ 0`
integrable (possibly unbounded) and `∫ e ≫ 0`, there are prices `p` in the
simplex and an integrable allocation `x` with almost every `x a` in the
quasi-demand, `∫ x ≤ ∫ e`, and `pᵢ (∫ eᵢ - ∫ xᵢ) = 0`. -/
theorem exists_quasiEquilibrium_charEconomyOn [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) (hmono : ∀ t, MonotonePref (prefOf (U t)))
    {c : Ω → K × (ι → ℝ)} (hc : Measurable c) (hc0 : ∀ a, 0 ≤ (c a).2)
    (hint : Integrable (fun a => (c a).2) μ) (hagg : ∀ i, 0 < ∫ a, (c a).2 i ∂μ) :
    ∃ p x, IsQuasiEquilibrium (charEconomyOn μ U hc0 hint) p x := by
  have hc0' : μ univ ≠ 0 := by
    intro h
    rw [Measure.measure_univ_eq_zero] at h
    have := hagg (Classical.arbitrary ι)
    simp [h] at this
  have hctop : μ univ ≠ ⊤ := measure_ne_top μ univ
  set μ' : Measure Ω := (μ univ)⁻¹ • μ with hμ'
  have hcinv0 : (μ univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hctop
  have hcinvtop : (μ univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hc0'
  have hμ'prob : IsProbabilityMeasure μ' := ⟨by
    simp only [hμ', smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hc0' hctop⟩
  have hμ'na : Lyapunov.Nonatomic μ' :=
    Lyapunov.Nonatomic.of_absolutelyContinuous hμ (Measure.smul_absolutelyContinuous)
  have hr : 0 < ((μ univ)⁻¹).toReal := ENNReal.toReal_pos hcinv0 hcinvtop
  have hint' : Integrable (fun a => (c a).2) μ' := hint.smul_measure hcinvtop
  have hsc : ∀ f : Ω → ℝ, ∫ a, f a ∂μ' = ((μ univ)⁻¹).toReal * ∫ a, f a ∂μ := fun f => by
    rw [hμ', integral_smul_measure, smul_eq_mul]
  have hagg' : ∀ i, 0 < ∫ a, (c a).2 i ∂μ' := fun i => by
    rw [hsc]; exact mul_pos hr (hagg i)
  have hae : ∀ {P : Ω → Prop}, (∀ᵐ a ∂μ', P a) → ∀ᵐ a ∂μ, P a := fun h => by
    rw [ae_iff] at h ⊢
    simpa [hμ', hcinv0] using h
  obtain ⟨p, x, hp, hxint, hxq, hxle, hxfd⟩ :=
    exists_quasiEquilibrium_charEconomyOn_prob hμ'na hU hmono hc hc0 hint' hagg'
  refine ⟨p, x, hp, (integrable_smul_measure hcinv0 hcinvtop).1 hxint, hae hxq,
    fun i => ?_, fun i => ?_⟩
  · have h := hxle i
    change ∫ a, x a i ∂μ' ≤ ∫ a, (c a).2 i ∂μ' at h
    change ∫ a, x a i ∂μ ≤ ∫ a, (c a).2 i ∂μ
    rw [hsc, hsc] at h
    exact le_of_mul_le_mul_left h hr
  · have h := hxfd i
    change p i * (∫ a, (c a).2 i ∂μ' - ∫ a, x a i ∂μ') = 0 at h
    change p i * (∫ a, (c a).2 i ∂μ - ∫ a, x a i ∂μ) = 0
    rw [hsc, hsc, ← mul_sub, mul_left_comm] at h
    exact (mul_eq_zero.1 h).resolve_left hr.ne'

/-- **Free-disposal equilibrium allocations**: if moreover almost every endowment
is strictly positive, almost every bundle is in the demand. -/
theorem exists_freeDisposalEquilibrium_charEconomyOn [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) (hmono : ∀ t, MonotonePref (prefOf (U t)))
    {c : Ω → K × (ι → ℝ)} (hc : Measurable c) (hc0 : ∀ a, 0 ≤ (c a).2)
    (hpos : ∀ᵐ a ∂μ, ∀ i, 0 < (c a).2 i)
    (hint : Integrable (fun a => (c a).2) μ) (hagg : ∀ i, 0 < ∫ a, (c a).2 i ∂μ) :
    ∃ p x, IsFreeDisposalEquilibrium (charEconomyOn μ U hc0 hint) p x := by
  obtain ⟨p, x, hp, hxint, hxq, hxle, hxfd⟩ :=
    exists_quasiEquilibrium_charEconomyOn hμ hU hmono hc hc0 hint hagg
  refine ⟨p, x, hp, hxint, ?_, hxle, hxfd⟩
  change ∀ᵐ a ∂μ, x a ∈ demand (prefOf (U (c a).1)) p (cost p (c a).2)
  have hxq' : ∀ᵐ a ∂μ, x a ∈ quasiDemand (prefOf (U (c a).1)) p (cost p (c a).2) := hxq
  filter_upwards [hxq', hpos] with a ha hap
  have hUt : Continuous (U (c a).1) := hU.comp (Continuous.prodMk_right _)
  refine mem_demand_of_mem_quasiDemand hUt hp.1 ?_ ha
  obtain ⟨j, hj⟩ : ∃ j, 0 < p j := by
    by_contra h
    push Not at h
    have : ∑ j, p j ≤ 0 := Finset.sum_nonpos fun j _ => h j
    linarith [hp.2]
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hp.1 i) (hap i).le)
    ⟨j, Finset.mem_univ j, mul_pos hj (hap j)⟩

/-! ### Witness: a population of Leontief traders -/

/-- Every trader has the (single) type `0` and owns `(1, 2)`. -/
def leoChar (_ : ℝ) : unitInterval × (Fin 2 → ℝ) := (0, ![1, 2])

theorem leoChar_nonneg (a : ℝ) : 0 ≤ (leoChar a).2 := fun i => by
  fin_cases i <;> simp [leoChar]

theorem integrable_leoChar :
    Integrable (fun a => (leoChar a).2) (volume.restrict (Icc (0 : ℝ) 1)) :=
  integrable_const _

theorem integral_leoChar (i : Fin 2) :
    ∫ a, (leoChar a).2 i ∂(volume.restrict (Icc (0 : ℝ) 1)) = (![1, 2] : Fin 2 → ℝ) i := by
  simp [leoChar, integral_const]

/-- **Witness (existence)**: Leontief traders `a ∈ [0,1]` owning `(1, 2)` have a
free-disposal equilibrium allocation. -/
theorem leontief_allocation_exists :
    ∃ p x, IsFreeDisposalEquilibrium (charEconomyOn (volume.restrict (Icc (0 : ℝ) 1))
      (fun _ => leontief) leoChar_nonneg integrable_leoChar) p x :=
  exists_freeDisposalEquilibrium_charEconomyOn (K := unitInterval)
    (U := fun _ => leontief) Lyapunov.nonatomic_volume_Icc
    (continuous_leontief.comp continuous_snd) (fun _ => monotonePref_leontief)
    measurable_const leoChar_nonneg
    (Eventually.of_forall fun a i => by fin_cases i <;> simp)
    integrable_leoChar fun i => by fin_cases i <;> simp [integral_const]

/-- **Exact clearing is attainable here**: at `p = (1, 0)` the endowment
allocation is a Walrasian equilibrium. So the Leontief population shows that
zero prices are needed, not that free disposal is. -/
theorem leontief_allocation_exact :
    ∃ p, p ∈ priceSimplex (Fin 2) ∧ (charEconomyOn (volume.restrict (Icc (0 : ℝ) 1))
      (fun _ => leontief) leoChar_nonneg integrable_leoChar).IsWalrasianEquilibrium p
        (fun a => (leoChar a).2) := by
  refine ⟨![1, 0], ⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_two]⟩,
    ⟨integrable_leoChar, Eventually.of_forall leoChar_nonneg, rfl⟩,
    Eventually.of_forall fun a => ?_⟩
  change (leoChar a).2 ∈ demand (prefOf leontief) ![1, 0] (cost ![1, 0] (leoChar a).2)
  refine ⟨⟨leoChar_nonneg a, le_rfl⟩, fun y hy => ?_⟩
  have hc := hy.2
  simp only [cost, Fin.sum_univ_two, leoChar] at hc
  simp only [prefOf, leontief, leoChar]
  norm_num at hc ⊢
  exact Or.inl hc

/-- **Witness (zero prices are needed)**: the Leontief population has no
Walrasian equilibrium with strictly positive prices. -/
theorem leontief_allocation_no_positive :
    ¬ ∃ p x, PositivePrices p ∧ (charEconomyOn (volume.restrict (Icc (0 : ℝ) 1))
      (fun _ => leontief) leoChar_nonneg integrable_leoChar).IsWalrasianEquilibrium p x := by
  rintro ⟨p, x, hp, ⟨hxint, -, hxeq⟩, hd⟩
  have hxint' : Integrable x (volume.restrict (Icc (0 : ℝ) 1)) := hxint
  have hd' : ∀ᵐ a ∂(volume.restrict (Icc (0 : ℝ) 1)),
      x a ∈ demand (prefOf leontief) p (cost p (leoChar a).2) := hd
  have hxeq' : ∫ a, x a ∂(volume.restrict (Icc (0 : ℝ) 1)) =
      ∫ a, (leoChar a).2 ∂(volume.restrict (Icc (0 : ℝ) 1)) := hxeq
  have heq : ∫ a, x a 0 ∂(volume.restrict (Icc (0 : ℝ) 1)) =
      ∫ a, x a 1 ∂(volume.restrict (Icc (0 : ℝ) 1)) :=
    integral_congr_ae (hd'.mono fun a ha => leontief_demand_eq hp ha)
  have hcoord : ∀ i, ∫ a, x a i ∂(volume.restrict (Icc (0 : ℝ) 1)) =
      (![1, 2] : Fin 2 → ℝ) i := fun i => by
    rw [← integral_leoChar, ← eval_integral (fun j => hxint'.eval j),
      ← eval_integral (fun j => integrable_leoChar.eval j), hxeq']
  rw [hcoord 0, hcoord 1] at heq
  simp at heq

end DistExistence

end Econ
