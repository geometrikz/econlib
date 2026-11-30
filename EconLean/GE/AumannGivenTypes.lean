/-
# Aumann (1966), type-space case: equilibrium for any assignment of types

Aumann (1966) proves that every exchange economy with a nonatomic measure space
of traders has a competitive equilibrium, without convex preferences and with
only the mean endowment strictly positive. Earlier files construct an
equilibrium for *some* assignment of types to Aumann's traders `[0, 1]`
(`exists_typeEconomy_core_of_integral_pos`). Here the assignment `τ` is
**given**: any measurable `τ : [0, 1] → K`.

## Main results

* `exists_isWalrasianEquilibrium_typeEconomy`: for every measurable `τ` with
  strictly positive mean endowment `∫ ω (τ a) da ≫ 0`, the type economy has a
  Walrasian equilibrium with `p ≫ 0`.
* `typeEconomy_core`: hence its core is nonempty and equals the set of
  Walrasian allocations.
* Witness `idType_uTilt_endowSplit_core`: the identity assignment, so every
  trader has a different non-convex utility `x₀² + x₁² + a x₀` (on `[0,1]`
  `idType` is injective, `idType_injOn`), and no trader holds both goods.
  Since each type is held by a single trader of measure zero, the equilibrium
  cannot come from mixing demand within a type.

## Proof (purification)

1. Let `ν` be the distribution of `τ`, and `(p, ρ)` an equilibrium distribution
   (`exists_equilibriumDistribution_of_integral_pos`).
2. Disintegrate `ρ = ν ⊗ κ` and represent the kernel by a jointly measurable
   `g : K × [0,1] → ℝ^L` with `κ t = law of g t` (Mathlib's
   `Kernel.exists_measurable_map_eq_unitInterval`). For almost every draw `u`,
   `a ↦ g (τ a) u` is a demand selection, so its integral `v u` lies in the
   integral of the demand correspondence, which is **convex** by Lyapunov's
   theorem (`Lyapunov.convex_selectionIntegral`), with no convexity of demand.
3. The average of `v` over `u` is in that convex set
   (`Barycenter.integral_mem_of_ae_mem`, finite dimension, no closedness), and
   by Fubini and the disintegration it equals the mean endowment. A selection
   with that integral is a Walrasian allocation.

## Scope

Types range over a compact metric space with utilities jointly continuous in the
type and bundle, endowments continuous in the type, and strong monotonicity;
Aumann (1966) assumes only measurability in the trader and integrable (possibly
unbounded) endowments, and allows any atomless measure space of traders; here the
population is Lebesgue measure on `[0, 1]`. So this is the type-space special
case of Aumann's theorem.
-/
module

public import EconLean.GE.AggregateRealization
public import EconLean.Foundations.Measure.Barycenter
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

noncomputable section

namespace Econ

namespace DistExistence

open MeasureTheory Set Filter Continuum ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- **Aumann (1966), type-space special case, for a given type assignment.** Every measurable assignment
`τ` of (possibly non-convex) types to the traders in `[0, 1]`, with strictly
positive mean endowment, yields an economy with a Walrasian equilibrium at
prices `p ≫ 0`. -/
theorem exists_isWalrasianEquilibrium_typeEconomy [Nonempty ι] [DecidableEq ι] {K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) (hmono : ∀ t, StronglyMonotone (prefOf (U t)))
    {ω : K → ι → ℝ} (hω : Continuous ω) (hω0 : ∀ t, 0 ≤ ω t) {τ : ℝ → K} (hτ : Measurable τ)
    (hagg : ∀ i, 0 < ∫ a in Icc (0 : ℝ) 1, ω (τ a) i) :
    ∃ p x, PositivePrices p ∧ (typeEconomy U hω hω0 hτ).IsWalrasianEquilibrium p x := by
  classical
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hμ
  have hμprob : IsProbabilityMeasure μ := ⟨by simp [hμ]⟩
  set ν : Measure K := μ.map τ with hν
  have hνprob : IsProbabilityMeasure ν := inferInstance
  have hωi : ∀ i, Continuous fun t => ω t i := fun i => (continuous_apply i).comp hω
  have hagg' : ∀ i, 0 < ∫ t, ω t i ∂ν := fun i => by
    rw [hν, integral_map hτ.aemeasurable (hωi i).aestronglyMeasurable]; exact hagg i
  obtain ⟨p, ρ, hp, hρ, hm, hd, hi, he⟩ :=
    exists_equilibriumDistribution_of_integral_pos hU hmono hω hω0 ν hagg'
  have hKne : Nonempty K := ⟨τ 0⟩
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
  set G : ℝ → unitInterval → (ι → ℝ) := fun a u => g' (τ a) u with hGdef
  have hGm : Measurable (Function.uncurry G) :=
    hg'.comp ((hτ.comp measurable_fst).prodMk measurable_snd)
  have hGb : ∀ a u, ‖G a u‖ ≤ C := fun a u => hg'b _ _
  have hgoodpop : ∀ᵐ u ∂(volume : Measure unitInterval), ∀ᵐ a ∂μ, (τ a, g (τ a) u) ∈ D := by
    have h1 : ∀ᵐ a ∂μ, ∀ᵐ u ∂(volume : Measure unitInterval), (τ a, g (τ a) u) ∈ D :=
      ae_of_ae_map hτ.aemeasurable hgood
    have hset : MeasurableSet {x : ℝ × unitInterval | (τ x.1, g (τ x.1) x.2) ∈ D} :=
      ((hτ.comp measurable_fst).prodMk (hg.comp ((hτ.comp measurable_fst).prodMk
        measurable_snd))) hDm
    exact (Measure.ae_ae_comm hset).1 h1
  -- each draw `u` gives a selection; their integrals form a convex set (Lyapunov)
  set F : ℝ → Set (ι → ℝ) := fun a => demand (prefOf (U (τ a))) p (cost p (ω (τ a))) with hF
  set S := Lyapunov.selectionIntegral μ F with hS
  have hSc : Convex ℝ S := Lyapunov.convex_selectionIntegral Lyapunov.nonatomic_volume_Icc F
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
    simpa [hμ] using this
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

/-- **Type-space special case of Aumann (1964, 1966), for any type assignment.** For every
measurable assignment `τ` of types to the traders in `[0, 1]` with positive mean
endowment, a Walrasian equilibrium exists, the core is nonempty, and the core is
the set of Walrasian allocations. -/
theorem typeEconomy_core [Nonempty ι] [DecidableEq ι] {K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) (hmono : ∀ t, StronglyMonotone (prefOf (U t)))
    {ω : K → ι → ℝ} (hω : Continuous ω) (hω0 : ∀ t, 0 ≤ ω t) {τ : ℝ → K} (hτ : Measurable τ)
    (hagg : ∀ i, 0 < ∫ a in Icc (0 : ℝ) 1, ω (τ a) i) :
    (∃ x, (typeEconomy U hω hω0 hτ).InCore x) ∧
      ∀ x, (typeEconomy U hω hω0 hτ).InCore x ↔ ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧
        (typeEconomy U hω hω0 hτ).IsWalrasianEquilibrium p x := by
  obtain ⟨p, x, -, hx⟩ := exists_isWalrasianEquilibrium_typeEconomy hU hmono hω hω0 hτ hagg
  refine ⟨⟨x, hx.inCore⟩, inCore_iff_typeEconomy_of_integral_pos hU hmono hω hω0 hτ rfl
    fun i => ?_⟩
  have := integral_map (μ := volume.restrict (Icc (0 : ℝ) 1)) hτ.aemeasurable
    (f := fun t => ω t i) ((continuous_apply i).comp hω).aestronglyMeasurable
  rw [this]
  exact hagg i

/-- The **identity type assignment** `a ↦ a` on `[0, 1]`: every trader has her
own type, so no two traders share preferences. -/
def idType (a : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one a

theorem measurable_idType : Measurable idType :=
  (continuous_projIcc (h := zero_le_one) (a := (0 : ℝ)) (b := 1)).measurable

theorem idType_injOn : InjOn idType (Icc 0 1) := fun a ha b hb h => by
  have := congrArg Subtype.val h
  simpa [idType, Set.projIcc_of_mem _ ha, Set.projIcc_of_mem _ hb] using this

theorem map_idType : (volume.restrict (Icc (0 : ℝ) 1)).map idType =
    (volume : Measure unitInterval) := by
  rw [← unitInterval.measurePreserving_coe.map_eq,
    Measure.map_map measurable_idType measurable_subtype_coe]
  convert Measure.map_id
  funext s
  simp [idType, Set.projIcc_val]

/-- **Witness.** Trader `a ∈ [0, 1]` has her own non-convex utility
`x₀² + x₁² + a x₀` and endowment `endowSplit a` (no trader holds both goods). An
equilibrium exists, although each type is held by a single trader of measure
zero, so demand cannot be mixed within a type. -/
theorem idType_uTilt_endowSplit_core :
    (∃ p x, PositivePrices p ∧ (typeEconomy uTilt continuous_endowSplit endowSplit_nonneg
        measurable_idType).IsWalrasianEquilibrium p x) ∧
      (∃ x, (typeEconomy uTilt continuous_endowSplit endowSplit_nonneg
        measurable_idType).InCore x) ∧
      ∀ x, (typeEconomy uTilt continuous_endowSplit endowSplit_nonneg
        measurable_idType).InCore x ↔ ∃ p : Fin 2 → ℝ, (∀ i, 0 < p i) ∧
          (typeEconomy uTilt continuous_endowSplit endowSplit_nonneg
            measurable_idType).IsWalrasianEquilibrium p x := by
  have hagg : ∀ i, 0 < ∫ a in Icc (0 : ℝ) 1, endowSplit (idType a) i := fun i => by
    have := integral_map (μ := volume.restrict (Icc (0 : ℝ) 1)) measurable_idType.aemeasurable
      (f := fun t => endowSplit t i)
      ((continuous_apply i).comp continuous_endowSplit).aestronglyMeasurable
    rw [map_idType] at this
    rw [← this]
    exact integral_endowSplit_pos i
  exact ⟨exists_isWalrasianEquilibrium_typeEconomy continuous_uTilt stronglyMonotone_uTilt
    continuous_endowSplit endowSplit_nonneg measurable_idType hagg,
    typeEconomy_core continuous_uTilt stronglyMonotone_uTilt continuous_endowSplit
      endowSplit_nonneg measurable_idType hagg⟩

end DistExistence

end Econ
