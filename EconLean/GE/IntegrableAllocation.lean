/-
# Aumann (1966) with unbounded integrable endowments

`GE/AumannPopulation.lean` proves Aumann's existence and core-equivalence
theorems on any finite nonatomic population, but with endowments continuous in
a compact type, hence bounded. Here the endowment becomes a free part of the
trader's characteristic: trader `a` has a preference type `(c a).1` in a
Polish (complete separable metric) space `K` and an arbitrary nonnegative endowment `(c a).2`,
required only to be integrable. Endowments may be unbounded.

## Main results

* `charEconomyOn μ U hc0 hint`: the continuum economy on `(Ω, μ)` in which
  trader `a` has utility `U (c a).1` and endowment `(c a).2`.
* `exists_isWalrasianEquilibrium_charEconomyOn`: for every finite nonatomic
  `μ`, measurable `c`, integrable endowments with `∫ e dμ ≫ 0`, a Walrasian
  equilibrium with `p ≫ 0` exists (no convexity).
* `charEconomyOn_core`: the core is nonempty and equals the set of Walrasian
  allocations.
* Witness `uTilt_logEndowC_core`: traders `[0,1]`, non-convex types `uTilt a`,
  endowment `-log a` of both goods (unbounded, `not_ae_le_logCharC`).

## Proof

Push the population forward to the law `ν` of characteristics and take an
equilibrium distribution (`exists_equilibriumDistribution_of_polish`).
Purify it as in `AumannPopulation`: disintegrate, represent the kernel on
`[0,1]`, and average the resulting selections with Lyapunov's convexity and the
barycenter lemma. Bundles demanded by trader `a` are bounded by
`p · e(a) / minᵢ pᵢ`, an integrable function of `a`, which replaces the uniform
bound of the bounded case.

## Scope

Preferences are still given by a Polish family of jointly continuous utilities
(monotone with the free-good property, or strongly monotone); Aumann (1966) allows any measurable assignment of
monotone continuous preference relations.
-/
module

public import EconLean.GE.PolishTypes
public import EconLean.GE.AumannPopulation

@[expose] public section

noncomputable section

namespace Econ

namespace DistExistence

open MeasureTheory Set Filter Continuum ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- The economy on `(Ω, μ)` in which trader `a` has characteristic `c a`:
utility `U (c a).1` and endowment `(c a).2`. -/
def charEconomyOn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {K : Type*}
    (U : K → (ι → ℝ) → ℝ) {c : Ω → K × (ι → ℝ)} (hc0 : ∀ a, 0 ≤ (c a).2)
    (hint : Integrable (fun a => (c a).2) μ) : ContinuumEconomy Ω ι where
  μ := μ
  pref a := prefOf (U (c a).1)
  endow a := (c a).2
  endow_nonneg := hc0
  endow_integrable := hint

/-- Existence on a nonatomic **probability** space of traders with integrable
endowments, for monotone types with the free-good property. -/
theorem exists_isWalrasianEquilibrium_charEconomyOn_prob [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {K : Type*}
    [MetricSpace K] [SecondCountableTopology K] [CompleteSpace K] [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) (hmono : ∀ t, MonotonePref (prefOf (U t)))
    (hfree : ∀ t, FreeGoodImproves (U t))
    {c : Ω → K × (ι → ℝ)} (hc : Measurable c) (hc0 : ∀ a, 0 ≤ (c a).2)
    (hint : Integrable (fun a => (c a).2) μ) (hagg : ∀ i, 0 < ∫ a, (c a).2 i ∂μ) :
    ∃ p x, PositivePrices p ∧ (charEconomyOn μ U hc0 hint).IsWalrasianEquilibrium p x := by
  classical
  set ν : Measure (K × (ι → ℝ)) := μ.map c with hν
  have hνprob : IsProbabilityMeasure ν := inferInstance
  have hsnd : Continuous fun t : K × (ι → ℝ) => t.2 := continuous_snd
  have hν0 : ∀ᵐ t ∂ν, 0 ≤ t.2 :=
    (ae_map_iff hc.aemeasurable (isClosed_le continuous_const hsnd).measurableSet).2
      (Eventually.of_forall hc0)
  have hνint : Integrable (fun t : K × (ι → ℝ) => t.2) ν :=
    (integrable_map_measure hsnd.aestronglyMeasurable hc.aemeasurable).2 hint
  have hagg' : ∀ i, 0 < ∫ t, t.2 i ∂ν := fun i => by
    have := integral_map (μ := μ) hc.aemeasurable (f := fun t : K × (ι → ℝ) => t.2 i)
      ((continuous_apply i).comp hsnd).aestronglyMeasurable
    rw [hν, this]; exact hagg i
  obtain ⟨p, ρ, hp, hρ, hm, hd, hi, he⟩ :=
    exists_equilibriumDistribution_of_polish hU hmono hfree ν hν0 hνint hagg'
  -- the demand graph at `p` is closed
  set D : Set ((K × (ι → ℝ)) × (ι → ℝ)) :=
    {z | z.2 ∈ demand (prefOf (U z.1.1)) p (cost p (posEndow z.1.2))} with hD
  have hDc : IsClosed D := by
    have h1 := isClosed_demand_graph_of_nonneg (K := K × (ι → ℝ)) (U := fun t => U t.1)
      (hU.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      (ω := fun t => posEndow t.2) (continuous_posEndow.comp continuous_snd)
      (fun t => posEndow_nonneg _) (P := {p}) isClosed_singleton
      (fun q hq => by rw [hq]; exact hp)
    have h2 := h1.preimage (continuous_const.prodMk (continuous_fst.prodMk continuous_snd) :
      Continuous fun z : (K × (ι → ℝ)) × (ι → ℝ) => (p, z.1, z.2))
    have hDeq : D = (fun z : (K × (ι → ℝ)) × (ι → ℝ) => (p, z.1, z.2)) ⁻¹'
        {z : (ι → ℝ) × (K × (ι → ℝ)) × (ι → ℝ) | z.1 ∈ ({p} : Set (ι → ℝ)) ∧
          z.2.2 ∈ demand (prefOf (U z.2.1.1)) z.1 (cost z.1 (posEndow z.2.1.2))} := by
      ext z
      simp only [hD, mem_preimage, mem_ofPred_eq, mem_singleton_iff, true_and]
    rw [hDeq]; exact h2
  have hDm : MeasurableSet D := hDc.measurableSet
  have hd0 : ∀ᵐ z ∂ρ, z ∈ D := by
    have h0 : ∀ᵐ z ∂ρ, 0 ≤ z.1.2 :=
      ae_of_ae_map measurable_fst.aemeasurable (by rw [hm]; exact hν0)
    filter_upwards [hd, h0] with z hz hz0
    show z.2 ∈ demand (prefOf (U z.1.1)) p (cost p (posEndow z.1.2))
    rw [posEndow_of_nonneg hz0]; exact hz
  -- demanded bundles are bounded by an integrable function of the endowment
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min p
  set b : K × (ι → ℝ) → ℝ := fun t => cost p (posEndow t.2) / p i₀ with hbdef
  have hbc : Continuous b := by
    simp only [hbdef, cost]
    exact (continuous_finsetSum _ fun j _ => continuous_const.mul
      ((continuous_apply j).comp (continuous_posEndow.comp continuous_snd))).div_const _
  have hb0 : ∀ t, 0 ≤ b t := fun t => div_nonneg (Finset.sum_nonneg fun j _ =>
    mul_nonneg (hp j).le (posEndow_nonneg t.2 j)) (hp i₀).le
  have hbound : ∀ z ∈ D, ‖z.2‖ ≤ b z.1 := by
    intro z hz
    refine (pi_norm_le_iff_of_nonneg (hb0 z.1)).2 fun j => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hz.1.1 j)]
    have h1 : p j * z.2 j ≤ cost p z.2 :=
      Finset.single_le_sum (f := fun m => p m * z.2 m)
        (fun m _ => mul_nonneg (hp m).le (hz.1.1 m)) (Finset.mem_univ j)
    have h3 : p i₀ * z.2 j ≤ p j * z.2 j := mul_le_mul_of_nonneg_right (hi₀ j) (hz.1.1 j)
    rw [hbdef, le_div_iff₀ (hp i₀)]
    linarith [hz.1.2]
  have hbint : Integrable (fun a => b (c a)) μ := by
    have : (fun a => b (c a)) = fun a => (∑ j, p j * (c a).2 j) / p i₀ := funext fun a => by
      simp only [hbdef, cost, posEndow_of_nonneg (hc0 a)]
    rw [this]
    exact (integrable_finsetSum _ fun j _ => (hint.eval j).const_mul (p j)).div_const _
  -- disintegrate the equilibrium distribution and represent the kernel on `[0, 1]`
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
  have hg'b : ∀ t u, ‖g' t u‖ ≤ b t := by
    intro t u
    by_cases h : (t, g t u) ∈ D
    · rw [hg'D t u h]; exact hbound _ h
    · simp only [hg'def, h, ite_false, norm_zero]; exact hb0 t
  -- almost every kernel draw is a demand pair
  have hgood : ∀ᵐ t ∂ν, ∀ᵐ u ∂(volume : Measure unitInterval), (t, g t u) ∈ D := by
    have hd' : ∀ᵐ z ∂(ν ⊗ₘ ρ.condKernel), z ∈ D := by rw [hdis]; exact hd0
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
  -- transport to the given population
  set G : Ω → unitInterval → (ι → ℝ) := fun a u => g' (c a) u with hGdef
  have hGm : Measurable (Function.uncurry G) := by
    have : Function.uncurry G = Function.uncurry g' ∘ fun z : Ω × unitInterval => (c z.1, z.2) := rfl
    rw [this]; exact hg'.comp ((hc.comp measurable_fst).prodMk measurable_snd)
  have hGb : ∀ a u, ‖G a u‖ ≤ b (c a) := fun a u => hg'b _ _
  have hgoodpop : ∀ᵐ u ∂(volume : Measure unitInterval), ∀ᵐ a ∂μ, (c a, g (c a) u) ∈ D := by
    have h1 : ∀ᵐ a ∂μ, ∀ᵐ u ∂(volume : Measure unitInterval), (c a, g (c a) u) ∈ D :=
      ae_of_ae_map hc.aemeasurable hgood
    have hset : MeasurableSet {x : Ω × unitInterval | (c x.1, g (c x.1) x.2) ∈ D} :=
      ((hc.comp measurable_fst).prodMk (hg.comp ((hc.comp measurable_fst).prodMk
        measurable_snd))) hDm
    exact (Measure.ae_ae_comm hset).1 h1
  -- each draw `u` gives a selection; their integrals form a convex set (Lyapunov)
  set F : Ω → Set (ι → ℝ) := fun a => demand (prefOf (U (c a).1)) p (cost p (c a).2) with hF
  set S := Lyapunov.selectionIntegral μ F with hS
  have hSc : Convex ℝ S := Lyapunov.convex_selectionIntegral hμ F
  have hGint : ∀ u, Integrable (fun a => G a u) μ := fun u =>
    hbint.mono' (hGm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun a => hGb a u)
  set v : unitInterval → ι → ℝ := fun u => ∫ a, G a u ∂μ with hvdef
  have hvS : ∀ᵐ u ∂(volume : Measure unitInterval), v u ∈ S := by
    filter_upwards [hgoodpop] with u hu
    refine ⟨fun a => G a u, hGint u, hu.mono fun a ha => ?_, rfl⟩
    show g' (c a) u ∈ F a
    rw [hg'D _ _ ha]
    have h2 : g (c a) u ∈ demand (prefOf (U (c a).1)) p (cost p (posEndow (c a).2)) := ha
    rw [posEndow_of_nonneg (hc0 a)] at h2
    exact h2
  have hvint : Integrable v (volume : Measure unitInterval) := by
    refine Integrable.of_bound (hGm.stronglyMeasurable.integral_prod_left).aestronglyMeasurable
      (∫ a, b (c a) ∂μ) (Eventually.of_forall fun u => ?_)
    exact norm_integral_le_of_norm_le hbint (Eventually.of_forall fun a => hGb a u)
  obtain ⟨x, hxint, hxF, hxeq⟩ := Barycenter.integral_mem_of_ae_mem hSc hvint hvS
  -- the integral of the draws is the mean endowment
  have hGprod : Integrable (Function.uncurry G) (μ.prod (volume : Measure unitInterval)) := by
    have hB : Integrable (fun z : Ω × unitInterval => b (c z.1) * 1)
        (μ.prod (volume : Measure unitInterval)) :=
      hbint.mul_prod (integrable_const (1 : ℝ))
    exact hB.mono' hGm.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [mul_one]; exact hGb z.1 z.2)
  have hval : ∫ u, v u ∂(volume : Measure unitInterval) = ∫ a, (c a).2 ∂μ := by
    have h1 : ∫ u, v u ∂(volume : Measure unitInterval) =
        ∫ a, ∫ u, G a u ∂(volume : Measure unitInterval) ∂μ :=
      (integral_integral_swap hGprod).symm
    have h2 : ∫ a, ∫ u, G a u ∂(volume : Measure unitInterval) ∂μ =
        ∫ t, ∫ u, g' t u ∂(volume : Measure unitInterval) ∂ν := by
      rw [hν, integral_map hc.aemeasurable
        (hg'.stronglyMeasurable.integral_prod_right).aestronglyMeasurable]
    have h3 := integral_map (μ := μ) hc.aemeasurable (f := fun t : K × (ι → ℝ) => t.2)
      hsnd.aestronglyMeasurable
    rw [h1, h2, ← hmeanρ, he, hν, h3]
  refine ⟨p, x, hp, ⟨hxint, hxF.mono fun a ha => ha.1.1, ?_⟩, hxF⟩
  change ∫ a, x a ∂μ = ∫ a, (c a).2 ∂μ
  rw [← hxeq, hval]

/-- **Aumann (1966) with unbounded integrable endowments and monotone
preferences**: preferences come from a Polish family `K` of jointly
continuous utilities, each monotone with the free-good property (strongly
monotone or Cobb–Douglas-type); Aumann's `∫ e dμ ≫ 0` is kept. For every finite
nonatomic measure space of traders and every measurable characteristic map `c`
with `(c a).2 ≥ 0` integrable (possibly unbounded) and `∫ e dμ ≫ 0`, a
Walrasian equilibrium at prices `p ≫ 0` exists. -/
theorem exists_isWalrasianEquilibrium_charEconomyOn_of_monotone [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {K : Type*}
    [MetricSpace K] [SecondCountableTopology K] [CompleteSpace K] [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) (hmono : ∀ t, MonotonePref (prefOf (U t)))
    (hfree : ∀ t, FreeGoodImproves (U t))
    {c : Ω → K × (ι → ℝ)} (hc : Measurable c) (hc0 : ∀ a, 0 ≤ (c a).2)
    (hint : Integrable (fun a => (c a).2) μ) (hagg : ∀ i, 0 < ∫ a, (c a).2 i ∂μ) :
    ∃ p x, PositivePrices p ∧ (charEconomyOn μ U hc0 hint).IsWalrasianEquilibrium p x := by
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
  have hagg' : ∀ i, 0 < ∫ a, (c a).2 i ∂μ' := fun i => by
    rw [hμ', integral_smul_measure, smul_eq_mul]
    exact mul_pos hr (hagg i)
  have hae : ∀ {P : Ω → Prop}, (∀ᵐ a ∂μ', P a) → ∀ᵐ a ∂μ, P a := fun h => by
    rw [ae_iff] at h ⊢
    simpa [hμ', hcinv0] using h
  obtain ⟨p, x, hp, ⟨hxint, hx0, hxeq⟩, hxd⟩ :=
    exists_isWalrasianEquilibrium_charEconomyOn_prob hμ'na hU hmono hfree hc hc0 hint' hagg'
  refine ⟨p, x, hp, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (integrable_smul_measure hcinv0 hcinvtop).1 hxint
  · exact hae hx0
  · change ∫ a, x a ∂μ' = ∫ a, (c a).2 ∂μ' at hxeq
    change ∫ a, x a ∂μ = ∫ a, (c a).2 ∂μ
    rw [hμ', integral_smul_measure, integral_smul_measure] at hxeq
    exact smul_right_injective _ hr.ne' hxeq
  · exact hae hxd

/-- **Aumann (1966) with unbounded integrable endowments**, special case:
preferences come from a Polish family `K` of jointly continuous,
strongly monotone utilities (Aumann allows any measurable assignment of
continuous monotone preferences); Aumann's `∫ e dμ ≫ 0` is kept. For every finite nonatomic measure space
of traders `(Ω, μ)`, every measurable characteristic map `c` assigning trader
`a` a type `(c a).1 ∈ K` (continuous, strongly monotone, possibly non-convex
utility) and an endowment `(c a).2 ≥ 0`, integrable and possibly unbounded,
with `∫ e dμ ≫ 0`, a Walrasian equilibrium at prices `p ≫ 0` exists. -/
theorem exists_isWalrasianEquilibrium_charEconomyOn [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {K : Type*}
    [MetricSpace K] [SecondCountableTopology K] [CompleteSpace K] [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) (hmono : ∀ t, StronglyMonotone (prefOf (U t)))
    {c : Ω → K × (ι → ℝ)} (hc : Measurable c) (hc0 : ∀ a, 0 ≤ (c a).2)
    (hint : Integrable (fun a => (c a).2) μ) (hagg : ∀ i, 0 < ∫ a, (c a).2 i ∂μ) :
    ∃ p x, PositivePrices p ∧ (charEconomyOn μ U hc0 hint).IsWalrasianEquilibrium p x :=
  exists_isWalrasianEquilibrium_charEconomyOn_of_monotone hμ hU
    (fun t => (hmono t).monotonePref)
    (fun t => freeGoodImproves_of_stronglyMonotone (hU.comp (Continuous.prodMk_right t)) (hmono t))
    hc hc0 hint hagg

/-- **Aumann's core equivalence and nonempty core with unbounded integrable
endowments** (Aumann 1964, 1966), special case: preferences from a Polish
family of jointly continuous, strongly monotone utilities, and
`∫ e dμ ≫ 0`. -/
theorem charEconomyOn_core [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {K : Type*}
    [MetricSpace K] [SecondCountableTopology K] [CompleteSpace K] [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) (hmono : ∀ t, StronglyMonotone (prefOf (U t)))
    {c : Ω → K × (ι → ℝ)} (hc : Measurable c) (hc0 : ∀ a, 0 ≤ (c a).2)
    (hint : Integrable (fun a => (c a).2) μ) (hagg : ∀ i, 0 < ∫ a, (c a).2 i ∂μ) :
    (∃ x, (charEconomyOn μ U hc0 hint).InCore x) ∧
      ∀ x, (charEconomyOn μ U hc0 hint).InCore x ↔ ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧
        (charEconomyOn μ U hc0 hint).IsWalrasianEquilibrium p x := by
  set E := charEconomyOn μ U hc0 hint with hE
  obtain ⟨p, x, -, hx⟩ :=
    exists_isWalrasianEquilibrium_charEconomyOn hμ hU hmono hc hc0 hint hagg
  refine ⟨⟨x, hx.inCore⟩, fun y => ?_⟩
  have hfin : IsFiniteMeasure E.μ := ‹IsFiniteMeasure μ›
  have hUt : ∀ t, Continuous (U t) := fun t => hU.comp (Continuous.prodMk_right t)
  have he : ∀ i, 0 < (∫ a, E.endow a ∂E.μ) i := by
    intro i
    rw [eval_integral (fun j => E.endow_integrable.eval j)]
    exact hagg i
  have hR : MeasurableSet {q : Ω × (ι → ℝ) × (ι → ℝ) | P (E.pref q.1) q.2.1 q.2.2} := by
    have hm : ∀ j : Ω × (ι → ℝ) × (ι → ℝ) → (ι → ℝ), Measurable j →
        Measurable fun q : Ω × (ι → ℝ) × (ι → ℝ) => U (c q.1).1 (j q) := fun j hj =>
      hU.measurable.comp (((measurable_fst.comp hc).comp measurable_fst).prodMk hj)
    have h1 := hm _ (measurable_fst.comp measurable_snd)
    have h2 := hm _ (measurable_snd.comp measurable_snd)
    exact (measurableSet_le h2 h1).inter (measurableSet_le h1 h2).compl
  exact ContinuumEconomy.inCore_iff_of_continuousPref hμ he
    (Eventually.of_forall fun a => (represents_prefOf _).rational)
    (Eventually.of_forall fun a => hmono (c a).1)
    (Eventually.of_forall fun a => continuousPref_prefOf (hUt (c a).1)) hR y

/-! ### Witness: exponentially distributed endowments on Aumann's population -/

/-- Trader `a`'s endowment: `-log a` of both goods (with `a` clamped to `[0,1]`,
so the endowment is nonnegative everywhere). -/
def logEndowC (a : ℝ) : Fin 2 → ℝ := fun _ => -Real.log (idType a : ℝ)

/-- Trader `a` has type `a` (utility `uTilt a`) and endowment `logEndowC a`. -/
def logCharC (a : ℝ) : unitInterval × (Fin 2 → ℝ) := (idType a, logEndowC a)

theorem measurable_logCharC : Measurable logCharC :=
  measurable_idType.prodMk (measurable_pi_iff.2 fun _ =>
    (Real.measurable_log.comp (measurable_subtype_coe.comp measurable_idType)).neg)

theorem logCharC_nonneg (a : ℝ) : 0 ≤ (logCharC a).2 := fun _ =>
  neg_nonneg.2 (Real.log_nonpos (idType a).2.1 (idType a).2.2)

theorem logEndowC_of_mem {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (i : Fin 2) :
    (logCharC a).2 i = -Real.log a := by
  simp only [logCharC, logEndowC, idType, Set.projIcc_of_mem _ ha]

theorem integrable_logCharC :
    Integrable (fun a => (logCharC a).2) (volume.restrict (Icc (0 : ℝ) 1)) :=
  integrable_pi_iff.2 fun i => integrableOn_neg_log.congr_fun
    (fun _ ha => (logEndowC_of_mem ha i).symm) measurableSet_Icc

theorem integral_logCharC (i : Fin 2) :
    ∫ a in Icc (0 : ℝ) 1, (logCharC a).2 i = 1 := by
  rw [setIntegral_congr_fun measurableSet_Icc fun a ha => logEndowC_of_mem ha i,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_neg, integral_log]
  simp

/-- **The witness endowments are unbounded** on the population `[0,1]`. -/
theorem not_ae_le_logCharC (B : ℝ) :
    ¬ ∀ᵐ a ∂(volume.restrict (Icc (0 : ℝ) 1)), (logCharC a).2 0 ≤ B := by
  intro h
  set c : ℝ := Real.exp (-(|B| + 1)) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c ≤ 1 := by rw [hc, Real.exp_le_one_iff]; linarith [abs_nonneg B]
  have hIoo : Ioo 0 c ⊆ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hc1)
  have hsub : Ioo 0 c ⊆ {a | ¬ (logCharC a).2 0 ≤ B} := by
    intro a ha
    simp only [mem_ofPred_eq, not_le]
    rw [logEndowC_of_mem (hIoo ha)]
    have : Real.log a < -(|B| + 1) := by
      rw [← Real.log_exp (-(|B| + 1)), ← hc]
      exact Real.log_lt_log ha.1 ha.2
    linarith [le_abs_self B]
  have hnull := measure_mono_null hsub
    (measure_eq_zero_iff_ae_notMem.2 (h.mono fun a ha hn => hn ha))
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 hIoo, Real.volume_Ioo] at hnull
  simp only [sub_zero, ENNReal.ofReal_eq_zero] at hnull
  linarith

/-- **Witness**: Aumann's population `[0,1]`; trader `a` has the non-convex
utility `uTilt a` and `-log a` of both goods (unbounded, mean `1`). A
Walrasian equilibrium exists, the core is nonempty, and the core equals the set
of Walrasian allocations. -/
theorem uTilt_logEndowC_core :
    (∃ x, (charEconomyOn (volume.restrict (Icc (0 : ℝ) 1)) uTilt logCharC_nonneg
        integrable_logCharC).InCore x) ∧
      ∀ x, (charEconomyOn (volume.restrict (Icc (0 : ℝ) 1)) uTilt logCharC_nonneg
        integrable_logCharC).InCore x ↔ ∃ p : Fin 2 → ℝ, (∀ i, 0 < p i) ∧
          (charEconomyOn (volume.restrict (Icc (0 : ℝ) 1)) uTilt logCharC_nonneg
            integrable_logCharC).IsWalrasianEquilibrium p x :=
  charEconomyOn_core Lyapunov.nonatomic_volume_Icc continuous_uTilt stronglyMonotone_uTilt
    measurable_logCharC logCharC_nonneg integrable_logCharC fun i => by
      rw [integral_logCharC]; exact one_pos

end DistExistence

end Econ
