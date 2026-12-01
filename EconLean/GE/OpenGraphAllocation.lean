/-
# Equilibrium allocations with non-transitive preferences on a nonatomic population

`GE.OpenGraphDistribution` gives an equilibrium *distribution* for a compact
metric family of open-graph (possibly non-transitive, incomplete) preferences.
This file derives the individualistic (Aumann / Khan–Vohra style) statement: on
any finite nonatomic measure space of traders `(Ω, μ)` with a measurable type map
`c : Ω → K`, there are prices in the simplex and an integrable allocation in which
almost every trader's bundle is affordable, exhausts the budget and has no
strictly better affordable bundle; total consumption is at most total
endowment, and every good in excess supply is free.

## Main results

* `exists_equilibriumAllocation_openGraph_prob` (probability space of traders)
  and `exists_equilibriumAllocation_openGraph` (any finite nonatomic measure).
* Witness `cycQ_allocation_exists`: traders `a ∈ [0, 1]` (Lebesgue measure),
  trader `a` of type `a` with the cyclic preference `cycQ a` (pairwise distinct,
  none representable by a utility) and endowment `(1 + a, 2 - a)`.

## Proof

Push the population forward to a type distribution `ν = c₊μ` and take an
equilibrium distribution `ρ`. Disintegrate `ρ` and represent its kernel by a map
`g` on `[0, 1]`; for almost every draw `u`, `a ↦ g (c a) u` is an integrable
selection of the strict-budget-maximal bundles (closed, hence measurable,
graph). The integrals of such selections form a convex set (Lyapunov, the only
place nonatomicity is used), so it contains their average `∫ x dρ`; that
selection is the allocation. Strict-budget maximality at positive wealth is
full maximality, and budgets bind by monotonicity.

## Scope

A special case of the Aumann–Schmeidler / Khan–Vohra (1984) existence theorem,
strictly weaker than it: we assume convex upper sections (here Lyapunov only
matches the mean, it does not convexify demand; for non-transitive preferences
convexity cannot be dropped, see `GE.OpenGraphNonconvex`, while for ordered
preferences nonatomicity makes it unnecessary), a compact metric type space with a preference graph jointly open in
the type (rather than measurable dependence on the agent), and endowments
`ω ≫ 0` for every agent, continuous in the type (rather than integrable with
`∫ ω ≫ 0`). Khan–Vohra's paper is about abstract economies, with competitive
equilibrium as an application. Clearing is with free disposal. If `μ = 0` the
conclusion holds trivially.
-/
module

public import EconLean.GE.OpenGraphDistribution
public import EconLean.GE.QuasiAllocation

@[expose] public section

noncomputable section

namespace Econ

namespace OpenGraph

open MeasureTheory Set Filter Continuum ProbabilityTheory TopologicalSpace

variable {ι : Type*} [Fintype ι]

/-- **Equilibrium allocations with non-transitive preferences** on a nonatomic
probability space of traders. -/
theorem exists_equilibriumAllocation_openGraph_prob [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {Q : K → (ι → ℝ) → (ι → ℝ) → Prop}
    (hQ : IsOpen {w : K × (ι → ℝ) × (ι → ℝ) | Q w.1 w.2.2 w.2.1})
    (hconv : ∀ t x, Convex ℝ {y | Q t y x}) (hirr : ∀ t x, ¬ Q t x x)
    (hmono : ∀ t x y, 0 ≤ x → (∀ i, x i < y i) → Q t y x)
    {ω : K → ι → ℝ} (hω : Continuous ω) (hωpos : ∀ t i, 0 < ω t i)
    {c : Ω → K} (hc : Measurable c) :
    ∃ p ∈ priceSimplex ι, ∃ x : Ω → ι → ℝ, Integrable x μ ∧
      (∀ᵐ a ∂μ, x a ∈ budgetSet p (cost p (ω (c a))) ∧
        ∀ y ∈ budgetSet p (cost p (ω (c a))), ¬ Q (c a) y (x a)) ∧
      (∀ᵐ a ∂μ, cost p (x a) = cost p (ω (c a))) ∧
      (∀ i, ∫ a, x a i ∂μ ≤ ∫ a, ω (c a) i ∂μ) ∧
      ∀ i, p i * (∫ a, ω (c a) i ∂μ - ∫ a, x a i ∂μ) = 0 := by
  classical
  set ν : Measure K := μ.map c with hν
  have : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have hecoord : ∀ i, ∫ t, ω t i ∂ν = ∫ a, ω (c a) i ∂μ := fun i => by
    rw [hν, integral_map hc.aemeasurable (f := fun t => ω t i)
      ((continuous_apply i).comp hω).aestronglyMeasurable]
  obtain ⟨p, ρ, hp, hρ, hm, hmax, -, hi, hle, hfd⟩ :=
    exists_equilibriumDistribution_openGraph hQ hconv hirr hmono hω hωpos ν
  -- the strict-budget maximality graph at `p`
  set D : Set (K × (ι → ℝ)) := {z | z.2 ∈ sMax (Q z.1) p (cost p (ω z.1))} with hD
  have hDc : IsClosed D :=
    (isClosed_sMax_graph hQ hω).preimage (continuous_const.prodMk continuous_id :
      Continuous fun z : K × (ι → ℝ) => (p, z))
  have hDm : MeasurableSet D := hDc.measurableSet
  have hq : ∀ᵐ z ∂ρ, z ∈ D := hmax.mono fun z hz =>
    ⟨hz.1.1, hz.1.2, fun y hy hlt => hz.2 y ⟨hy, hlt.le⟩⟩
  have hsec : ∀ t x, IsOpen {y | Q t y x} := fun t x =>
    hQ.preimage (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  -- disintegrate and represent the kernel on `[0, 1]`
  have hdis : ν ⊗ₘ ρ.condKernel = ρ := by
    have := Measure.disintegrate ρ ρ.condKernel
    rwa [show ρ.fst = ν from hm] at this
  obtain ⟨g, hg, hgκ⟩ := Kernel.exists_measurable_map_eq_unitInterval ρ.condKernel
  have hgt : ∀ t, Measurable (g t) := fun t => hg.comp measurable_prodMk_left
  set g' : K → unitInterval → (ι → ℝ) :=
    fun t u => if (t, g t u) ∈ D then g t u else 0 with hg'def
  have hDpre : MeasurableSet {z : K × unitInterval | (z.1, g z.1 z.2) ∈ D} :=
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
    have hi' : Integrable (fun z : K × (ι → ℝ) => z.2) (ν ⊗ₘ ρ.condKernel) := by
      rw [hdis]; exact hi
    rw [← hdis, Measure.integral_compProd hi']
    exact integral_congr_ae (hkint.mono fun t ht => ht.symm)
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
  -- Lyapunov: the integrals of maximal selections form a convex set
  set F : Ω → Set (ι → ℝ) := fun a => sMax (Q (c a)) p (cost p (ω (c a))) with hF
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
  refine ⟨p, hp, x, hxint, hxF.mono fun a ha => ⟨⟨ha.1, ha.2.1⟩,
    not_pref_of_mem_sMax (hsec (c a)) hp.1
      (cost_pos_of_mem_priceSimplex hp (hωpos (c a))) ha⟩,
    hxF.mono fun a ha => cost_eq_of_mem_sMax (hmono (c a)) hp ha, fun i => ?_, fun i => ?_⟩
  · rw [hxcoord, ← hecoord]; exact hle i
  · rw [hxcoord, ← hecoord]; exact hfd i

/-- **Equilibrium allocations without transitive or complete preferences on a
nonatomic population** (individualistic form; a special case of the
Aumann–Schmeidler / Khan–Vohra existence theorem under convexity, compact-type
and continuity assumptions; see the module Scope). If `μ = 0` it is trivial. Let `(Ω, μ)` be a finite nonatomic
measure space of traders and `c : Ω → K` a measurable type map into a compact
metric space. Type `t` has a strict preference `Q t` whose graph is open jointly
in `(t, x, y)`, with convex upper sections, irreflexive and monotone, and
endowment `ω t ≫ 0`, continuous in `t`. Then there are prices `p` in the simplex
and an integrable allocation `x` such that almost every trader's bundle is
affordable, exhausts the budget and has no strictly better affordable bundle,
`∫ x ≤ ∫ ω ∘ c`, and every good in excess supply has price zero. -/
theorem exists_equilibriumAllocation_openGraph [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {Q : K → (ι → ℝ) → (ι → ℝ) → Prop}
    (hQ : IsOpen {w : K × (ι → ℝ) × (ι → ℝ) | Q w.1 w.2.2 w.2.1})
    (hconv : ∀ t x, Convex ℝ {y | Q t y x}) (hirr : ∀ t x, ¬ Q t x x)
    (hmono : ∀ t x y, 0 ≤ x → (∀ i, x i < y i) → Q t y x)
    {ω : K → ι → ℝ} (hω : Continuous ω) (hωpos : ∀ t i, 0 < ω t i)
    {c : Ω → K} (hc : Measurable c) :
    ∃ p ∈ priceSimplex ι, ∃ x : Ω → ι → ℝ, Integrable x μ ∧
      (∀ᵐ a ∂μ, x a ∈ budgetSet p (cost p (ω (c a))) ∧
        ∀ y ∈ budgetSet p (cost p (ω (c a))), ¬ Q (c a) y (x a)) ∧
      (∀ᵐ a ∂μ, cost p (x a) = cost p (ω (c a))) ∧
      (∀ i, ∫ a, x a i ∂μ ≤ ∫ a, ω (c a) i ∂μ) ∧
      ∀ i, p i * (∫ a, ω (c a) i ∂μ - ∫ a, x a i ∂μ) = 0 := by
  classical
  by_cases hc0' : μ univ = 0
  · -- the null population: any prices in the simplex, the zero allocation
    have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.1 hc0'
    have hsimp : (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) ∈ priceSimplex ι :=
      ⟨fun i => inv_nonneg.2 (Nat.cast_nonneg _), by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)⟩
    refine ⟨_, hsimp, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hμ0]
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
  have hsc : ∀ f : Ω → ℝ, ∫ a, f a ∂μ' = ((μ univ)⁻¹).toReal * ∫ a, f a ∂μ := fun f => by
    rw [hμ', integral_smul_measure, smul_eq_mul]
  have hae : ∀ {P : Ω → Prop}, (∀ᵐ a ∂μ', P a) → ∀ᵐ a ∂μ, P a := fun h => by
    rw [ae_iff] at h ⊢
    simpa [hμ', hcinv0] using h
  obtain ⟨p, hp, x, hxint, hxmax, hxc, hxle, hxfd⟩ :=
    exists_equilibriumAllocation_openGraph_prob hμ'na hQ hconv hirr hmono hω hωpos hc
  refine ⟨p, hp, x, (integrable_smul_measure hcinv0 hcinvtop).1 hxint, hae hxmax, hae hxc,
    fun i => ?_, fun i => ?_⟩
  · have h := hxle i
    rw [hsc, hsc] at h
    exact le_of_mul_le_mul_left h hr
  · have h := hxfd i
    rw [hsc, hsc, ← mul_sub, mul_left_comm] at h
    exact (mul_eq_zero.1 h).resolve_left hr.ne'

/-! ### Witness: a continuum of traders with distinct cyclic preferences -/

/-- **Witness**: traders `a ∈ [0, 1]` with Lebesgue measure; trader `a` has the
cyclic preference `cycQ a` (pairwise distinct across traders, none representable
by a utility, `cycQ_injective`, `cycQ_no_utility`) and endowment `(1 + a, 2 - a)`.
An equilibrium allocation exists. -/
theorem cycQ_allocation_exists :
    ∃ p ∈ priceSimplex (Fin 2), ∃ x : ℝ → Fin 2 → ℝ,
      Integrable x (volume.restrict (Icc (0 : ℝ) 1)) ∧
      (∀ᵐ a ∂(volume.restrict (Icc (0 : ℝ) 1)),
        x a ∈ budgetSet p (cost p (cycOmega (DistExistence.idType a))) ∧
        ∀ y ∈ budgetSet p (cost p (cycOmega (DistExistence.idType a))),
          ¬ cycQ (DistExistence.idType a) y (x a)) ∧
      (∀ᵐ a ∂(volume.restrict (Icc (0 : ℝ) 1)),
        cost p (x a) = cost p (cycOmega (DistExistence.idType a))) ∧
      (∀ i, ∫ a, x a i ∂(volume.restrict (Icc (0 : ℝ) 1)) ≤
        ∫ a, cycOmega (DistExistence.idType a) i ∂(volume.restrict (Icc (0 : ℝ) 1))) ∧
      ∀ i, p i * (∫ a, cycOmega (DistExistence.idType a) i ∂(volume.restrict (Icc (0 : ℝ) 1)) -
        ∫ a, x a i ∂(volume.restrict (Icc (0 : ℝ) 1))) = 0 :=
  exists_equilibriumAllocation_openGraph Lyapunov.nonatomic_volume_Icc isOpen_cycQ convex_cycQ
    irrefl_cycQ mono_cycQ continuous_cycOmega cycOmega_pos DistExistence.measurable_idType

end OpenGraph

end Econ
