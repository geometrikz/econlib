/-
# Realizing equilibrium distributions on Aumann's population of traders

`GE/DistributionalExistence.lean` proves that a distribution `ν` of trader
types (compact metric type space, possibly non-convex preferences) has an
**equilibrium distribution** `ρ` on types × bundles. Hildenbrand (1974, ch. 2)
observes that a distributional economy can be represented by an economy with a
nonatomic measure space of named traders, and an equilibrium distribution by an
individual allocation. This file carries that out on **Aumann's population**:
traders are the points of `[0, 1]` with Lebesgue measure.

## Main results

* `typeEconomy U hω hω0 hτ`: the continuum economy on `[0, 1]` in which trader
  `a` has type `τ a`, utility `U (τ a)` and endowment `ω (τ a)`.
* `exists_realization`: an equilibrium distribution `(p, ρ)` is the joint law
  of a measurable type assignment and allocation `(τ, x)` on `[0, 1]`, and
  `(p, x)` is a Walrasian equilibrium of the type economy.
* `exists_typeEconomy_isWalrasianEquilibrium`: hence there is a measurable type
  assignment `τ : [0,1] → K` with type distribution exactly `ν`, and a
  Walrasian equilibrium `(p, x)` of `typeEconomy` with `p ≫ 0`.
* `inCore_iff_typeEconomy`: Aumann's core equivalence holds in every
  `typeEconomy` (nonatomic population, measurable strict preference, positive
  mean endowment).
* `exists_typeEconomy_core`: combining the two, the core is nonempty and equals
  the set of Walrasian allocations (the equivalence itself holds for every `τ`,
  `inCore_iff_typeEconomy`; only nonemptiness uses the constructed `τ`).
* Witness `uTilt_exists_typeEconomy_core`: the continuum of pairwise distinct
  non-convex types `x₀² + x₁² + t x₀`, `t ∈ [0,1]`.

## Proof

Mathlib's randomization lemma (`Measure.exists_measurable_map_eq`, Kallenberg
Lemma 4.22) gives a measurable `f : [0,1] → K × ℝ^ι` pushing Lebesgue measure to
the equilibrium distribution `ρ` (the target is standard Borel). Trader `a` gets
type `(f a).1` and bundle `(f a).2`. Push-forward transports the marginal, the
almost-everywhere demand condition and the mean.

## Scope

The type assignment `τ` is constructed, not given. Aumann's (1966) theorem for
an *arbitrary* nonatomic population with a given measurable assignment of
non-convex preferences needs a purification step (Lyapunov / measurable
selection, turning the mixed demand of each type into a pure allocation) and is
not formalized. The hypotheses are those of `exists_equilibriumDistribution`,
stronger than Aumann's (every endowment `≫ 0` rather than the mean, strong
monotonicity of every type, utilities jointly continuous in the type).
-/
module

public import EconLean.GE.DistributionalExistence
public import EconLean.GE.AumannCore
public import Mathlib.Probability.Kernel.Representation

@[expose] public section

noncomputable section

namespace Econ

namespace DistExistence

open MeasureTheory Set Filter Continuum

variable {ι : Type*} [Fintype ι]

/-- The economy with **Aumann's population** `[0, 1]` (Lebesgue measure): trader
`a` has type `τ a`, utility `U (τ a)` and endowment `ω (τ a)`. -/
def typeEconomy {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [OpensMeasurableSpace K] (U : K → (ι → ℝ) → ℝ) {ω : K → ι → ℝ} (hω : Continuous ω)
    (hω0 : ∀ t, 0 ≤ ω t) {τ : ℝ → K} (hτ : Measurable τ) : ContinuumEconomy ℝ ι where
  μ := volume.restrict (Icc (0 : ℝ) 1)
  pref a := prefOf (U (τ a))
  endow a := ω (τ a)
  endow_nonneg a := hω0 (τ a)
  endow_integrable := by
    obtain ⟨C, hC⟩ := (isCompact_range hω).isBounded.exists_norm_le
    exact Integrable.of_bound (hω.measurable.comp hτ).aestronglyMeasurable C
      (Eventually.of_forall fun a => hC _ ⟨τ a, rfl⟩)

section TypeEconomy

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {U : K → (ι → ℝ) → ℝ} {ω : K → ι → ℝ} (hω : Continuous ω) (hω0 : ∀ t, 0 ≤ ω t)
  {τ : ℝ → K} (hτ : Measurable τ)

instance : IsFiniteMeasure (typeEconomy U hω hω0 hτ).μ := by
  unfold typeEconomy; infer_instance

/-- Aumann's population is **nonatomic**. -/
theorem nonatomic_typeEconomy : Lyapunov.Nonatomic (typeEconomy U hω hω0 hτ).μ :=
  Lyapunov.nonatomic_volume_Icc

include hτ in
/-- The strict preference of the type economy is a measurable relation. -/
theorem measurableSet_P_typeEconomy (hU : Continuous (Function.uncurry U)) :
    MeasurableSet {q : ℝ × (ι → ℝ) × (ι → ℝ) |
      P ((typeEconomy U hω hω0 hτ).pref q.1) q.2.1 q.2.2} := by
  have hm : ∀ j : ℝ × (ι → ℝ) × (ι → ℝ) → (ι → ℝ), Measurable j →
      Measurable fun q : ℝ × (ι → ℝ) × (ι → ℝ) => U (τ q.1) (j q) := fun j hj =>
    hU.measurable.comp ((hτ.comp measurable_fst).prodMk hj)
  have h1 := hm _ (measurable_fst.comp measurable_snd)
  have h2 := hm _ (measurable_snd.comp measurable_snd)
  exact (measurableSet_le h2 h1).inter (measurableSet_le h1 h2).compl

/-- With every endowment strictly positive, the **mean endowment is strictly
positive**. -/
theorem integral_endow_pos_typeEconomy (hωpos : ∀ t, PositivePrices (ω t)) (i : ι) :
    0 < (∫ a, (typeEconomy U hω (fun t i => (hωpos t i).le) hτ).endow a
      ∂(typeEconomy U hω (fun t i => (hωpos t i).le) hτ).μ) i := by
  set E := typeEconomy U hω (fun t i => (hωpos t i).le) hτ
  have hint : ∀ j, Integrable (fun a => E.endow a j) E.μ := fun j =>
    E.endow_integrable.eval j
  rw [eval_integral hint]
  have hpos : ∀ a, 0 < E.endow a i := fun a => hωpos (τ a) i
  rw [integral_pos_iff_support_of_nonneg (fun a => (hpos a).le) (hint i)]
  have hsupp : Function.support (fun a => E.endow a i) = univ :=
    eq_univ_of_forall fun a => (hpos a).ne'
  rw [hsupp]
  simp [E, typeEconomy]

/-- **Core equivalence** in the type economy (Aumann 1964): the core is the set of
Walrasian allocations. -/
theorem inCore_iff_typeEconomy [Nonempty ι] (hU : Continuous (Function.uncurry U))
    (hmono : ∀ t, StronglyMonotone (prefOf (U t))) (hωpos : ∀ t, PositivePrices (ω t))
    (x : ℝ → ι → ℝ) :
    (typeEconomy U hω (fun t i => (hωpos t i).le) hτ).InCore x ↔ ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧
      (typeEconomy U hω (fun t i => (hωpos t i).le) hτ).IsWalrasianEquilibrium p x := by
  have hUt : ∀ t, Continuous (U t) := fun t => hU.comp (Continuous.prodMk_right t)
  exact ContinuumEconomy.inCore_iff_of_continuousPref (nonatomic_typeEconomy _ _ hτ)
    (integral_endow_pos_typeEconomy hω hτ hωpos)
    (Eventually.of_forall fun a => (represents_prefOf _).rational)
    (Eventually.of_forall fun a => hmono (τ a))
    (Eventually.of_forall fun a => continuousPref_prefOf (hUt (τ a)))
    (measurableSet_P_typeEconomy hω _ hτ hU) x

end TypeEconomy

/-- **Realization of an equilibrium distribution** for nonnegative endowments. If `(p, ρ)` is an equilibrium distribution, there are a
measurable type assignment `τ` and a measurable allocation `x` on `[0, 1]` whose
joint law is exactly `ρ`, and `(p, x)` is a Walrasian equilibrium of the type
economy. -/
theorem exists_realization_of_nonneg [Nonempty ι] {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ} {ω : K → ι → ℝ}
    (hω : Continuous ω) (hω0 : ∀ t, 0 ≤ ω t) {p : ι → ℝ}
    (ρ : Measure (K × (ι → ℝ))) [IsProbabilityMeasure ρ]
    (hd : ∀ᵐ z ∂ρ, z.2 ∈ demand (prefOf (U z.1)) p (cost p (ω z.1)))
    (hi : Integrable (fun z : K × (ι → ℝ) => z.2) ρ)
    (he : ∫ z, z.2 ∂ρ = ∫ t, ω t ∂(ρ.map Prod.fst)) :
    ∃ (τ : ℝ → K) (hτ : Measurable τ) (x : ℝ → ι → ℝ), Measurable x ∧
      (volume.restrict (Icc (0 : ℝ) 1)).map (fun a => (τ a, x a)) = ρ ∧
      (typeEconomy U hω hω0 hτ).IsWalrasianEquilibrium p x := by
  have hKne : Nonempty K := by
    rcases isEmpty_or_nonempty K with h | h
    · have := measure_univ (μ := ρ)
      rw [Set.univ_eq_empty_iff.2 inferInstance, measure_empty] at this
      exact absurd this zero_ne_one
    · exact h
  obtain ⟨f, hf, hfmap⟩ := Measure.exists_measurable_map_eq ρ
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hμ
  set g : ℝ → K × (ι → ℝ) := fun a => f (Set.projIcc 0 1 zero_le_one a) with hgdef
  have hg : Measurable g := hf.comp continuous_projIcc.measurable
  have hgmap : μ.map g = ρ := by
    rw [hμ, ← unitInterval.measurePreserving_coe.map_eq, Measure.map_map hg measurable_subtype_coe]
    convert hfmap using 2
    funext s
    simp [hgdef, Set.projIcc_val]
  set τ : ℝ → K := fun a => (g a).1 with hτdef
  have hτ : Measurable τ := measurable_fst.comp hg
  have hτmap : μ.map τ = ρ.map Prod.fst := by
    rw [show τ = Prod.fst ∘ g from rfl, ← Measure.map_map measurable_fst hg, hgmap]
  refine ⟨τ, hτ, fun a => (g a).2, measurable_snd.comp hg, hgmap, ⟨?_, ?_, ?_⟩, ?_⟩
  · have := hi
    rw [← hgmap] at this
    exact (integrable_map_measure measurable_snd.aestronglyMeasurable hg.aemeasurable).1 this
  · have := ae_of_ae_map hg.aemeasurable (hgmap.symm ▸ hd)
    exact this.mono fun a ha => ha.1.1
  · change ∫ a, (g a).2 ∂μ = ∫ a, ω (τ a) ∂μ
    rw [← integral_map hg.aemeasurable measurable_snd.aestronglyMeasurable, hgmap, he, ← hτmap,
      integral_map hτ.aemeasurable hω.measurable.aestronglyMeasurable]
  · exact ae_of_ae_map hg.aemeasurable (hgmap.symm ▸ hd)

/-- **Realization of an equilibrium distribution** (Hildenbrand 1974, ch. 2, on
Aumann's population). If `(p, ρ)` is an equilibrium distribution, there are a
measurable type assignment `τ` and a measurable allocation `x` on `[0, 1]` whose
joint law is exactly `ρ`, and `(p, x)` is a Walrasian equilibrium of the type
economy. -/
theorem exists_realization [Nonempty ι] {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ} {ω : K → ι → ℝ}
    (hω : Continuous ω) (hωpos : ∀ t, PositivePrices (ω t)) {p : ι → ℝ}
    (ρ : Measure (K × (ι → ℝ))) [IsProbabilityMeasure ρ]
    (hd : ∀ᵐ z ∂ρ, z.2 ∈ demand (prefOf (U z.1)) p (cost p (ω z.1)))
    (hi : Integrable (fun z : K × (ι → ℝ) => z.2) ρ)
    (he : ∫ z, z.2 ∂ρ = ∫ t, ω t ∂(ρ.map Prod.fst)) :
    ∃ (τ : ℝ → K) (hτ : Measurable τ) (x : ℝ → ι → ℝ), Measurable x ∧
      (volume.restrict (Icc (0 : ℝ) 1)).map (fun a => (τ a, x a)) = ρ ∧
      (typeEconomy U hω (fun t i => (hωpos t i).le) hτ).IsWalrasianEquilibrium p x :=
  exists_realization_of_nonneg hω (fun t i => (hωpos t i).le) ρ hd hi he

/-- **Existence on Aumann's population.** Every distribution `ν` of types is the
type distribution of a measurable assignment `τ : [0,1] → K`, and the resulting
economy has a Walrasian equilibrium. -/
theorem exists_typeEconomy_isWalrasianEquilibrium [Nonempty ι] [DecidableEq ι] {K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) (hmono : ∀ t, StronglyMonotone (prefOf (U t)))
    {ω : K → ι → ℝ} (hω : Continuous ω) (hωpos : ∀ t, PositivePrices (ω t))
    (ν : Measure K) [IsProbabilityMeasure ν] :
    ∃ (τ : ℝ → K) (hτ : Measurable τ), (volume.restrict (Icc (0 : ℝ) 1)).map τ = ν ∧
      ∃ p x, PositivePrices p ∧
        (typeEconomy U hω (fun t i => (hωpos t i).le) hτ).IsWalrasianEquilibrium p x := by
  obtain ⟨p, ρ, hp, hρ, hm, hd, hi, he⟩ :=
    exists_equilibriumDistribution hU hmono hω hωpos ν
  obtain ⟨τ, hτ, x, hx, hmap, heq⟩ := exists_realization hω hωpos ρ hd hi (hm ▸ he)
  refine ⟨τ, hτ, ?_, p, x, hp, heq⟩
  rw [← hm, ← hmap, Measure.map_map measurable_fst (hτ.prodMk hx)]
  rfl

/-- **Hildenbrand's realization with Aumann's core equivalence.** Every
distribution `ν` of (possibly non-convex) types on a compact metric space is the
type distribution of an economy on Aumann's nonatomic population `[0, 1]` whose
core is nonempty and coincides with the set of Walrasian allocations. -/
theorem exists_typeEconomy_core [Nonempty ι] [DecidableEq ι] {K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) (hmono : ∀ t, StronglyMonotone (prefOf (U t)))
    {ω : K → ι → ℝ} (hω : Continuous ω) (hωpos : ∀ t, PositivePrices (ω t))
    (ν : Measure K) [IsProbabilityMeasure ν] :
    ∃ (τ : ℝ → K) (hτ : Measurable τ), (volume.restrict (Icc (0 : ℝ) 1)).map τ = ν ∧
      (∃ x, (typeEconomy U hω (fun t i => (hωpos t i).le) hτ).InCore x) ∧
      ∀ x, (typeEconomy U hω (fun t i => (hωpos t i).le) hτ).InCore x ↔
        ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧
          (typeEconomy U hω (fun t i => (hωpos t i).le) hτ).IsWalrasianEquilibrium p x := by
  obtain ⟨τ, hτ, hmap, p, x, -, hx⟩ :=
    exists_typeEconomy_isWalrasianEquilibrium hU hmono hω hωpos ν
  exact ⟨τ, hτ, hmap, ⟨x, hx.inCore⟩, inCore_iff_typeEconomy hω hτ hU hmono hωpos⟩

open Continuum.ContinuumEconomy in
/-- **Witness.** Types `t ∈ [0,1]` uniformly distributed, utility
`x₀² + x₁² + t x₀` (pairwise distinct non-convex preferences), endowment `(1,1)`:
on Aumann's population a Walrasian equilibrium exists, the core is nonempty, and
core equals Walrasian allocations. -/
theorem uTilt_exists_typeEconomy_core :
    ∃ (τ : ℝ → unitInterval) (hτ : Measurable τ),
      (volume.restrict (Icc (0 : ℝ) 1)).map τ = (volume : Measure unitInterval) ∧
      (∃ x, (typeEconomy uTilt (ω := fun _ => one2) continuous_const
        (fun _ _ => zero_le_one) hτ).InCore x) ∧
      ∀ x, (typeEconomy uTilt (ω := fun _ => one2) continuous_const
        (fun _ _ => zero_le_one) hτ).InCore x ↔ ∃ p : Fin 2 → ℝ, (∀ i, 0 < p i) ∧
          (typeEconomy uTilt (ω := fun _ => one2) continuous_const
            (fun _ _ => zero_le_one) hτ).IsWalrasianEquilibrium p x :=
  exists_typeEconomy_core continuous_uTilt stronglyMonotone_uTilt continuous_const
    (fun _ _ => by simp [one2]) volume

end DistExistence

end Econ
