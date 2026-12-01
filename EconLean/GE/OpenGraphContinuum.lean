/-
# Measure-space economies with non-transitive preferences (finitely many types)

A measure space of traders `(Ω, μ)` (Aumann-style; `μ` may be nonatomic, but
nonatomicity is not assumed) whose strict preferences need not
be transitive or complete, in the case of finitely many types: a measurable map
`τ : Ω → κ` (`κ` finite) assigns each trader a type, every type has positive
mass, and type `k` has strict preference `Q k` (open graph, convex upper
sections, irreflexive, monotone) and endowment `e k ≫ 0`.

## Main results

* `integral_comp_type`: `∫ g (τ ω) dμ = ∑ₖ μ(τ⁻¹{k}) · g k`.
* `exists_equilibrium_openGraph_types`: there are prices `p` in the simplex and
  a measurable, integrable allocation `f : Ω → ℝⁿ` (constant on each type) such that every
  trader's bundle is affordable, exhausts the budget and admits no strictly
  better affordable bundle, `∫ f ≤ ∫ e`, and every good in excess supply is free.
* Witness `cycP_continuum_equilibrium`: traders on `[0, 2]` all holding the
  cyclic preference `cycP` (which has a strict-preference cycle and no utility
  representation), with endowments `(1, 2)` on `[0, 1]` and `(2, 1)` on `(1, 2]`
  (Lebesgue measure: a genuine nonatomic continuum; the types differ only in
  endowments).

## Proof

Apply the weighted finite-consumer theorem
`exists_equilibrium_openGraph_weighted` with weights `mₖ = μ(τ⁻¹{k}) > 0`, and
give every trader of type `k` the bundle of type `k`; integrals over `Ω` reduce
to weighted sums by `integral_comp_type`.

## Scope

This is the finite-type case only. Because preferences have convex upper
sections, the finite-consumer theorem already applies, so nonatomicity of `μ`
is not used. The general continuum theorem with arbitrary measurable
non-ordered preferences (Schmeidler 1969; Khan–Vohra 1984 in the
non-ordered case) needs Lyapunov/Aumann-integral arguments and is not stated
here. Types with zero mass are excluded by hypothesis.
-/
module

public import EconLean.GE.OpenGraphExistence
public import EconLean.GE.IntegrableAllocation

@[expose] public section

namespace Econ

namespace OpenGraph

open MeasureTheory Set

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {κ : Type*} [Fintype κ]
  [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- Integrals of type-dependent functions are weighted sums over types. -/
theorem integral_comp_type (μ : Measure Ω) [IsFiniteMeasure μ] {τ : Ω → κ}
    (hτ : Measurable τ) (g : κ → ℝ) :
    ∫ ω, g (τ ω) ∂μ = ∑ k, μ.real (τ ⁻¹' {k}) * g k := by
  rw [← integral_map hτ.aemeasurable (measurable_of_finite g).aestronglyMeasurable,
    integral_fintype _]
  · simp [map_measureReal_apply hτ (measurableSet_singleton _)]
  · exact Integrable.of_finite

/-- **Equilibrium in an economy with a measure space of traders, finitely many
types and non-transitive, incomplete preferences** (no nonatomicity assumed). Let `τ : Ω → κ` be measurable, `μ`
finite with every type of positive mass, and let each type's strict preference
`Q k` have an open graph, convex upper sections, be irreflexive and monotone,
with endowment `e k ≫ 0`. Then there are prices `p` in the simplex and a
measurable, integrable allocation `f` (equal treatment of each type) such that every trader's bundle is affordable,
exhausts the budget and has no strictly better affordable bundle,
`∫ f ≤ ∫ e` coordinatewise, and every good in excess supply has price zero. -/
theorem exists_equilibrium_openGraph_types [Nonempty ι] [DecidableEq ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (τ : Ω → κ) (hτ : Measurable τ)
    (hpos : ∀ k, 0 < μ (τ ⁻¹' {k}))
    (Q : κ → (ι → ℝ) → (ι → ℝ) → Prop) (e : κ → ι → ℝ) (he : ∀ k i, 0 < e k i)
    (hopen : ∀ k, IsOpen {z : (ι → ℝ) × (ι → ℝ) | Q k z.2 z.1})
    (hconv : ∀ k x, Convex ℝ {y | Q k y x}) (hirr : ∀ k x, ¬ Q k x x)
    (hmono : ∀ k x y, 0 ≤ x → (∀ i, x i < y i) → Q k y x) :
    ∃ p ∈ priceSimplex ι, ∃ f : Ω → ι → ℝ, Measurable f ∧
      (∀ i, Integrable (fun ω => f ω i) μ) ∧
      (∀ ω, f ω ∈ budgetSet p (cost p (e (τ ω))) ∧
        ∀ y ∈ budgetSet p (cost p (e (τ ω))), ¬ Q (τ ω) y (f ω)) ∧
      (∀ ω, cost p (f ω) = cost p (e (τ ω))) ∧
      (∀ i, ∫ ω, f ω i ∂μ ≤ ∫ ω, e (τ ω) i ∂μ) ∧
      ∀ i, p i * (∫ ω, e (τ ω) i ∂μ - ∫ ω, f ω i ∂μ) = 0 := by
  have hm : ∀ k, 0 < μ.real (τ ⁻¹' {k}) := fun k =>
    ENNReal.toReal_pos (hpos k).ne' (measure_ne_top _ _)
  obtain ⟨p, hp, x, h1, h2, h3, h4⟩ := exists_equilibrium_openGraph_weighted Q
    (fun k => μ.real (τ ⁻¹' {k})) hm e he hopen hconv hirr hmono
  have hint : ∀ (g : κ → ι → ℝ) i, ∫ ω, g (τ ω) i ∂μ = ∑ k, μ.real (τ ⁻¹' {k}) * g k i :=
    fun g i => integral_comp_type μ hτ (fun k => g k i)
  refine ⟨p, hp, fun ω => x (τ ω), (measurable_of_finite x).comp hτ,
    fun i => (Integrable.of_finite (f := fun k => x k i) (μ := μ.map τ)).comp_measurable hτ,
    fun ω => h1 (τ ω), fun ω => h2 (τ ω), fun i => ?_, fun i => ?_⟩
  · rw [hint x i, hint e i]; exact h3 i
  · rw [hint x i, hint e i]; exact h4 i

/-! ### Witness: a continuum of traders with cyclic preferences -/

/-- Type map on `ℝ`: type `0` on `(-∞, 1]`, type `1` on `(1, ∞)`. -/
noncomputable def cycType (ω : ℝ) : Fin 2 := if 1 < ω then 1 else 0

theorem measurable_cycType : Measurable cycType :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem cycType_preimage_zero : cycType ⁻¹' {0} = Iic 1 := by
  ext ω; simp [cycType]

theorem cycType_preimage_one : cycType ⁻¹' {1} = Ioi 1 := by
  ext ω; simp [cycType]

/-- Endowments: `(1, 2)` for type `0`, `(2, 1)` for type `1`. -/
def cycEndow : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![2, 1]]

/-- **Witness**: Lebesgue measure on `[0, 2]`; traders in `[0, 1]` own `(1, 2)`,
traders in `(1, 2]` own `(2, 1)`, and all hold the cyclic preference `cycP`
(no utility representation, `cycP_no_utility`). An equilibrium exists. -/
theorem cycP_continuum_equilibrium :
    ∃ p ∈ priceSimplex (Fin 2), ∃ f : ℝ → Fin 2 → ℝ, Measurable f ∧
      (∀ i, Integrable (fun ω => f ω i) (volume.restrict (Icc 0 2))) ∧
      (∀ ω, f ω ∈ budgetSet p (cost p (cycEndow (cycType ω))) ∧
        ∀ y ∈ budgetSet p (cost p (cycEndow (cycType ω))), ¬ cycP y (f ω)) ∧
      (∀ ω, cost p (f ω) = cost p (cycEndow (cycType ω))) ∧
      (∀ i, ∫ ω, f ω i ∂(volume.restrict (Icc 0 2)) ≤
        ∫ ω, cycEndow (cycType ω) i ∂(volume.restrict (Icc 0 2))) ∧
      ∀ i, p i * (∫ ω, cycEndow (cycType ω) i ∂(volume.restrict (Icc 0 2)) -
        ∫ ω, f ω i ∂(volume.restrict (Icc 0 2))) = 0 := by
  refine exists_equilibrium_openGraph_types (volume.restrict (Icc (0 : ℝ) 2)) cycType
    measurable_cycType (fun k => ?_) (fun _ => cycP) cycEndow
    (fun k i => by fin_cases k <;> fin_cases i <;> simp [cycEndow])
    (fun _ => isOpen_cycP) (fun _ => convex_cycP) (fun _ => irrefl_cycP) (fun _ => mono_cycP)
  fin_cases k
  · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, cycType_preimage_zero,
      Measure.restrict_apply measurableSet_Iic,
      show Iic (1 : ℝ) ∩ Icc 0 2 = Icc 0 1 by
        ext ω; simp only [mem_inter_iff, mem_Iic, mem_Icc]; constructor <;> intro h
        · exact ⟨h.2.1, h.1⟩
        · exact ⟨h.2, h.1, by linarith [h.2]⟩,
      Real.volume_Icc]
    norm_num
  · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, cycType_preimage_one,
      Measure.restrict_apply measurableSet_Ioi,
      show Ioi (1 : ℝ) ∩ Icc 0 2 = Ioc 1 2 by
        ext ω; simp only [mem_inter_iff, mem_Ioi, mem_Ioc, mem_Icc]; constructor <;> intro h
        · exact ⟨h.1, h.2.2⟩
        · exact ⟨h.1, by linarith [h.1], h.2⟩,
      Real.volume_Ioc]
    norm_num

end OpenGraph

end Econ
