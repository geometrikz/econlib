/-
# Aumann's theorems with types in a Gδ subset of a Polish space

`GE.IntegrableAllocation` needs every type in the type space `K` to satisfy the
monotonicity hypotheses. For a space of preferences such as `C(ℝ^ι, ℝ)` this
fails: the hypotheses (strong monotonicity, say) hold only on a subset `S`. When
`S` is a Gδ subset of a Polish space it is itself Polish, so the theorems apply
with `K = S` (with a compatible complete metric).

## Main results

* `exists_isWalrasianEquilibrium_charEconomyOn_of_isGδ`: existence when every
  trader's type lies in a Gδ set `S` on which utilities are monotone with the
  free-good property.
* `charEconomyOn_core_of_isGδ`: existence, nonempty core and core equivalence
  when utilities on `S` are strongly monotone.
-/
module

public import EconLean.GE.IntegrableAllocation
public import Mathlib.Topology.MetricSpace.Polish

@[expose] public section

noncomputable section

namespace Econ

namespace DistExistence

open MeasureTheory Set Filter Continuum ProbabilityTheory TopologicalSpace

variable {ι : Type*} [Fintype ι]

/-- **Aumann (1966) on a Gδ set of types.** Types range over a Polish space `K`,
utilities `U` are jointly continuous, and on a Gδ set `S ⊆ K` every utility is
monotone with the free-good property. If every trader's type lies in `S`
(measurable characteristics, nonnegative integrable endowments, `∫ e ≫ 0`, finite
nonatomic population), a Walrasian equilibrium with `p ≫ 0` exists. -/
theorem exists_isWalrasianEquilibrium_charEconomyOn_of_isGδ [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {K : Type*}
    [TopologicalSpace K] [PolishSpace K] [MeasurableSpace K] [BorelSpace K]
    {S : Set K} (hS : IsGδ S) {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) (hmono : ∀ t ∈ S, MonotonePref (prefOf (U t)))
    (hfree : ∀ t ∈ S, FreeGoodImproves (U t))
    {c : Ω → K × (ι → ℝ)} (hc : Measurable c) (hcS : ∀ a, (c a).1 ∈ S)
    (hc0 : ∀ a, 0 ≤ (c a).2)
    (hint : Integrable (fun a => (c a).2) μ) (hagg : ∀ i, 0 < ∫ a, (c a).2 i ∂μ) :
    ∃ p x, PositivePrices p ∧ (charEconomyOn μ U hc0 hint).IsWalrasianEquilibrium p x := by
  have : PolishSpace S := hS.polishSpace
  let := upgradeIsCompletelyMetrizable S
  set c' : Ω → S × (ι → ℝ) := fun a => (⟨(c a).1, hcS a⟩, (c a).2) with hc'
  have hc'm : Measurable c' :=
    ((measurable_fst.comp hc).subtype_mk).prodMk (measurable_snd.comp hc)
  have hU' : Continuous (Function.uncurry fun t : S => U t) :=
    hU.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  exact exists_isWalrasianEquilibrium_charEconomyOn_of_monotone (K := S)
    (U := fun t => U t) (c := c') hμ hU' (fun t => hmono t t.2) (fun t => hfree t t.2) hc'm
    hc0 hint hagg

/-- **Aumann (1964, 1966) on a Gδ set of types**, strongly monotone case:
existence, nonempty core, and core = Walrasian allocations. -/
theorem charEconomyOn_core_of_isGδ [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {K : Type*}
    [TopologicalSpace K] [PolishSpace K] [MeasurableSpace K] [BorelSpace K]
    {S : Set K} (hS : IsGδ S) {U : K → (ι → ℝ) → ℝ}
    (hU : Continuous (Function.uncurry U)) (hmono : ∀ t ∈ S, StronglyMonotone (prefOf (U t)))
    {c : Ω → K × (ι → ℝ)} (hc : Measurable c) (hcS : ∀ a, (c a).1 ∈ S)
    (hc0 : ∀ a, 0 ≤ (c a).2)
    (hint : Integrable (fun a => (c a).2) μ) (hagg : ∀ i, 0 < ∫ a, (c a).2 i ∂μ) :
    (∃ p x, PositivePrices p ∧ (charEconomyOn μ U hc0 hint).IsWalrasianEquilibrium p x) ∧
      (∃ x, (charEconomyOn μ U hc0 hint).InCore x) ∧
      ∀ x, (charEconomyOn μ U hc0 hint).InCore x ↔ ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧
        (charEconomyOn μ U hc0 hint).IsWalrasianEquilibrium p x := by
  have : PolishSpace S := hS.polishSpace
  let := upgradeIsCompletelyMetrizable S
  set c' : Ω → S × (ι → ℝ) := fun a => (⟨(c a).1, hcS a⟩, (c a).2) with hc'
  have hc'm : Measurable c' :=
    ((measurable_fst.comp hc).subtype_mk).prodMk (measurable_snd.comp hc)
  have hU' : Continuous (Function.uncurry fun t : S => U t) :=
    hU.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨p, x, hp, hx⟩ := exists_isWalrasianEquilibrium_charEconomyOn (K := S)
    (U := fun t => U t) (c := c') hμ hU' (fun t => hmono t t.2) hc'm hc0 hint hagg
  exact ⟨⟨p, x, hp, hx⟩, charEconomyOn_core (K := S) (U := fun t => U t) (c := c') hμ hU'
    (fun t => hmono t t.2) hc'm hc0 hint hagg⟩

end DistExistence

end Econ
