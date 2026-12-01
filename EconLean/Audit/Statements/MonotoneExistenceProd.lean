/-
# Frozen statements: Hopenhayn–Prescott on `ℝ × Z`

Headline statements of `Macro/DP/MonotoneExistenceProd.lean`, copied verbatim
after the context-isolated adversarial review (record in
`Audit/REVIEW-monotone-existence-prod.md`). Each statement is closed by the
library theorem. The definition pins guarantee only that the frozen statements
unfold to the same terms as the library's; `IsMonotoneKernel`, `iterComp`
and `clamp01` are pinned in earlier frozen files.
-/
module

public import EconLean.Macro.DP.MonotoneExistenceProd

@[expose] public section

namespace Econ.Audit

open MeasureTheory ProbabilityTheory Set Filter Topology Econ
open scoped ENNReal

/-- Pins the definitions. -/
theorem frozen_mexp_defs {Z : Type*} [MeasurableSpace Z] (μ : Measure (ℝ × Z)) (z : Z)
    (U : Set (ℝ × Z)) (x : ℝ × Fin 2) (w : Fin 2) :
    slice μ z = (μ.restrict (univ ×ˢ {z})).map Prod.fst ∧
    sliceSet U z = {a | (a, z) ∈ U} ∧
    lowProb w = (if w = 0 then 3 / 4 else 1 / 4) ∧
    loNext x = (clamp01 x.1 / 2, 0) ∧ hiNext x = ((clamp01 x.1 + 1) / 2, 1) ∧
    incomeWealth x = ENNReal.ofReal (lowProb x.2) • Measure.dirac (loNext x) +
      ENNReal.ofReal (1 - lowProb x.2) • Measure.dirac (hiNext x) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem frozen_mexp_abs_finite_upperSet_le {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ b, |μ.real (Ioi b) - ν.real (Ioi b)| ≤ ε)
    (huniv : |μ.real univ - ν.real univ| ≤ ε) {U : Set ℝ}
    (hU : IsUpperSet U) : |μ.real U - ν.real U| ≤ ε :=
  Econ.abs_finite_upperSet_le hε h huniv hU

theorem frozen_mexp_exists_limit_finite {ρ : ℕ → Measure ℝ} [∀ n, IsFiniteMeasure (ρ n)] {r : ℕ → ℝ}
    (hr0 : Tendsto r atTop (𝓝 0))
    (hcau : ∀ n k x, |(ρ n).real (Iic x) - (ρ (n + k)).real (Iic x)| ≤ r n)
    (hcauU : ∀ n k, |(ρ n).real univ - (ρ (n + k)).real univ| ≤ r n) :
    ∃ ρ' : Measure ℝ, IsFiniteMeasure ρ' ∧
      (∀ n x, |(ρ n).real (Iic x) - ρ'.real (Iic x)| ≤ r n) ∧
      ∀ n, |(ρ n).real univ - ρ'.real univ| ≤ r n :=
  Econ.exists_limit_finite hr0 hcau hcauU

section Product

variable {Z : Type*} [MeasurableSpace Z]

theorem frozen_mexp_slice_bounds [LinearOrder Z] [MeasurableSingletonClass Z] [Finite Z]
    {μ ν : Measure (ℝ × Z)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {D : ℝ}
    (hD : ∀ U, IsUpperSet U → MeasurableSet U → |μ.real U - ν.real U| ≤ D) (z : Z) (x : ℝ) :
    |(slice μ z).real (Iic x) - (slice ν z).real (Iic x)| ≤ 2 * D ∧
      |(slice μ z).real univ - (slice ν z).real univ| ≤ 2 * D :=
  Econ.slice_bounds hD z x

variable [Fintype Z] [LinearOrder Z] [MeasurableSingletonClass Z]

theorem frozen_mexp_exists_invariant_prod {κ : Kernel (ℝ × Z) (ℝ × Z)} [IsMarkovKernel κ]
    (hmono : IsMonotoneKernel κ) {N : ℕ} (hN : 0 < N) {c : ℝ × Z} {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ x, δ ≤ ((κ ^ N) x).real (Iic c)) (hup : ∀ x, δ ≤ ((κ ^ N) x).real (Ici c)) :
    ∃ π : Measure (ℝ × Z), IsProbabilityMeasure π ∧ Kernel.Invariant κ π :=
  Econ.exists_invariant_prod hmono hN hδ hlow hup

theorem frozen_mexp_hopenhayn_prescott_prod {κ : Kernel (ℝ × Z) (ℝ × Z)} [IsMarkovKernel κ]
    (hmono : IsMonotoneKernel κ) {N : ℕ} (hN : 0 < N) {c : ℝ × Z} {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ x, δ ≤ ((κ ^ N) x).real (Iic c)) (hup : ∀ x, δ ≤ ((κ ^ N) x).real (Ici c)) :
    ∃ π : Measure (ℝ × Z), (IsProbabilityMeasure π ∧ Kernel.Invariant κ π) ∧
      (∀ π' : Measure (ℝ × Z), IsProbabilityMeasure π' → Kernel.Invariant κ π' → π' = π) ∧
      ∀ (μ : Measure (ℝ × Z)), IsProbabilityMeasure μ → ∀ n U, IsUpperSet U → MeasurableSet U →
        |(iterComp κ μ n).real U - π.real U| ≤ (1 - δ) ^ (n / N) :=
  Econ.hopenhayn_prescott_prod hmono hN hδ hlow hup

end Product

theorem frozen_mexp_incomeWealth_monotone : IsMonotoneKernel incomeWealth :=
  Econ.incomeWealth_monotone

theorem frozen_mexp_incomeWealth_split (x : ℝ × Fin 2) :
    1 / 4 ≤ ((incomeWealth ^ 1) x).real (Iic (1 / 2, 0)) ∧
      1 / 4 ≤ ((incomeWealth ^ 1) x).real (Ici (1 / 2, 0)) :=
  Econ.incomeWealth_split x

theorem frozen_mexp_incomeWealth_stationary :
    ∃ π : Measure (ℝ × Fin 2), (IsProbabilityMeasure π ∧ Kernel.Invariant incomeWealth π) ∧
      (∀ π', IsProbabilityMeasure π' → Kernel.Invariant incomeWealth π' → π' = π) ∧
      ∀ (μ : Measure (ℝ × Fin 2)), IsProbabilityMeasure μ → ∀ n U, IsUpperSet U →
        MeasurableSet U → |(iterComp incomeWealth μ n).real U - π.real U| ≤ (3 / 4) ^ n :=
  Econ.incomeWealth_stationary

end Econ.Audit
