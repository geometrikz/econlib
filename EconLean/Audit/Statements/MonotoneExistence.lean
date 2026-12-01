/-
# Frozen statements: existence for monotone Markov processes (Hopenhayn–Prescott)

Headline statements of `Macro/DP/MonotoneExistence.lean`, copied verbatim
after the context-isolated adversarial review (record in
`Audit/REVIEW-monotone-existence.md`). Each statement is closed by the library
theorem, so this file stops compiling if a library statement is ever changed.
-/
module

public import EconLean.Macro.DP.MonotoneExistence

@[expose] public section

namespace Econ.Audit

open MeasureTheory ProbabilityTheory Set Filter Topology Econ
open scoped ENNReal

/-- Pins the clamp of the example. -/
theorem frozen_mex_clamp01_def (x : ℝ) : clamp01 x = max 0 (min 1 x) := rfl

/-- Pins the iterates and monotone kernels. -/
theorem frozen_mex_iterComp_def {X : Type*} [MeasurableSpace X] (K : Kernel X X)
    (μ : Measure X) (n : ℕ) :
    iterComp K μ 0 = μ ∧ iterComp K μ (n + 1) = K ∘ₘ iterComp K μ n := ⟨rfl, rfl⟩

theorem frozen_mex_isMonotoneKernel_def {X : Type*} [MeasurableSpace X] [Preorder X]
    (K : Kernel X X) : IsMonotoneKernel K ↔
      ∀ U, IsUpperSet U → MeasurableSet U → Monotone fun x => (K x).real U := Iff.rfl

section General

variable {X : Type*} [MeasurableSpace X] [Preorder X]

omit [Preorder X] in
theorem frozen_mex_iterComp_add (κ : Kernel X X) (μ : Measure X) (k : ℕ) :
    ∀ n, iterComp κ μ (k + n) = iterComp κ (iterComp κ μ k) n :=
  Econ.iterComp_add κ μ k

omit [Preorder X] in
theorem frozen_mex_iterComp_of_invariant {κ : Kernel X X} {π : Measure X} (hπ : Kernel.Invariant κ π) :
    ∀ n, iterComp κ π n = π :=
  Econ.iterComp_of_invariant hπ

theorem frozen_mex_upperDist_iterComp_le₂ {K : Kernel X X} [IsMarkovKernel K]
    (hK : IsMonotoneKernel K) {c : X} {δ : ℝ} (hδ1 : δ ≤ 1) (hIic : MeasurableSet (Iic c))
    (hlow : ∀ x, δ ≤ (K x).real (Iic c)) (hup : ∀ x, δ ≤ (K x).real (Ici c))
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∀ b : ℕ, ∀ U, IsUpperSet U → MeasurableSet U →
      |(iterComp K μ b).real U - (iterComp K ν b).real U| ≤ (1 - δ) ^ b :=
  Econ.upperDist_iterComp_le₂ hK hδ1 hIic hlow hup μ ν

theorem frozen_mex_monotone_contraction {κ : Kernel X X} [IsMarkovKernel κ]
    (hmono : IsMonotoneKernel κ) {N : ℕ} {c : X} {δ : ℝ} (hδ1 : δ ≤ 1)
    (hIic : MeasurableSet (Iic c))
    (hlow : ∀ x, δ ≤ ((κ ^ N) x).real (Iic c)) (hup : ∀ x, δ ≤ ((κ ^ N) x).real (Ici c))
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) {U : Set X}
    (hU : IsUpperSet U) (hUm : MeasurableSet U) :
    |(iterComp κ μ n).real U - (iterComp κ ν n).real U| ≤ (1 - δ) ^ (n / N) :=
  Econ.monotone_contraction hmono hδ1 hIic hlow hup μ ν n hU hUm

end General

theorem frozen_mex_upperSet_Ioi_sInf_subset_subset_Ici {U : Set ℝ} (hU : IsUpperSet U) (hne : U.Nonempty)
    (huniv : U ≠ univ) : Ioi (sInf U) ⊆ U ∧ U ⊆ Ici (sInf U) :=
  Econ.upperSet_Ioi_sInf_subset_subset_Ici hU hne huniv

theorem frozen_mex_abs_real_Ici_le {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ}
    (h : ∀ b, |μ.real (Ioi b) - ν.real (Ioi b)| ≤ ε) (a : ℝ) :
    |μ.real (Ici a) - ν.real (Ici a)| ≤ ε :=
  Econ.abs_real_Ici_le h a

theorem frozen_mex_abs_real_upperSet_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ b, |μ.real (Ioi b) - ν.real (Ioi b)| ≤ ε) {U : Set ℝ}
    (hU : IsUpperSet U) : |μ.real U - ν.real U| ≤ ε :=
  Econ.abs_real_upperSet_le hε h hU

theorem frozen_mex_real_Iic_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (x : ℝ) :
    μ.real (Iic x) = 1 - μ.real (Ioi x) :=
  Econ.real_Iic_eq x

theorem frozen_mex_eq_of_real_Ioi {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ b, μ.real (Ioi b) = ν.real (Ioi b)) : μ = ν :=
  Econ.eq_of_real_Ioi h

section Real

variable {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]

theorem frozen_mex_exists_invariant_of_monotone_mixing (hmono : IsMonotoneKernel κ) {N : ℕ} (hN : 0 < N)
    {c : ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ x, δ ≤ ((κ ^ N) x).real (Iic c)) (hup : ∀ x, δ ≤ ((κ ^ N) x).real (Ici c)) :
    ∃ π : Measure ℝ, IsProbabilityMeasure π ∧ Kernel.Invariant κ π :=
  Econ.exists_invariant_of_monotone_mixing hmono hN hδ hlow hup

theorem frozen_mex_hopenhayn_prescott (hmono : IsMonotoneKernel κ) {N : ℕ} (hN : 0 < N) {c : ℝ} {δ : ℝ}
    (hδ : 0 < δ)
    (hlow : ∀ x, δ ≤ ((κ ^ N) x).real (Iic c)) (hup : ∀ x, δ ≤ ((κ ^ N) x).real (Ici c)) :
    ∃ π : Measure ℝ, (IsProbabilityMeasure π ∧ Kernel.Invariant κ π) ∧
      (∀ π' : Measure ℝ, IsProbabilityMeasure π' → Kernel.Invariant κ π' → π' = π) ∧
      ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → ∀ n U, IsUpperSet U → MeasurableSet U →
        |(iterComp κ μ n).real U - π.real U| ≤ (1 - δ) ^ (n / N) :=
  Econ.hopenhayn_prescott hmono hN hδ hlow hup

theorem frozen_mex_monotone_clamp01 : Monotone clamp01 :=
  Econ.monotone_clamp01

theorem frozen_mex_measurable_clamp01 : Measurable clamp01 :=
  Econ.measurable_clamp01

theorem frozen_mex_clamp01_mem (x : ℝ) : 0 ≤ clamp01 x ∧ clamp01 x ≤ 1 :=
  Econ.clamp01_mem x

theorem frozen_mex_binaryShock_apply (x : ℝ) : binaryShock x = (2⁻¹ : ℝ≥0∞) •
    (Measure.dirac (clamp01 x / 2) + Measure.dirac ((clamp01 x + 1) / 2)) :=
  Econ.binaryShock_apply x

theorem frozen_mex_binaryShock_real (x : ℝ) {U : Set ℝ} (hU : MeasurableSet U) :
    (binaryShock x).real U =
      2⁻¹ * (U.indicator 1 (clamp01 x / 2) + U.indicator 1 ((clamp01 x + 1) / 2)) :=
  Econ.binaryShock_real x hU

theorem frozen_mex_binaryShock_monotone : IsMonotoneKernel binaryShock :=
  Econ.binaryShock_monotone

theorem frozen_mex_binaryShock_split (x : ℝ) :
    1 / 2 ≤ ((binaryShock ^ 1) x).real (Iic (1 / 2)) ∧
      1 / 2 ≤ ((binaryShock ^ 1) x).real (Ici (1 / 2)) :=
  Econ.binaryShock_split x

theorem frozen_mex_binaryShock_stationary :
    ∃ π : Measure ℝ, (IsProbabilityMeasure π ∧ Kernel.Invariant binaryShock π) ∧
      (∀ π' : Measure ℝ, IsProbabilityMeasure π' → Kernel.Invariant binaryShock π' → π' = π) ∧
      ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → ∀ n U, IsUpperSet U → MeasurableSet U →
        |(iterComp binaryShock μ n).real U - π.real U| ≤ (1 / 2) ^ n :=
  Econ.binaryShock_stationary

end Real

end Econ.Audit
