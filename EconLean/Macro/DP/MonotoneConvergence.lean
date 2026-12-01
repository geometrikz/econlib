/-
# Convergence to the stationary distribution for monotone Markov processes

Hopenhayn–Prescott (1992, Theorem 2); Bhattacharya–Lee (1988);
Stokey–Lucas–Prescott ch. 12.4; Kamihigashi–Stachurski (2014). The version
here is the uniform-splitting one of Bhattacharya–Lee (Kamihigashi–Stachurski
use a weaker order-mixing condition with boundedness in probability, without
a rate).

`MonotoneMixing` proves that a monotone Markov kernel satisfying a splitting
condition has at most one invariant distribution. This file proves the other
half of the Hopenhayn–Prescott theorem: **from every initial distribution the
distribution of the state converges to the invariant one, at a geometric
rate**.

Convergence is in the **upper-set distance** `d(μ, ν) = sup_U |μ(U) - ν(U)|`
over measurable upper sets `U`, the natural metric for monotone processes
(it is the Kolmogorov distance between CDFs on the real line). Total-variation
convergence fails in general: in a savings problem the transition from a
point puts all its wealth mass on one point, so two different starting
points can have mutually singular distributions forever.

**One step** (`upperDist_comp_le`). If `K` is a monotone Markov kernel and
`x ↦ K(x, U)` takes values in an interval `[m, m + l]`, then
`|(Kμ)(U) - (Kν)(U)| ≤ l · d(μ, ν)` (layer cake, `abs_integral_sub_le_of_upper`).
For a general monotone kernel `l = 1` (non-expansion); under splitting at
`c` after `N` steps, `l = 1 - δ` for `K = κ^N` (contraction).

**Convergence** (`monotone_convergence`). If `κ` is a monotone Markov kernel
with the splitting condition (from every state, after `N` steps the state is
`≤ c` with probability at least `δ` and `≥ c` with probability at least `δ`),
and `π` is invariant, then for every initial distribution `μ`, every `n`,
and every measurable upper set `U`,
`|(μκⁿ)(U) - π(U)| ≤ (1 - δ)^⌊n/N⌋`.

**Integrals** (`monotone_convergence_integral`). For bounded measurable
increasing `f` with values in `[m, m + l]`,
`|∫ f d(μκⁿ) - ∫ f dπ| ≤ l (1 - δ)^⌊n/N⌋`, and `∫ f d(μκⁿ) → ∫ f dπ`
(`tendsto_integral_of_monotone_mixing`). In a savings problem this says that
aggregate wealth converges to its stationary level from any initial wealth
distribution.

**Scope.** Existence of the invariant distribution is assumed here (it comes
from compactness in `StationaryDist`); on `ℝ`, `MonotoneExistence` derives it
from the contraction via completeness of the upper-set metric. The rate is in
the upper-set distance, not total variation.
-/
module

public import EconLean.Macro.DP.MonotoneMixing

@[expose] public section

namespace Econ

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [Preorder X]

/-- **One step of a monotone kernel in the upper-set distance**: if
`|μ(U) - ν(U)| ≤ D` for every measurable upper set `U`, `K` is a monotone
Markov kernel, and `x ↦ K(x, U)` takes values in `[m, m + l]`, then
`|(Kμ)(U) - (Kν)(U)| ≤ l D`. -/
theorem upperDist_comp_le {K : Kernel X X} [IsMarkovKernel K] (hK : IsMonotoneKernel K)
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {D : ℝ}
    (hD : ∀ U, IsUpperSet U → MeasurableSet U → |μ.real U - ν.real U| ≤ D)
    {U : Set X} (hU : IsUpperSet U) (hUm : MeasurableSet U) {m l : ℝ} (hl : 0 ≤ l)
    (hlo : ∀ x, m ≤ (K x).real U) (hhi : ∀ x, (K x).real U ≤ m + l) :
    |(K ∘ₘ μ).real U - (K ∘ₘ ν).real U| ≤ l * D := by
  rw [comp_real_eq_integral K μ hUm, comp_real_eq_integral K ν hUm]
  exact abs_integral_sub_le_of_upper hD (hK U hU hUm) (measurable_real_kernel K hUm) hl hlo hhi

/-- **Splitting makes a monotone kernel a contraction in the upper-set
distance**: if `K` is a monotone Markov kernel and from every state `K` puts
probability at least `δ` on `Iic c` and at least `δ` on `Ici c`, then
`d(Kμ, Kν) ≤ (1 - δ) d(μ, ν)`. -/
theorem upperDist_comp_le_of_splitting {K : Kernel X X} [IsMarkovKernel K]
    (hK : IsMonotoneKernel K) {c : X} {δ : ℝ} (hδ1 : δ ≤ 1) (hIic : MeasurableSet (Iic c))
    (hlow : ∀ x, δ ≤ (K x).real (Iic c)) (hup : ∀ x, δ ≤ (K x).real (Ici c))
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {D : ℝ}
    (hD : ∀ U, IsUpperSet U → MeasurableSet U → |μ.real U - ν.real U| ≤ D)
    {U : Set X} (hU : IsUpperSet U) (hUm : MeasurableSet U) :
    |(K ∘ₘ μ).real U - (K ∘ₘ ν).real U| ≤ (1 - δ) * D := by
  by_cases hc : c ∈ U
  · have hge : ∀ x, δ ≤ (K x).real U := fun x =>
      (hup x).trans (measureReal_mono (fun y hy => hU hy hc) (measure_ne_top _ _))
    exact upperDist_comp_le hK hD hU hUm (by linarith) hge
      (fun x => by linarith [measureReal_le_one (μ := K x) (s := U)])
  · have hdisj : Disjoint U (Iic c) := disjoint_left.2 fun y hy hyc => hc (hU hyc hy)
    have hle : ∀ x, (K x).real U ≤ 0 + (1 - δ) := fun x => by
      have := measureReal_union (μ := K x) hdisj hIic
      have h1 : (K x).real (U ∪ Iic c) ≤ 1 := measureReal_le_one
      linarith [hlow x]
    exact upperDist_comp_le hK hD hU hUm (by linarith) (fun x => measureReal_nonneg) hle

/-- Iterating the contraction: under splitting for `K` itself, after `b`
steps the upper-set distance to an invariant `π` is at most `(1 - δ)^b`. -/
theorem upperDist_iterComp_le {K : Kernel X X} [IsMarkovKernel K]
    (hK : IsMonotoneKernel K) {c : X} {δ : ℝ} (hδ1 : δ ≤ 1) (hIic : MeasurableSet (Iic c))
    (hlow : ∀ x, δ ≤ (K x).real (Iic c)) (hup : ∀ x, δ ≤ (K x).real (Ici c))
    {π : Measure X} [IsProbabilityMeasure π] (hπ : Kernel.Invariant K π)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    ∀ b : ℕ, ∀ U, IsUpperSet U → MeasurableSet U →
      |(iterComp K μ b).real U - π.real U| ≤ (1 - δ) ^ b
  | 0 => fun U _ _ => by
    rw [pow_zero]
    show |μ.real U - π.real U| ≤ 1
    have h1 : μ.real U ≤ 1 := measureReal_le_one
    have h2 : π.real U ≤ 1 := measureReal_le_one
    have h3 : 0 ≤ μ.real U := measureReal_nonneg
    have h4 : 0 ≤ π.real U := measureReal_nonneg
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  | b + 1 => fun U hU hUm => by
    have := isProbabilityMeasure_iterComp K μ b
    have h := upperDist_comp_le_of_splitting hK hδ1 hIic hlow hup
      (upperDist_iterComp_le hK hδ1 hIic hlow hup hπ μ b) hU hUm (ν := π)
    rw [(hπ : K ∘ₘ π = π), ← pow_succ'] at h
    exact h

/-- **Convergence under monotone mixing**, the uniform-splitting form of
Hopenhayn–Prescott (1992, Theorem 2) due to Bhattacharya–Lee (1988)
(cf. Kamihigashi–Stachurski 2014 for weaker conditions without a rate):
Hopenhayn–Prescott work on a compact box, prove
existence, and get weak convergence; here the invariant `π` is assumed and the
rate is geometric in the upper-set distance. Let `κ` be a monotone Markov kernel on a preordered space
with the splitting condition at `c`: from every state, after `N` steps the
state is `≤ c` with probability at least `δ` and `≥ c` with probability at
least `δ`. If `π` is an invariant distribution, then from every initial
distribution `μ` the distribution after `n` periods is within
`(1 - δ)^⌊n/N⌋` of `π` on every measurable upper set. -/
theorem monotone_convergence {κ : Kernel X X} [IsMarkovKernel κ]
    (hmono : IsMonotoneKernel κ) {N : ℕ} {c : X} {δ : ℝ} (hIic : MeasurableSet (Iic c))
    (hlow : ∀ x, δ ≤ ((κ ^ N) x).real (Iic c)) (hup : ∀ x, δ ≤ ((κ ^ N) x).real (Ici c))
    {π : Measure X} [IsProbabilityMeasure π] (hπ : Kernel.Invariant κ π)
    (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) {U : Set X} (hU : IsUpperSet U)
    (hUm : MeasurableSet U) :
    |(iterComp κ μ n).real U - π.real U| ≤ (1 - δ) ^ (n / N) := by
  have := isMarkovKernel_pow κ N
  have := isProbabilityMeasure_iterComp κ μ (n % N)
  have hδ1 : δ ≤ 1 := by
    obtain ⟨x⟩ : Nonempty X := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := measure_univ (μ := π)
      rw [univ_eq_empty_iff.2 h, measure_empty] at this
      exact zero_ne_one this
    exact (hlow x).trans measureReal_le_one
  rw [← Nat.mod_add_div n N, iterComp_pow, Nat.mod_add_div n N]
  exact upperDist_iterComp_le (hmono.pow N) hδ1 hIic hlow hup (invariant_pow hπ N) _ _ U hU hUm

/-- **Convergence of integrals of increasing functions**: under the
hypotheses of `monotone_convergence`, for every measurable increasing `f`
with values in `[m, m + l]`, `|∫ f d(μκⁿ) - ∫ f dπ| ≤ l (1 - δ)^⌊n/N⌋`. -/
theorem monotone_convergence_integral {κ : Kernel X X} [IsMarkovKernel κ]
    (hmono : IsMonotoneKernel κ) {N : ℕ} {c : X} {δ : ℝ} (hIic : MeasurableSet (Iic c))
    (hlow : ∀ x, δ ≤ ((κ ^ N) x).real (Iic c)) (hup : ∀ x, δ ≤ ((κ ^ N) x).real (Ici c))
    {π : Measure X} [IsProbabilityMeasure π] (hπ : Kernel.Invariant κ π)
    (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) {f : X → ℝ} (hf : Monotone f)
    (hfm : Measurable f) {m l : ℝ} (hl : 0 ≤ l) (hlo : ∀ x, m ≤ f x)
    (hhi : ∀ x, f x ≤ m + l) :
    |∫ x, f x ∂(iterComp κ μ n) - ∫ x, f x ∂π| ≤ l * (1 - δ) ^ (n / N) := by
  have := isProbabilityMeasure_iterComp κ μ n
  exact abs_integral_sub_le_of_upper
    (fun U hU hUm => monotone_convergence hmono hIic hlow hup hπ μ n hU hUm) hf hfm hl hlo hhi

theorem tendsto_pow_div_of_splitting {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : Tendsto (fun n : ℕ => (1 - δ) ^ (n / N)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp
    (Nat.tendsto_div_const_atTop hN.ne')

/-- **Convergence on upper sets and for increasing functions** (`N > 0`,
`δ > 0`): for every measurable upper set `U`, `(μκⁿ)(U) → π(U)`, and for every
bounded measurable increasing `f`, `∫ f d(μκⁿ) → ∫ f dπ`. This is informative
only when the preorder has many upper sets (e.g. the componentwise order on
`(a, z)`, where they generate the σ-algebra); for the trivial preorder every
kernel qualifies and the statement says nothing. `N > 0` is kept for a simple
proof; with `N = 0` the hypotheses force all states to be equivalent. -/
theorem tendsto_of_monotone_mixing {κ : Kernel X X} [IsMarkovKernel κ]
    (hmono : IsMonotoneKernel κ) {N : ℕ} (hN : 0 < N) {c : X} {δ : ℝ} (hδ : 0 < δ)
    (hIic : MeasurableSet (Iic c))
    (hlow : ∀ x, δ ≤ ((κ ^ N) x).real (Iic c)) (hup : ∀ x, δ ≤ ((κ ^ N) x).real (Ici c))
    {π : Measure X} [IsProbabilityMeasure π] (hπ : Kernel.Invariant κ π)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    (∀ U, IsUpperSet U → MeasurableSet U →
      Tendsto (fun n => (iterComp κ μ n).real U) atTop (𝓝 (π.real U))) ∧
    (∀ f : X → ℝ, Monotone f → Measurable f → ∀ m l : ℝ, (∀ x, m ≤ f x) →
      (∀ x, f x ≤ m + l) →
      Tendsto (fun n => ∫ x, f x ∂(iterComp κ μ n)) atTop (𝓝 (∫ x, f x ∂π))) := by
  have := isMarkovKernel_pow κ N
  have hδ1 : δ ≤ 1 := by
    obtain ⟨x⟩ : Nonempty X := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := measure_univ (μ := π)
      rw [univ_eq_empty_iff.2 h, measure_empty] at this
      exact zero_ne_one this
    exact (hlow x).trans measureReal_le_one
  have hr := tendsto_pow_div_of_splitting hN hδ hδ1
  refine ⟨fun U hU hUm => ?_, fun f hf hfm m l hlo hhi => ?_⟩
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => ?_) hr)
    rw [Real.dist_eq]
    exact monotone_convergence hmono hIic hlow hup hπ μ n hU hUm
  · have hl : 0 ≤ l := by
      obtain ⟨x⟩ : Nonempty X := by
        by_contra h
        rw [not_nonempty_iff] at h
        have := measure_univ (μ := π)
        rw [univ_eq_empty_iff.2 h, measure_empty] at this
        exact zero_ne_one this
      linarith [hlo x, hhi x]
    have hr' : Tendsto (fun n : ℕ => l * (1 - δ) ^ (n / N)) atTop (𝓝 0) := by
      simpa using hr.const_mul l
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => ?_) hr')
    rw [Real.dist_eq]
    exact monotone_convergence_integral hmono hIic hlow hup hπ μ n hf hfm hl hlo hhi

end Econ
