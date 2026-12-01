/-
# Existence of the stationary distribution on the product space `ℝ × Z`

Hopenhayn–Prescott (1992, Theorem 2); Bhattacharya–Lee (1988);
Stokey–Lucas–Prescott ch. 12.4.

`MonotoneExistence` constructs the invariant distribution of a monotone Markov
process with the splitting condition on the real line. Income fluctuation
problems (Aiyagari, Huggett) have state `(a, z)`: assets and an income state
from a finite chain, ordered componentwise. This file extends existence,
uniqueness and convergence in the uniform-splitting (Bhattacharya–Lee) form to
`ℝ × Z` with `Z` a finite linear order. Hopenhayn–Prescott's own statement
(compact box, mixing between extreme points, weak convergence) is not proved.

**Results.**
* `exists_limit_finite` (real line): finite measures whose distribution
  functions `x ↦ ρₙ(Iic x)` and total masses are uniformly Cauchy at rate
  `rₙ → 0` converge, at the same rate, to a finite measure.
* `abs_finite_upperSet_le`: for finite measures on `ℝ`, a bound on every
  `Ioi b` and on `univ` bounds every upper set.
* `exists_invariant_prod`: a monotone Markov kernel on `ℝ × Z` with the
  splitting condition has an invariant distribution.
* `hopenhayn_prescott_prod`: the main theorem on `ℝ × Z`: there is a
  **unique** invariant distribution, and from every initial distribution the
  distribution after `n` periods is within `(1 - δ)^⌊n/N⌋` of it on every
  measurable upper set.
* `incomeWealth`: a non-vacuous example. Income `z ∈ {0, 1}` is persistent
  (stays with probability `3/4`); next period's wealth is
  `(clamp₀₁(a) + z') / 2`, increasing in today's wealth and tomorrow's income.
  The theorem applies with `N = 1`, `c = (1/2, 0)`, `δ = 1/4`.

**Proof of existence.** Start from a point mass and let `μₙ = μκⁿ`. By
`monotone_contraction`, `|μₙ(U) - μₙ₊ₖ(U)| ≤ (1 - δ)^⌊n/N⌋` on every measurable
upper set `U`. For each income state `z`, the slice `ρₙᶻ(A) = μₙ(A × {z})` is a
finite measure on `ℝ`. Its distribution function and mass are differences of
`μₙ` on two upper sets (`Iic x × {z} = {z ≤ z'} \ ({z < z'} ∪ Ioi x × {z})`), so
they are uniformly Cauchy, and `ρₙᶻ` converges to some `ρᶻ`
(`exists_limit_finite`, through a Stieltjes function). Put
`π = Σ_z ρᶻ ⊗ δ_z`. Each slice of an upper set is an upper set of `ℝ`, so
`μₙ → π` in the upper-set distance. A monotone kernel does not expand that
distance, so `κπ` and `π` agree on measurable upper sets, which form a
π-system generating the σ-algebra; hence `κπ = π`.

**Scope.** The asset coordinate ranges over `ℝ` and the order is
componentwise; `Z` is a finite linear order (income levels). As in
`MonotoneExistence`, the splitting condition is uniform in the initial state,
so it rules out laws that drift without bound from far-away states (e.g. a
Gaussian AR(1) in wealth); bounded transitions (wealth clamped to a compact
interval) are the typical case, but a kernel such as `½δ₀ + ½N(x, 1)` also
splits. Monotonicity of the kernel is a condition on the joint law of
`(a', z')`; it implies (but is not implied by) both next-period income and
next-period wealth being stochastically increasing in the whole current state
`(a, z)`. Weak convergence and the relation to Hopenhayn–Prescott's
compact-box mixing condition are not formalized.
-/
module

public import EconLean.Macro.DP.MonotoneExistence

@[expose] public section

namespace Econ

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-! ### Finite measures on the real line -/

section RealFinite

/-- The distribution function of a finite measure is its mass times the CDF of
its normalization (both sides are `0` for the zero measure). -/
theorem finite_Iic_eq (ρ : Measure ℝ) [IsFiniteMeasure ρ] (x : ℝ) :
    ρ.real (Iic x) = ρ.real univ * cdf ((ρ univ)⁻¹ • ρ) x := by
  by_cases h : ρ = 0
  · subst h; simp
  have hu : ρ univ ≠ 0 := Measure.measure_univ_ne_zero.2 h
  have : IsProbabilityMeasure ((ρ univ)⁻¹ • ρ) :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hu (measure_ne_top _ _)]⟩
  rw [cdf_eq_real, measureReal_def, measureReal_def, measureReal_def, smul_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have : (ρ univ).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hu, measure_ne_top _ _⟩
  field_simp

theorem finite_Iic_rightCont (ρ : Measure ℝ) [IsFiniteMeasure ρ] (x : ℝ) :
    ContinuousWithinAt (fun y => ρ.real (Iic y)) (Ici x) x := by
  have : (fun y => ρ.real (Iic y)) = fun y => ρ.real univ * cdf ((ρ univ)⁻¹ • ρ) y :=
    funext (finite_Iic_eq ρ)
  rw [this]
  exact continuousWithinAt_const.mul ((cdf _).right_continuous x)

theorem finite_Iic_atBot (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    Tendsto (fun y => ρ.real (Iic y)) atBot (𝓝 0) := by
  have : (fun y => ρ.real (Iic y)) = fun y => ρ.real univ * cdf ((ρ univ)⁻¹ • ρ) y :=
    funext (finite_Iic_eq ρ)
  rw [this]
  simpa using (tendsto_cdf_atBot ((ρ univ)⁻¹ • ρ)).const_mul (ρ.real univ)

theorem finite_Iic_atTop (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    Tendsto (fun y => ρ.real (Iic y)) atTop (𝓝 (ρ.real univ)) := by
  have : (fun y => ρ.real (Iic y)) = fun y => ρ.real univ * cdf ((ρ univ)⁻¹ • ρ) y :=
    funext (finite_Iic_eq ρ)
  rw [this]
  simpa using (tendsto_cdf_atTop ((ρ univ)⁻¹ • ρ)).const_mul (ρ.real univ)

/-- **Upper-set distance for finite measures on `ℝ`**: bounds on every `Ioi b`
and on `univ` bound every upper set. (`huniv` follows from `h` by letting
`b → -∞`; it is kept as a hypothesis for convenience.) -/
theorem abs_finite_upperSet_le {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ b, |μ.real (Ioi b) - ν.real (Ioi b)| ≤ ε)
    (huniv : |μ.real univ - ν.real univ| ≤ ε) {U : Set ℝ}
    (hU : IsUpperSet U) : |μ.real U - ν.real U| ≤ ε := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simpa using hε
  by_cases hu : U = univ
  · subst hu; exact huniv
  obtain ⟨h1, h2⟩ := upperSet_Ioi_sInf_subset_subset_Ici hU hne hu
  by_cases ha : sInf U ∈ U
  · have : U = Ici (sInf U) := subset_antisymm h2 fun y hy => by
      rcases (mem_Ici.1 hy).eq_or_lt with e | lt
      · exact e ▸ ha
      · exact h1 lt
    rw [this]
    exact abs_real_Ici_le h _
  · have : U = Ioi (sInf U) := subset_antisymm (fun y hy => lt_of_le_of_ne (h2 hy)
      fun e => ha (e ▸ hy)) h1
    rw [this]
    exact h _

theorem finite_Ioi_eq (ρ : Measure ℝ) [IsFiniteMeasure ρ] (x : ℝ) :
    ρ.real (Ioi x) = ρ.real univ - ρ.real (Iic x) := by
  rw [← compl_Iic, measureReal_compl measurableSet_Iic]

/-- **Limits of finite measures on `ℝ`**: if the distribution functions and the
total masses of `ρₙ` are uniformly Cauchy at rate `rₙ → 0`, there is a finite
measure `ρ` with `|ρₙ(Iic x) - ρ(Iic x)| ≤ rₙ` for all `x` and
`|ρₙ(ℝ) - ρ(ℝ)| ≤ rₙ`. (`hcauU` follows from `hcau` by letting `x → ∞`; it is
kept as a hypothesis for convenience.) -/
theorem exists_limit_finite {ρ : ℕ → Measure ℝ} [∀ n, IsFiniteMeasure (ρ n)] {r : ℕ → ℝ}
    (hr0 : Tendsto r atTop (𝓝 0))
    (hcau : ∀ n k x, |(ρ n).real (Iic x) - (ρ (n + k)).real (Iic x)| ≤ r n)
    (hcauU : ∀ n k, |(ρ n).real univ - (ρ (n + k)).real univ| ≤ r n) :
    ∃ ρ' : Measure ℝ, IsFiniteMeasure ρ' ∧
      (∀ n x, |(ρ n).real (Iic x) - ρ'.real (Iic x)| ≤ r n) ∧
      ∀ n, |(ρ n).real univ - ρ'.real univ| ≤ r n := by
  set F : ℕ → ℝ → ℝ := fun n x => (ρ n).real (Iic x)
  set p : ℕ → ℝ := fun n => (ρ n).real univ
  have cauchy_of : ∀ f : ℕ → ℝ, (∀ n k, |f n - f (n + k)| ≤ r n) → CauchySeq f := fun f hf => by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((tendsto_order.1 hr0).2 ε hε)
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt (hf n₀ k) (hn₀ n₀ le_rfl)
  have lim_bound : ∀ (f : ℕ → ℝ) (L : ℝ), Tendsto f atTop (𝓝 L) →
      (∀ n k, |f n - f (n + k)| ≤ r n) → ∀ n, |f n - L| ≤ r n := fun f L hL hf n => by
    have : Tendsto (fun k => |f n - f (k + n)|) atTop (𝓝 |f n - L|) :=
      (tendsto_const_nhds.sub (hL.comp (tendsto_add_atTop_nat n))).abs
    exact le_of_tendsto' this fun k => by rw [Nat.add_comm]; exact hf n k
  choose G hG using fun x => cauchySeq_tendsto_of_complete (cauchy_of (fun n => F n x) (hcau · · x))
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchy_of p hcauU)
  have hFG : ∀ n x, |F n x - G x| ≤ r n := fun n x =>
    lim_bound (fun n => F n x) (G x) (hG x) (hcau · · x) n
  have hpL : ∀ n, |p n - L| ≤ r n := lim_bound p L hL hcauU
  have hGmono : Monotone G := fun x y hxy =>
    le_of_tendsto_of_tendsto' (hG x) (hG y) fun n =>
      measureReal_mono (Iic_subset_Iic.2 hxy)
  have hGnn : ∀ x, 0 ≤ G x := fun x => ge_of_tendsto' (hG x) fun n => measureReal_nonneg
  have hGrc : ∀ x, ContinuousWithinAt G (Ici x) x := fun x => by
    refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := ((tendsto_order.1 hr0).2 (ε / 3) (by positivity)).exists
    obtain ⟨η, hη, hηc⟩ := Metric.continuousWithinAt_iff.1 (finite_Iic_rightCont (ρ n) x)
      (ε / 3) (by positivity)
    refine ⟨η, hη, fun {y} hy hyx => ?_⟩
    have h1 := hηc hy hyx
    rw [Real.dist_eq] at h1
    rw [Real.dist_eq]
    have h2 := hFG n y
    have h3 := hFG n x
    simp only [F] at h2 h3
    calc |G y - G x| = |(G y - (ρ n).real (Iic y)) + ((ρ n).real (Iic y) - (ρ n).real (Iic x))
          + ((ρ n).real (Iic x) - G x)| := by ring_nf
      _ ≤ |G y - (ρ n).real (Iic y)| + |(ρ n).real (Iic y) - (ρ n).real (Iic x)|
          + |(ρ n).real (Iic x) - G x| := abs_add_three _ _ _
      _ < ε := by rw [abs_sub_comm (G y)]; linarith
  have hGbot : Tendsto G atBot (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := ((tendsto_order.1 hr0).2 (ε / 2) (by positivity)).exists
    filter_upwards [Metric.tendsto_nhds.1 (finite_Iic_atBot (ρ n)) (ε / 2) (by positivity)]
      with x hx
    have := hFG n x
    simp only [F] at this
    rw [Real.dist_eq, sub_zero] at hx ⊢
    calc |G x| = |((ρ n).real (Iic x)) - ((ρ n).real (Iic x) - G x)| := by ring_nf
      _ ≤ |(ρ n).real (Iic x)| + |(ρ n).real (Iic x) - G x| := abs_sub _ _
      _ < ε := by linarith
  have hGtop : Tendsto G atTop (𝓝 L) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := ((tendsto_order.1 hr0).2 (ε / 3) (by positivity)).exists
    filter_upwards [Metric.tendsto_nhds.1 (finite_Iic_atTop (ρ n)) (ε / 3) (by positivity)]
      with x hx
    have h1 := hFG n x
    have h2 := hpL n
    simp only [F, p] at h1 h2
    rw [Real.dist_eq] at hx ⊢
    calc |G x - L| = |(G x - (ρ n).real (Iic x)) + ((ρ n).real (Iic x) - (ρ n).real univ)
          + ((ρ n).real univ - L)| := by ring_nf
      _ ≤ |G x - (ρ n).real (Iic x)| + |(ρ n).real (Iic x) - (ρ n).real univ|
          + |(ρ n).real univ - L| := abs_add_three _ _ _
      _ < ε := by rw [abs_sub_comm (G x)]; linarith
  have hL0 : 0 ≤ L := ge_of_tendsto' hL fun n => measureReal_nonneg
  set S : StieltjesFunction ℝ := ⟨G, hGmono, hGrc⟩
  have hfin : IsFiniteMeasure S.measure :=
    ⟨by rw [StieltjesFunction.measure_univ S hGbot hGtop]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨S.measure, hfin, fun n x => ?_, fun n => ?_⟩
  · have hS : S.measure.real (Iic x) = G x := by
      rw [measureReal_def, StieltjesFunction.measure_Iic S hGbot x, sub_zero,
        ENNReal.toReal_ofReal (hGnn x)]
    rw [hS]
    exact hFG n x
  · have hS : S.measure.real univ = L := by
      rw [measureReal_def, StieltjesFunction.measure_univ S hGbot hGtop, sub_zero,
        ENNReal.toReal_ofReal hL0]
    rw [hS]
    exact hpL n

end RealFinite

/-! ### The product space `ℝ × Z` -/

section Product

variable {Z : Type*} [MeasurableSpace Z]

/-- The slice of a measure on `ℝ × Z` at income state `z`: `A ↦ μ(A × {z})`. -/
noncomputable def slice (μ : Measure (ℝ × Z)) (z : Z) : Measure ℝ :=
  (μ.restrict (univ ×ˢ {z})).map Prod.fst

theorem slice_apply (μ : Measure (ℝ × Z)) (z : Z) {A : Set ℝ} (hA : MeasurableSet A) :
    slice μ z A = μ (A ×ˢ {z}) := by
  rw [slice, Measure.map_apply measurable_fst hA,
    Measure.restrict_apply (measurable_fst hA)]
  congr 1
  ext ⟨a, b⟩
  simp

theorem slice_real (μ : Measure (ℝ × Z)) (z : Z) {A : Set ℝ} (hA : MeasurableSet A) :
    (slice μ z).real A = μ.real (A ×ˢ {z}) := by
  rw [measureReal_def, measureReal_def, slice_apply μ z hA]

instance (μ : Measure (ℝ × Z)) [IsFiniteMeasure μ] (z : Z) : IsFiniteMeasure (slice μ z) := by
  unfold slice; infer_instance

/-- The slice `{a | (a, z) ∈ U}` of a set at `z`. -/
def sliceSet (U : Set (ℝ × Z)) (z : Z) : Set ℝ := {a | (a, z) ∈ U}

theorem measurableSet_sliceSet {U : Set (ℝ × Z)} (hU : MeasurableSet U) (z : Z) :
    MeasurableSet (sliceSet U z) :=
  measurable_prodMk_right hU

omit [MeasurableSpace Z] in
theorem isUpperSet_sliceSet [Preorder Z] {U : Set (ℝ × Z)} (hU : IsUpperSet U) (z : Z) :
    IsUpperSet (sliceSet U z) := fun _ _ hab ha => hU (Prod.mk_le_mk.2 ⟨hab, le_rfl⟩) ha

/-- A finite measure on `ℝ × Z` is the sum of its slices. -/
theorem real_eq_sum_slice [Fintype Z] [MeasurableSingletonClass Z] (μ : Measure (ℝ × Z))
    [IsFiniteMeasure μ] {U : Set (ℝ × Z)} (hU : MeasurableSet U) :
    μ.real U = ∑ z, (slice μ z).real (sliceSet U z) := by
  have hdec : U = ⋃ z ∈ (Finset.univ : Finset Z), sliceSet U z ×ˢ {z} := by
    ext ⟨a, b⟩
    simp [sliceSet]
  have hm : ∀ z, MeasurableSet (sliceSet U z ×ˢ ({z} : Set Z)) := fun z =>
    (measurableSet_sliceSet hU z).prod (measurableSet_singleton z)
  conv_lhs => rw [hdec]
  rw [measureReal_biUnion_finset (fun i _ j _ hij => ?_) (fun z _ => hm z)]
  · exact Finset.sum_congr rfl fun z _ => (slice_real μ z (measurableSet_sliceSet hU z)).symm
  · refine Set.disjoint_left.2 fun p hp hq => hij ?_
    exact (Set.mem_singleton_iff.1 (Set.mem_prod.1 hp).2).symm.trans
      (Set.mem_singleton_iff.1 (Set.mem_prod.1 hq).2)

/-- `Iic x × {z}` and `ℝ × {z}` as differences of upper sets. -/
theorem slice_sets [LinearOrder Z] [MeasurableSingletonClass Z] [Finite Z] (z : Z) (x : ℝ) :
    IsUpperSet (Prod.snd ⁻¹' Ioi z ∪ Ioi x ×ˢ {z} : Set (ℝ × Z)) ∧
      IsUpperSet (Prod.snd ⁻¹' Ici z : Set (ℝ × Z)) ∧
      IsUpperSet (Prod.snd ⁻¹' Ioi z : Set (ℝ × Z)) ∧
      MeasurableSet (Prod.snd ⁻¹' Ioi z ∪ Ioi x ×ˢ {z} : Set (ℝ × Z)) ∧
      MeasurableSet (Prod.snd ⁻¹' Ici z : Set (ℝ × Z)) ∧
      MeasurableSet (Prod.snd ⁻¹' Ioi z : Set (ℝ × Z)) ∧
      (Prod.snd ⁻¹' Ioi z ∪ Ioi x ×ˢ {z} : Set (ℝ × Z)) ⊆ Prod.snd ⁻¹' Ici z ∧
      (Prod.snd ⁻¹' Ioi z : Set (ℝ × Z)) ⊆ Prod.snd ⁻¹' Ici z ∧
      Iic x ×ˢ {z} = (Prod.snd ⁻¹' Ici z : Set (ℝ × Z)) \ (Prod.snd ⁻¹' Ioi z ∪ Ioi x ×ˢ {z}) ∧
      (univ : Set ℝ) ×ˢ {z} = (Prod.snd ⁻¹' Ici z : Set (ℝ × Z)) \ Prod.snd ⁻¹' Ioi z := by
  have hm : ∀ s : Set Z, MeasurableSet (Prod.snd ⁻¹' s : Set (ℝ × Z)) := fun s =>
    measurable_snd (Set.toFinite s).measurableSet
  refine ⟨?_, ?_, ?_, (hm _).union (measurableSet_Ioi.prod (measurableSet_singleton z)), hm _,
    hm _, ?_, ?_, ?_, ?_⟩
  · rintro p q hpq (hp | ⟨hp1, hp2⟩)
    · exact Or.inl (lt_of_lt_of_le hp hpq.2)
    · have hz : z ≤ q.2 := (le_of_eq (Set.mem_singleton_iff.1 hp2).symm).trans hpq.2
      rcases hz.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨lt_of_lt_of_le hp1 hpq.1, h.symm⟩
  · exact fun p q hpq (hp : z ≤ p.2) => show z ≤ q.2 from le_trans hp hpq.2
  · exact fun p q hpq (hp : z < p.2) => show z < q.2 from lt_of_lt_of_le hp hpq.2
  · rintro p (hp | ⟨-, hp⟩)
    · exact le_of_lt hp
    · exact le_of_eq (Set.mem_singleton_iff.1 hp).symm
  · exact fun p (hp : z < p.2) => show z ≤ p.2 from hp.le
  · ext ⟨a, b⟩
    simp only [Set.mem_prod, Set.mem_Iic, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_union,
      Set.mem_preimage, Set.mem_Ioi, Set.mem_Ici]
    constructor
    · rintro ⟨ha, rfl⟩
      exact ⟨le_rfl, fun h => h.elim (lt_irrefl _) fun h' => absurd ha (not_le.2 h'.1)⟩
    · rintro ⟨h1, h2⟩
      have hb : b = z := le_antisymm (not_lt.1 fun h => h2 (Or.inl h)) h1
      exact ⟨not_lt.1 fun h => h2 (Or.inr ⟨h, hb⟩), hb⟩
  · ext ⟨a, b⟩
    simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_singleton_iff, Set.mem_sdiff,
      Set.mem_preimage, Set.mem_Ioi, Set.mem_Ici, not_lt]
    constructor
    · rintro rfl; exact ⟨le_rfl, le_rfl⟩
    · rintro ⟨h1, h2⟩; exact le_antisymm h2 h1

/-- Slices of `Iic x × {z}` and `ℝ × {z}` are controlled by the upper-set
distance (twice it). -/
theorem slice_bounds [LinearOrder Z] [MeasurableSingletonClass Z] [Finite Z]
    {μ ν : Measure (ℝ × Z)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {D : ℝ}
    (hD : ∀ U, IsUpperSet U → MeasurableSet U → |μ.real U - ν.real U| ≤ D) (z : Z) (x : ℝ) :
    |(slice μ z).real (Iic x) - (slice ν z).real (Iic x)| ≤ 2 * D ∧
      |(slice μ z).real univ - (slice ν z).real univ| ≤ 2 * D := by
  obtain ⟨h1, h2, h3, m1, m2, m3, s1, s3, e1, e2⟩ := slice_sets (Z := Z) z x
  have d1 := hD _ h1 m1
  have d2 := hD _ h2 m2
  have d3 := hD _ h3 m3
  rw [slice_real μ z measurableSet_Iic, slice_real ν z measurableSet_Iic,
    slice_real μ z MeasurableSet.univ, slice_real ν z MeasurableSet.univ, e1, e2,
    measureReal_sdiff s1 m1, measureReal_sdiff s1 m1, measureReal_sdiff s3 m3,
    measureReal_sdiff s3 m3]
  rw [abs_le] at d1 d2 d3 ⊢
  rw [abs_le]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

variable [Fintype Z] [LinearOrder Z] [MeasurableSingletonClass Z]

/-- **Existence of the invariant distribution on `ℝ × Z`** under monotone
mixing: a monotone Markov kernel on `ℝ × Z` (componentwise order, `Z` a finite
linear order) with the splitting condition at `c` (from every state, after
`N ≥ 1` steps the state is `≤ c` with probability at least `δ > 0` and `≥ c`
with probability at least `δ`) has an invariant distribution. -/
theorem exists_invariant_prod {κ : Kernel (ℝ × Z) (ℝ × Z)} [IsMarkovKernel κ]
    (hmono : IsMonotoneKernel κ) {N : ℕ} (hN : 0 < N) {c : ℝ × Z} {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ x, δ ≤ ((κ ^ N) x).real (Iic c)) (hup : ∀ x, δ ≤ ((κ ^ N) x).real (Ici c)) :
    ∃ π : Measure (ℝ × Z), IsProbabilityMeasure π ∧ Kernel.Invariant κ π := by
  have hIic : MeasurableSet (Iic c) := by
    rw [Iic_prod_eq]; exact measurableSet_Iic.prod (Set.toFinite _).measurableSet
  have := isMarkovKernel_pow κ N
  have hδ1 : δ ≤ 1 := (hlow c).trans measureReal_le_one
  set μ : Measure (ℝ × Z) := Measure.dirac c
  set r : ℕ → ℝ := fun n => (1 - δ) ^ (n / N)
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_pow_div_of_splitting hN hδ hδ1
  have hrnn : ∀ n, 0 ≤ r n := fun n => pow_nonneg (by linarith) _
  have hprob := isProbabilityMeasure_iterComp κ μ
  have hUc : ∀ n k U, IsUpperSet U → MeasurableSet U →
      |(iterComp κ μ n).real U - (iterComp κ μ (n + k)).real U| ≤ r n := fun n k U hU hUm => by
    have := isProbabilityMeasure_iterComp κ μ k
    rw [Nat.add_comm, iterComp_add]
    exact monotone_contraction hmono hδ1 hIic hlow hup μ (iterComp κ μ k) n hU hUm
  have hfin : ∀ z n, IsFiniteMeasure (slice (iterComp κ μ n) z) := fun z n => by
    have := hprob n; infer_instance
  have hr2 : Tendsto (fun n => 2 * r n) atTop (𝓝 0) := by simpa using hr0.const_mul 2
  have hlim : ∀ z, ∃ ρ' : Measure ℝ, IsFiniteMeasure ρ' ∧
      (∀ n x, |(slice (iterComp κ μ n) z).real (Iic x) - ρ'.real (Iic x)| ≤ 2 * r n) ∧
      ∀ n, |(slice (iterComp κ μ n) z).real univ - ρ'.real univ| ≤ 2 * r n := fun z => by
    have := hfin z
    refine exists_limit_finite (ρ := fun n => slice (iterComp κ μ n) z) hr2
      (fun n k x => ?_) (fun n k => ?_)
    · have := hprob n; have := hprob (n + k)
      exact (slice_bounds (hUc n k) z x).1
    · have := hprob n; have := hprob (n + k)
      exact (slice_bounds (hUc n k) z 0).2
  choose ρ' hρfin hρIic hρuniv using hlim
  set π : Measure (ℝ × Z) := Measure.sum fun z => (ρ' z).map fun a => (a, z)
  have hemb : ∀ z : Z, Measurable fun a : ℝ => (a, z) := fun z => measurable_id.prodMk measurable_const
  have hπapply : ∀ U, MeasurableSet U → π U = ∑ z, ρ' z (sliceSet U z) := fun U hU => by
    rw [Measure.sum_apply _ hU, tsum_fintype]
    exact Finset.sum_congr rfl fun z _ => Measure.map_apply (hemb z) hU
  have hπfin : IsFiniteMeasure π := ⟨by
    rw [hπapply _ MeasurableSet.univ]
    exact ENNReal.sum_lt_top.2 fun z _ => measure_lt_top _ _⟩
  have hπreal : ∀ U, MeasurableSet U → π.real U = ∑ z, (ρ' z).real (sliceSet U z) :=
    fun U hU => by
      rw [measureReal_def, hπapply U hU, ENNReal.toReal_sum fun z _ => measure_ne_top _ _]
      rfl
  set B : ℕ → ℝ := fun n => Fintype.card Z * (4 * r n)
  have hconv : ∀ n U, IsUpperSet U → MeasurableSet U →
      |(iterComp κ μ n).real U - π.real U| ≤ B n := fun n U hU hUm => by
    have := hprob n
    rw [real_eq_sum_slice _ hUm, hπreal U hUm, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hz : ∀ z, |(slice (iterComp κ μ n) z).real (sliceSet U z) - (ρ' z).real (sliceSet U z)|
        ≤ 4 * r n := fun z => by
      have := hρfin z
      refine abs_finite_upperSet_le (by linarith [hrnn n]) (fun b => ?_) ?_
        (isUpperSet_sliceSet hU z)
      · rw [finite_Ioi_eq, finite_Ioi_eq]
        have h1 := hρIic z n b
        have h2 := hρuniv z n
        rw [abs_le] at h1 h2 ⊢
        constructor <;> linarith
      · linarith [hρuniv z n, hrnn n]
    calc ∑ z, |(slice (iterComp κ μ n) z).real (sliceSet U z) - (ρ' z).real (sliceSet U z)|
        ≤ ∑ _z : Z, 4 * r n := Finset.sum_le_sum fun z _ => hz z
      _ = B n := by simp [B]
  have hB0 : Tendsto B atTop (𝓝 0) := by simpa using (hr0.const_mul 4).const_mul (Fintype.card Z : ℝ)
  -- `π` is a probability measure
  have hπ1 : π.real univ = 1 := by
    have h : ∀ n, |1 - π.real univ| ≤ B n := fun n => by
      have := hprob n
      have := hconv n univ isUpperSet_univ MeasurableSet.univ
      rwa [probReal_univ] at this
    have := ge_of_tendsto' hB0 h
    linarith [abs_nonneg (1 - π.real univ), abs_nonpos_iff.1 this]
  have hπp : IsProbabilityMeasure π := ⟨by
    rw [← ofReal_measureReal (measure_ne_top π univ), hπ1, ENNReal.ofReal_one]⟩
  refine ⟨π, hπp, ?_⟩
  -- invariance
  have hstep : ∀ n U, IsUpperSet U → MeasurableSet U →
      |(κ ∘ₘ π).real U - π.real U| ≤ B n + B (n + 1) := fun n U hU hUm => by
    have := hprob n
    have h1 := upperDist_comp_le hmono (fun V hV hVm => hconv n V hV hVm) hU hUm
      (m := 0) (l := 1) zero_le_one (fun _ => measureReal_nonneg)
      (fun x => by rw [zero_add]; exact measureReal_le_one)
    have h2 := hconv (n + 1) U hU hUm
    change |(κ ∘ₘ iterComp κ μ n).real U - π.real U| ≤ B (n + 1) at h2
    rw [one_mul] at h1
    calc |(κ ∘ₘ π).real U - π.real U|
        ≤ |(κ ∘ₘ π).real U - (κ ∘ₘ iterComp κ μ n).real U| +
          |(κ ∘ₘ iterComp κ μ n).real U - π.real U| := abs_sub_le _ _ _
      _ ≤ B n + B (n + 1) := by rw [abs_sub_comm]; linarith
  have hBB : Tendsto (fun n => B n + B (n + 1)) atTop (𝓝 0) := by
    simpa using hB0.add (hB0.comp (tendsto_add_atTop_nat 1))
  have hκπ : IsProbabilityMeasure (κ ∘ₘ π) := by infer_instance
  have heq : ∀ U, IsUpperSet U → MeasurableSet U → (κ ∘ₘ π) U = π U := fun U hU hUm => by
    have h0 := ge_of_tendsto' hBB fun n => hstep n U hU hUm
    have : (κ ∘ₘ π).real U = π.real U := sub_eq_zero.1 (abs_nonpos_iff.1 h0)
    rw [measureReal_def, measureReal_def] at this
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this
  show κ ∘ₘ π = π
  refine ext_of_generate_finite {U | IsUpperSet U ∧ MeasurableSet U}
    (generateFrom_upperSets_prod (S := ℝ) (Z := Z)) (fun s hs t ht _ => ⟨hs.1.inter ht.1,
      hs.2.inter ht.2⟩) (fun U hU => heq U hU.1 hU.2) ?_
  rw [measure_univ, measure_univ]

/-- **The Hopenhayn–Prescott theorem on `ℝ × Z`** (uniform-splitting form;
Hopenhayn–Prescott 1992, Theorem 2; Bhattacharya–Lee 1988). A monotone Markov
kernel on `ℝ × Z` (componentwise order, `Z` a finite linear order) with the
splitting condition has a **unique** invariant distribution `π`, and from
every initial distribution the distribution after `n` periods is within
`(1 - δ)^⌊n/N⌋` of `π` on every measurable upper set. -/
theorem hopenhayn_prescott_prod {κ : Kernel (ℝ × Z) (ℝ × Z)} [IsMarkovKernel κ]
    (hmono : IsMonotoneKernel κ) {N : ℕ} (hN : 0 < N) {c : ℝ × Z} {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ x, δ ≤ ((κ ^ N) x).real (Iic c)) (hup : ∀ x, δ ≤ ((κ ^ N) x).real (Ici c)) :
    ∃ π : Measure (ℝ × Z), (IsProbabilityMeasure π ∧ Kernel.Invariant κ π) ∧
      (∀ π' : Measure (ℝ × Z), IsProbabilityMeasure π' → Kernel.Invariant κ π' → π' = π) ∧
      ∀ (μ : Measure (ℝ × Z)), IsProbabilityMeasure μ → ∀ n U, IsUpperSet U → MeasurableSet U →
        |(iterComp κ μ n).real U - π.real U| ≤ (1 - δ) ^ (n / N) := by
  have hIic : MeasurableSet (Iic c) := by
    rw [Iic_prod_eq]; exact measurableSet_Iic.prod (Set.toFinite _).measurableSet
  obtain ⟨π, hπ, hinv⟩ := exists_invariant_prod hmono hN hδ hlow hup
  refine ⟨π, ⟨hπ, hinv⟩, fun π' hπ' hinv' => ?_, fun μ hμ n U hU hUm =>
    monotone_convergence hmono hIic hlow hup hinv μ n hU hUm⟩
  exact unique_invariant_of_splitting hmono (generateFrom_upperSets_prod (S := ℝ) (Z := Z)) hδ
    hIic hlow hup hinv hinv'

end Product

/-! ### Example: persistent income and wealth -/

section Example

/-- Probability that next period's income is low, given today's income. -/
noncomputable def lowProb (z : Fin 2) : ℝ := if z = 0 then 3 / 4 else 1 / 4

theorem lowProb_mem (z : Fin 2) : 1 / 4 ≤ lowProb z ∧ lowProb z ≤ 3 / 4 := by
  unfold lowProb; split_ifs <;> norm_num

theorem lowProb_anti {z z' : Fin 2} (h : z ≤ z') : lowProb z' ≤ lowProb z := by
  unfold lowProb
  fin_cases z <;> fin_cases z' <;> first | exact absurd h (by decide) | norm_num

/-- Next state after low income. -/
noncomputable def loNext (x : ℝ × Fin 2) : ℝ × Fin 2 := (clamp01 x.1 / 2, 0)

/-- Next state after high income. -/
noncomputable def hiNext (x : ℝ × Fin 2) : ℝ × Fin 2 := ((clamp01 x.1 + 1) / 2, 1)

theorem measurable_loNext : Measurable loNext :=
  ((measurable_clamp01.comp measurable_fst).div_const 2).prodMk measurable_const

theorem measurable_hiNext : Measurable hiNext :=
  (((measurable_clamp01.comp measurable_fst).add_const 1).div_const 2).prodMk measurable_const

/-- **Persistent income and wealth**: income `z ∈ {0, 1}` stays the same with
probability `3/4`; next period's wealth is `(clamp₀₁(a) + z') / 2`, where `z'` is
next period's income (wealth halves, plus half of the new income). -/
noncomputable def incomeWealth : Kernel (ℝ × Fin 2) (ℝ × Fin 2) where
  toFun x := ENNReal.ofReal (lowProb x.2) • Measure.dirac (loNext x) +
    ENNReal.ofReal (1 - lowProb x.2) • Measure.dirac (hiNext x)
  measurable' := by
    have hq : Measurable fun x : ℝ × Fin 2 => lowProb x.2 :=
      (measurable_of_countable lowProb).comp measurable_snd
    refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact ((ENNReal.measurable_ofReal.comp hq).mul
      ((Measure.measurable_coe ht).comp (Measure.measurable_dirac.comp measurable_loNext))).add
      ((ENNReal.measurable_ofReal.comp (measurable_const.sub hq)).mul
      ((Measure.measurable_coe ht).comp (Measure.measurable_dirac.comp measurable_hiNext)))

theorem incomeWealth_real (x : ℝ × Fin 2) {U : Set (ℝ × Fin 2)} (hU : MeasurableSet U) :
    (incomeWealth x).real U =
      lowProb x.2 * U.indicator 1 (loNext x) + (1 - lowProb x.2) * U.indicator 1 (hiNext x) := by
  obtain ⟨h1, h2⟩ := lowProb_mem x.2
  show (ENNReal.ofReal (lowProb x.2) • Measure.dirac (loNext x) +
    ENNReal.ofReal (1 - lowProb x.2) • Measure.dirac (hiNext x)).real U = _
  rw [measureReal_def, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hU,
    Measure.dirac_apply' _ hU, smul_eq_mul, smul_eq_mul]
  rw [ENNReal.toReal_add (by simp [indicator]; split_ifs <;> simp)
    (by simp [indicator]; split_ifs <;> simp), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  simp only [indicator, Pi.one_apply]
  split_ifs <;> simp

instance : IsMarkovKernel incomeWealth :=
  ⟨fun x => ⟨by
    obtain ⟨h1, h2⟩ := lowProb_mem x.2
    show (ENNReal.ofReal (lowProb x.2) • Measure.dirac (loNext x) +
      ENNReal.ofReal (1 - lowProb x.2) • Measure.dirac (hiNext x)) univ = 1
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    simp⟩⟩

theorem incomeWealth_monotone : IsMonotoneKernel incomeWealth := by
  intro U hU hUm x y hxy
  simp only
  rw [incomeWealth_real x hUm, incomeWealth_real y hUm]
  have m : ∀ a b, a ≤ b → U.indicator (1 : ℝ × Fin 2 → ℝ) a ≤ U.indicator 1 b := fun a b hab => by
    by_cases ha : a ∈ U
    · simp [indicator_of_mem ha, indicator_of_mem (hU hab ha)]
    · rw [indicator_of_notMem ha]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hc := monotone_clamp01 hxy.1
  have l1 := m (loNext x) (loNext y) (Prod.mk_le_mk.2 ⟨by linarith, le_rfl⟩)
  have l2 := m (hiNext x) (hiNext y) (Prod.mk_le_mk.2 ⟨by linarith, le_rfl⟩)
  have l3 := m (loNext x) (hiNext x) (Prod.mk_le_mk.2 ⟨by linarith, by decide⟩)
  have hq := lowProb_anti hxy.2
  obtain ⟨q1, q2⟩ := lowProb_mem y.2
  have i0 : 0 ≤ U.indicator (1 : ℝ × Fin 2 → ℝ) (loNext x) :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have i1 : U.indicator (1 : ℝ × Fin 2 → ℝ) (hiNext y) ≤ 1 :=
    indicator_le_self' (fun _ _ => zero_le_one) _ |>.trans (by simp)
  nlinarith

theorem incomeWealth_split (x : ℝ × Fin 2) :
    1 / 4 ≤ ((incomeWealth ^ 1) x).real (Iic (1 / 2, 0)) ∧
      1 / 4 ≤ ((incomeWealth ^ 1) x).real (Ici (1 / 2, 0)) := by
  have m1 : MeasurableSet (Iic ((1 / 2 : ℝ), (0 : Fin 2))) := by
    rw [Iic_prod_eq]; exact measurableSet_Iic.prod (Set.toFinite _).measurableSet
  have m2 : MeasurableSet (Ici ((1 / 2 : ℝ), (0 : Fin 2))) := by
    rw [Ici_prod_eq]; exact measurableSet_Ici.prod (Set.toFinite _).measurableSet
  rw [pow_one, incomeWealth_real x m1, incomeWealth_real x m2]
  obtain ⟨h0, h1⟩ := clamp01_mem x.1
  obtain ⟨q1, q2⟩ := lowProb_mem x.2
  have a1 : loNext x ∈ Iic ((1 / 2 : ℝ), (0 : Fin 2)) :=
    Prod.mk_le_mk.2 ⟨by linarith, le_rfl⟩
  have a2 : hiNext x ∈ Ici ((1 / 2 : ℝ), (0 : Fin 2)) :=
    Prod.mk_le_mk.2 ⟨by linarith, by decide⟩
  rw [indicator_of_mem a1, indicator_of_mem a2]
  have n1 : 0 ≤ (Ici ((1 / 2 : ℝ), (0 : Fin 2))).indicator (1 : ℝ × Fin 2 → ℝ) (loNext x) :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have n2 : 0 ≤ (Iic ((1 / 2 : ℝ), (0 : Fin 2))).indicator (1 : ℝ × Fin 2 → ℝ) (hiNext x) :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  simp only [Pi.one_apply]
  constructor <;> nlinarith

/-- **The persistent-income economy has a unique stationary distribution**,
and from every initial distribution the distribution after `n` periods is
within `(3/4)^n` of it on every measurable upper set of `ℝ × {0, 1}`. -/
theorem incomeWealth_stationary :
    ∃ π : Measure (ℝ × Fin 2), (IsProbabilityMeasure π ∧ Kernel.Invariant incomeWealth π) ∧
      (∀ π', IsProbabilityMeasure π' → Kernel.Invariant incomeWealth π' → π' = π) ∧
      ∀ (μ : Measure (ℝ × Fin 2)), IsProbabilityMeasure μ → ∀ n U, IsUpperSet U →
        MeasurableSet U → |(iterComp incomeWealth μ n).real U - π.real U| ≤ (3 / 4) ^ n := by
  obtain ⟨π, h1, h2, h3⟩ := hopenhayn_prescott_prod incomeWealth_monotone one_pos
    (by norm_num : (0 : ℝ) < 1 / 4) (fun x => (incomeWealth_split x).1)
    (fun x => (incomeWealth_split x).2)
  refine ⟨π, h1, h2, fun μ hμ n U hU hUm => ?_⟩
  have := h3 μ hμ n U hU hUm
  rw [Nat.div_one] at this
  norm_num at this ⊢
  exact this

end Example

end Econ
