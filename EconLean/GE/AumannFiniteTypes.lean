/-
# Aumann's theorems with finitely many preference types

A corollary of `GE.AumannRelations` for the most common applied setting: a
finite set `K` of preference types. Each type's preference only needs to be
rational, strongly monotone and continuous (MWG 3.C); no joint-continuity
condition on the family is left, because over a finite (hence discrete) type
space the closed-graph hypothesis follows from continuity of each `R t`.

## Main results

* `isClosed_graph_of_finite`: for a finite `T₁` type space `K`, per-type
  rationality, monotonicity and continuity give a closed family graph.
  (Monotonicity is only used to go through MWG 3.C.1; it is implied by the
  strong monotonicity assumed in the main theorem.)
* `relEconomyOn_core_of_finite`: a Walrasian equilibrium exists, the core is
  nonempty and equals the Walrasian allocations, for any measurable assignment
  of finitely many such types and any integrable (possibly unbounded) endowments
  with positive aggregate.
* Witness `twoTypes_core`: two non-convex types `uTilt 0` and `uTilt 1` on the
  population `[0,1]`, with unbounded endowments `-log a`.

## Proof

By MWG 3.C.1 (`exists_continuous_utility`) each `R t` agrees on the orthant with
a continuous utility `u_t`, so `{(x,y) ≥ 0 | x ≿ₜ y}` is closed. The family
graph is the finite union of `{t} × G_t`.
-/
module

public import EconLean.GE.AumannRelations

@[expose] public section

noncomputable section

namespace Econ

namespace DistExistence

open MeasureTheory Set Filter Continuum ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- For a continuous, rational, monotone preference, the orthant graph
`{(x, y) | x, y ≥ 0, x ≿ y}` is closed. -/
theorem isClosed_orthant_graph {R : (ι → ℝ) → (ι → ℝ) → Prop} (hr : Rational R)
    (hm : MonotonePref R) (hc : ContinuousPref R) :
    IsClosed {p : (ι → ℝ) × (ι → ℝ) | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ R p.1 p.2} := by
  obtain ⟨u, hu, hR⟩ := exists_continuous_utility hr hm hc
  have : {p : (ι → ℝ) × (ι → ℝ) | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ R p.1 p.2} =
      {p : (ι → ℝ) × (ι → ℝ) | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ u p.2 ≤ u p.1} := by
    ext p
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hR _ _ h1 h2).1 h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (hR _ _ h1 h2).2 h3⟩
  rw [this]
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (hu.comp continuous_snd) (hu.comp continuous_fst)))

/-- **Finitely many types give a closed family graph.** -/
theorem isClosed_graph_of_finite {K : Type*} [TopologicalSpace K] [T1Space K] [Finite K]
    {R : K → (ι → ℝ) → (ι → ℝ) → Prop} (hrat : ∀ t, Rational (R t))
    (hmono : ∀ t, MonotonePref (R t)) (hcont : ∀ t, ContinuousPref (R t)) :
    IsClosed {z : K × (ι → ℝ) × (ι → ℝ) | 0 ≤ z.2.1 ∧ 0 ≤ z.2.2 ∧ R z.1 z.2.1 z.2.2} := by
  have : {z : K × (ι → ℝ) × (ι → ℝ) | 0 ≤ z.2.1 ∧ 0 ≤ z.2.2 ∧ R z.1 z.2.1 z.2.2} =
      ⋃ t, ({t} : Set K) ×ˢ
        {p : (ι → ℝ) × (ι → ℝ) | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ R t p.1 p.2} := by
    ext ⟨t, x, y⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff]
    constructor
    · intro h; exact ⟨t, rfl, h⟩
    · rintro ⟨s, rfl, h⟩; exact h
  rw [this]
  exact isClosed_iUnion_of_finite fun t =>
    isClosed_singleton.prod (isClosed_orthant_graph (hrat t) (hmono t) (hcont t))

/-- **Aumann (1964, 1966) with finitely many preference types.** Traders form any
finite nonatomic measure space; each has one of finitely many preference types,
each rational, strongly monotone and continuous (no convexity); the type and
endowment assignment is measurable, endowments are nonnegative, integrable and
of positive aggregate. Then a Walrasian equilibrium exists, the core is
nonempty, and the core equals the set of Walrasian allocations. -/
theorem relEconomyOn_core_of_finite [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {K : Type*}
    [MetricSpace K] [Finite K] [MeasurableSpace K] [BorelSpace K]
    {R : K → (ι → ℝ) → (ι → ℝ) → Prop} (hrat : ∀ t, Rational (R t))
    (hmono : ∀ t, StronglyMonotone (R t)) (hcont : ∀ t, ContinuousPref (R t))
    {c : Ω → K × (ι → ℝ)} (hc : Measurable c) (hc0 : ∀ a, 0 ≤ (c a).2)
    (hint : Integrable (fun a => (c a).2) μ) (hagg : ∀ i, 0 < ∫ a, (c a).2 i ∂μ) :
    (∃ p x, PositivePrices p ∧ (relEconomyOn μ R hc0 hint).IsWalrasianEquilibrium p x) ∧
      (∃ x, (relEconomyOn μ R hc0 hint).InCore x) ∧
      ∀ x, (relEconomyOn μ R hc0 hint).InCore x ↔ ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧
        (relEconomyOn μ R hc0 hint).IsWalrasianEquilibrium p x :=
  have : CompactSpace K := Finite.compactSpace
  relEconomyOn_core hμ hrat hmono
    (isClosed_graph_of_finite hrat (fun t => (hmono t).monotonePref) hcont) hc hc0 hint hagg

/-! ### Witness: two types -/

/-- The two-point type space `{0, 1} ⊆ [0,1]`. -/
abbrev TwoTypes : Type := ↥({0, 1} : Set unitInterval)

/-- Traders `a ≤ 1/2` have type `0`, the others type `1`. -/
def twoType (a : ℝ) : TwoTypes :=
  if a ≤ 1 / 2 then ⟨0, by simp⟩ else ⟨1, by simp⟩

/-- Trader `a` has type `twoType a` and endowment `-log a` of each good. -/
def twoChar (a : ℝ) : TwoTypes × (Fin 2 → ℝ) := (twoType a, (logCharC a).2)

theorem measurable_twoChar : Measurable twoChar :=
  (Measurable.ite measurableSet_Iic measurable_const measurable_const).prodMk
    measurable_logCharC.snd

theorem twoType_ne : twoType 0 ≠ twoType 1 := by
  simp only [twoType]
  norm_num

/-- Type `t` has preference `uTilt t` (as a relation). -/
def twoRel (t : TwoTypes) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop := uTiltRel t.1

theorem twoChar_nonneg (a : ℝ) : 0 ≤ (twoChar a).2 := logCharC_nonneg a

theorem integrable_twoChar :
    Integrable (fun a => (twoChar a).2) (volume.restrict (Icc (0 : ℝ) 1)) :=
  integrable_logCharC

theorem integral_twoChar (i : Fin 2) : ∫ a in Icc (0 : ℝ) 1, (twoChar a).2 i = 1 :=
  integral_logCharC i

theorem continuousPref_twoRel (t : TwoTypes) : ContinuousPref (twoRel t) :=
  continuousPref_prefOf (u := uTilt t.1)
    (continuous_uTilt.comp (continuous_const.prodMk continuous_id))

theorem rational_twoRel (t : TwoTypes) : Rational (twoRel t) :=
  (represents_prefOf (uTilt t.1)).rational

theorem stronglyMonotone_twoRel (t : TwoTypes) : StronglyMonotone (twoRel t) :=
  stronglyMonotone_uTilt t.1

/-- **Witness**: population `[0,1]`, two non-convex preference types
(`uTilt 0` for `a ≤ 1/2`, `uTilt 1` otherwise), unbounded endowments `-log a`:
equilibrium exists, the core is nonempty and equals the Walrasian allocations. -/
theorem twoTypes_core :
    (∃ p x, PositivePrices p ∧ (relEconomyOn (volume.restrict (Icc (0 : ℝ) 1)) twoRel
        twoChar_nonneg integrable_twoChar).IsWalrasianEquilibrium p x) ∧
      (∃ x, (relEconomyOn (volume.restrict (Icc (0 : ℝ) 1)) twoRel twoChar_nonneg
        integrable_twoChar).InCore x) ∧
      ∀ x, (relEconomyOn (volume.restrict (Icc (0 : ℝ) 1)) twoRel twoChar_nonneg
        integrable_twoChar).InCore x ↔ ∃ p : Fin 2 → ℝ, (∀ i, 0 < p i) ∧
          (relEconomyOn (volume.restrict (Icc (0 : ℝ) 1)) twoRel twoChar_nonneg
            integrable_twoChar).IsWalrasianEquilibrium p x :=
  relEconomyOn_core_of_finite (K := TwoTypes) (R := twoRel) (c := twoChar)
    Lyapunov.nonatomic_volume_Icc rational_twoRel stronglyMonotone_twoRel
    continuousPref_twoRel measurable_twoChar twoChar_nonneg integrable_twoChar
    fun i => by rw [integral_twoChar]; exact one_pos

end DistExistence

end Econ
