/-
# Aumann (1966) for preference relations

The Aumann files so far take preferences from a family of **utility
functions** `U t`. Aumann's traders have preference **relations**. This file
states existence and core equivalence for a family of preference relations
`R t`, `t ∈ K` a Polish (complete separable metric) space, each rational, strongly monotone, with the
family's graph `{(t, x, y) | x, y ≥ 0, x ≿ₜ y}` closed. Endowments are integrable and
possibly unbounded, the population is any finite nonatomic measure space, and
no convexity is assumed.

## Main results

* `demand_congr_orthant`, `inCore_iff_of_pref_orthant`,
  `isWalrasianEquilibrium_iff_of_pref_orthant`: only preferences on the
  orthant matter for demand, the core and equilibria.
* `relEconomyOn μ R hc0 hint`: trader `a` has preference `R (c a).1` and
  endowment `(c a).2`.
* `relEconomyOn_core`: a Walrasian equilibrium exists, the core is nonempty and
  equals the set of Walrasian allocations.
* Witness `uTiltRel_logCharC_core`.

## Proof

Represent each `R t` by its canonical utility `u_{R t}(x⁺)` (MWG 3.C.1,
`Preferences.ContinuousUtility`); the closed graph makes the family jointly
continuous, and `IntegrableAllocation` applies. The two economies agree on the
orthant, so they have the same equilibria and core.

## Scope

The preference types range over a Polish space with a closed graph (for
complete, strongly monotone families this is continuity in Hildenbrand's
topology of closed convergence); the type space need not be compact
(`GE.PolishTypes`). Strong monotonicity on the closed
orthant excludes e.g. Cobb–Douglas on the boundary. Aumann (1966) allows any measurable assignment of continuous monotone
preferences, i.e. a measurable map into the (non-compact) space of such
preferences.
-/
module

public import EconLean.GE.IntegrableAllocation
public import EconLean.Preferences.ContinuousUtility

@[expose] public section

noncomputable section

namespace Econ

namespace DistExistence

open MeasureTheory Set Filter Continuum ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- Demand depends only on the preference restricted to the orthant. -/
theorem demand_congr_orthant {R R' : (ι → ℝ) → (ι → ℝ) → Prop}
    (h : ∀ x y, 0 ≤ x → 0 ≤ y → (R x y ↔ R' x y)) (p : ι → ℝ) (w : ℝ) :
    demand R p w = demand R' p w := by
  ext x
  simp only [demand, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hmax⟩
    exact ⟨hx, fun y hy => (h x y hx.1 hy.1).1 (hmax y hy)⟩
  · rintro ⟨hx, hmax⟩
    exact ⟨hx, fun y hy => (h x y hx.1 hy.1).2 (hmax y hy)⟩

/-- Equilibria depend only on preferences restricted to the orthant. -/
theorem isWalrasianEquilibrium_iff_of_pref_orthant {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {e : Ω → ι → ℝ} {he0 : ∀ a, 0 ≤ e a} {hei : Integrable e μ}
    {pr pr' : Ω → (ι → ℝ) → (ι → ℝ) → Prop}
    (h : ∀ a x y, 0 ≤ x → 0 ≤ y → (pr a x y ↔ pr' a x y)) (p : ι → ℝ) (x : Ω → ι → ℝ) :
    (ContinuumEconomy.mk μ pr e he0 hei).IsWalrasianEquilibrium p x ↔
      (ContinuumEconomy.mk μ pr' e he0 hei).IsWalrasianEquilibrium p x := by
  simp only [ContinuumEconomy.IsWalrasianEquilibrium, ContinuumEconomy.Feasible]
  constructor
  · rintro ⟨hf, hd⟩
    exact ⟨hf, hd.mono fun a ha => by rwa [← demand_congr_orthant (h a)]⟩
  · rintro ⟨hf, hd⟩
    exact ⟨hf, hd.mono fun a ha => by rwa [demand_congr_orthant (h a)]⟩

/-- The core depends only on preferences restricted to the orthant. -/
theorem inCore_iff_of_pref_orthant {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {e : Ω → ι → ℝ} {he0 : ∀ a, 0 ≤ e a} {hei : Integrable e μ}
    {pr pr' : Ω → (ι → ℝ) → (ι → ℝ) → Prop}
    (h : ∀ a x y, 0 ≤ x → 0 ≤ y → (pr a x y ↔ pr' a x y)) (x : Ω → ι → ℝ) :
    (ContinuumEconomy.mk μ pr e he0 hei).InCore x ↔
      (ContinuumEconomy.mk μ pr' e he0 hei).InCore x := by
  have key : ∀ (q q' : Ω → (ι → ℝ) → (ι → ℝ) → Prop),
      (∀ a x y, 0 ≤ x → 0 ≤ y → (q a x y ↔ q' a x y)) →
      (ContinuumEconomy.mk μ q e he0 hei).InCore x →
      (ContinuumEconomy.mk μ q' e he0 hei).InCore x := by
    intro q q' hq ⟨hf, hnb⟩
    refine ⟨hf, fun S ⟨hS, hSpos, y, hyint, hy, hsum⟩ => hnb S ⟨hS, hSpos, y, hyint, ?_, hsum⟩⟩
    filter_upwards [hy, hf.2.1] with a ha hx0 haS
    obtain ⟨hy0, hP⟩ := ha haS
    refine ⟨hy0, (hq a _ _ hy0 hx0).2 hP.1, fun h' => hP.2 ((hq a _ _ hx0 hy0).1 h')⟩
  exact ⟨key pr pr' h, key pr' pr fun a x y hx hy => (h a x y hx hy).symm⟩

/-- The economy on `(Ω, μ)` in which trader `a` has the preference relation
`R (c a).1` and endowment `(c a).2`. -/
def relEconomyOn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {K : Type*}
    (R : K → (ι → ℝ) → (ι → ℝ) → Prop) {c : Ω → K × (ι → ℝ)} (hc0 : ∀ a, 0 ≤ (c a).2)
    (hint : Integrable (fun a => (c a).2) μ) : ContinuumEconomy Ω ι :=
  ContinuumEconomy.mk μ (fun a => R (c a).1) (fun a => (c a).2) hc0 hint

/-- **Aumann (1964, 1966) for preference relations**, special case: the types
range over a Polish (complete separable metric) space `K`, every `R t` is rational and strongly
monotone, and the graph `{(t, x, y) | x, y ≥ 0, x ≿ₜ y}` is closed. On every
finite nonatomic population with measurable characteristics, integrable
(possibly unbounded) endowments and `∫ e dμ ≫ 0`, a Walrasian equilibrium with
`p ≫ 0` exists, the core is nonempty, and the core equals the set of Walrasian
allocations. No convexity is assumed. Strong monotonicity is required on the
whole orthant, boundary included, which excludes Cobb–Douglas-type preferences
covered by Hildenbrand's (1974) interior-monotonicity theorem. -/
theorem relEconomyOn_core [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {K : Type*}
    [MetricSpace K] [SecondCountableTopology K] [CompleteSpace K]
    [MeasurableSpace K] [BorelSpace K]
    {R : K → (ι → ℝ) → (ι → ℝ) → Prop} (hrat : ∀ t, Rational (R t))
    (hmono : ∀ t, StronglyMonotone (R t))
    (hcl : IsClosed {z : K × (ι → ℝ) × (ι → ℝ) | 0 ≤ z.2.1 ∧ 0 ≤ z.2.2 ∧ R z.1 z.2.1 z.2.2})
    {c : Ω → K × (ι → ℝ)} (hc : Measurable c) (hc0 : ∀ a, 0 ≤ (c a).2)
    (hint : Integrable (fun a => (c a).2) μ) (hagg : ∀ i, 0 < ∫ a, (c a).2 i ∂μ) :
    (∃ p x, PositivePrices p ∧ (relEconomyOn μ R hc0 hint).IsWalrasianEquilibrium p x) ∧
      (∃ x, (relEconomyOn μ R hc0 hint).InCore x) ∧
      ∀ x, (relEconomyOn μ R hc0 hint).InCore x ↔ ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧
        (relEconomyOn μ R hc0 hint).IsWalrasianEquilibrium p x := by
  have hcp := continuousPref_of_isClosed_graph hcl
  set U : K → (ι → ℝ) → ℝ := fun t x => diagUtility (R t) (posVec x) with hUdef
  have hU : Continuous (Function.uncurry U) :=
    continuous_diagUtility_family hrat (fun t => (hmono t).monotonePref) hcl
  have hmU : ∀ t, StronglyMonotone (prefOf (U t)) := fun t =>
    stronglyMonotone_prefOf_diagUtility (hrat t) (hmono t) (hcp t)
  have hagree : ∀ a x y, 0 ≤ x → 0 ≤ y →
      (prefOf (U (c a).1) x y ↔ R (c a).1 x y) := by
    intro a x y hx hy
    simp only [hUdef, prefOf, posVec_of_nonneg hx, posVec_of_nonneg hy]
    exact (R_iff_diagUtility_le (hrat _) (hmono _).monotonePref (hcp _) hx hy).symm
  have hWE := fun p x => isWalrasianEquilibrium_iff_of_pref_orthant (μ := μ)
    (e := fun a => (c a).2) (he0 := hc0) (hei := hint) hagree p x
  have hCore := fun x => inCore_iff_of_pref_orthant (μ := μ)
    (e := fun a => (c a).2) (he0 := hc0) (hei := hint) hagree x
  obtain ⟨p, x, hp, hx⟩ :=
    exists_isWalrasianEquilibrium_charEconomyOn hμ hU hmU hc hc0 hint hagg
  obtain ⟨-, hiff⟩ := charEconomyOn_core hμ hU hmU hc hc0 hint hagg
  refine ⟨⟨p, x, hp, (hWE p x).1 hx⟩, ⟨x, ((hWE p x).1 hx).inCore⟩, fun y => ?_⟩
  exact (hCore y).symm.trans ((hiff y).trans ⟨fun ⟨q, hq, h⟩ => ⟨q, hq, (hWE q y).1 h⟩,
    fun ⟨q, hq, h⟩ => ⟨q, hq, (hWE q y).2 h⟩⟩)

/-! ### Witness -/

/-- The non-convex preference relations `x ≿ₜ y ⟺ uTilt t y ≤ uTilt t x`,
given as a family of relations. -/
def uTiltRel (t : unitInterval) (x y : Fin 2 → ℝ) : Prop := uTilt t y ≤ uTilt t x

theorem isClosed_uTiltRel_graph :
    IsClosed {z : unitInterval × (Fin 2 → ℝ) × (Fin 2 → ℝ) |
      0 ≤ z.2.1 ∧ 0 ≤ z.2.2 ∧ uTiltRel z.1 z.2.1 z.2.2} := by
  have h1 : Continuous fun z : unitInterval × (Fin 2 → ℝ) × (Fin 2 → ℝ) => uTilt z.1 z.2.2 :=
    continuous_uTilt.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have h2 : Continuous fun z : unitInterval × (Fin 2 → ℝ) × (Fin 2 → ℝ) => uTilt z.1 z.2.1 :=
    continuous_uTilt.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  exact (isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
    ((isClosed_le continuous_const (continuous_snd.comp continuous_snd)).inter
      (isClosed_le h1 h2))

/-- **Witness**: Aumann's population `[0,1]`, trader `a` with the non-convex
preference relation `uTiltRel a` and `-log a` of both goods (unbounded): an
equilibrium exists, the core is nonempty and equals the Walrasian allocations. -/
theorem uTiltRel_logCharC_core :
    (∃ p x, PositivePrices p ∧ (relEconomyOn (volume.restrict (Icc (0 : ℝ) 1)) uTiltRel
        logCharC_nonneg integrable_logCharC).IsWalrasianEquilibrium p x) ∧
      (∃ x, (relEconomyOn (volume.restrict (Icc (0 : ℝ) 1)) uTiltRel logCharC_nonneg
        integrable_logCharC).InCore x) ∧
      ∀ x, (relEconomyOn (volume.restrict (Icc (0 : ℝ) 1)) uTiltRel logCharC_nonneg
        integrable_logCharC).InCore x ↔ ∃ p : Fin 2 → ℝ, (∀ i, 0 < p i) ∧
          (relEconomyOn (volume.restrict (Icc (0 : ℝ) 1)) uTiltRel logCharC_nonneg
            integrable_logCharC).IsWalrasianEquilibrium p x :=
  relEconomyOn_core Lyapunov.nonatomic_volume_Icc
    (fun t => (represents_prefOf (uTilt t)).rational) stronglyMonotone_uTilt
    isClosed_uTiltRel_graph measurable_logCharC logCharC_nonneg integrable_logCharC
    fun i => by rw [integral_logCharC]; exact one_pos

end DistExistence

end Econ
