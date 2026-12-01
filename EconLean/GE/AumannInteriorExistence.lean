/-
# Aumann's existence theorem for Cobb–Douglas-type preferences

`GE.AumannRelations` proves existence and core equivalence for **strongly
monotone** preference relations, which rules out Cobb–Douglas. Here preferences
need only be strictly monotone in the interior (`InteriorStronglyMonotone`)
with every interior bundle beating every boundary bundle (`BoundaryWorse`).

## Main results

* `relEconomyOn_interior_core`: for a Polish (complete separable metric) family of rational,
  continuous (closed graph) relations of this kind, on any finite nonatomic
  population with measurable characteristics, integrable (possibly unbounded)
  endowments and `∫ e ≫ 0`: a Walrasian equilibrium with `p ≫ 0` exists, the
  core is nonempty, and the core equals the set of Walrasian allocations.
* Witness `cdTilt_logCharC_core`: types `t ∈ [0,1]` with utility
  `x₀ x₁ (1 + t x₀)` (Cobb–Douglas-like, not strongly monotone) and unbounded
  endowments `-log a`.

## Proof

Represent `≿ₜ` by its canonical utility (MWG 3.C.1). The utility family is
monotone and has the free-good property (`freeGoodImproves_of_interior`), so the
perturbation-limit existence theorem
`exists_isWalrasianEquilibrium_charEconomyOn_of_monotone` applies; core
equivalence is `inCore_iff_of_interior_agg`. The two economies agree on the orthant.
-/
module

public import EconLean.GE.AumannRelations
public import EconLean.GE.AumannInterior

@[expose] public section

noncomputable section

namespace Econ

namespace DistExistence

open MeasureTheory Set Filter Continuum ProbabilityTheory

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem interiorStronglyMonotone_congr {R R' : (ι → ℝ) → (ι → ℝ) → Prop}
    (h : ∀ x y, 0 ≤ x → 0 ≤ y → (R x y ↔ R' x y)) (hR : InteriorStronglyMonotone R) :
    InteriorStronglyMonotone R' := by
  intro x y hx hxy hne
  have hx0 : 0 ≤ x := fun i => (hx i).le
  have hy0 : 0 ≤ y := hx0.trans hxy
  obtain ⟨h1, h2⟩ := hR x y hx hxy hne
  exact ⟨(h y x hy0 hx0).1 h1, fun h' => h2 ((h x y hx0 hy0).2 h')⟩

omit [Fintype ι] in
theorem boundaryWorse_congr {R R' : (ι → ℝ) → (ι → ℝ) → Prop}
    (h : ∀ x y, 0 ≤ x → 0 ≤ y → (R x y ↔ R' x y)) (hR : BoundaryWorse R) :
    BoundaryWorse R' := by
  intro x y hx hb hy
  have hy0 : 0 ≤ y := fun i => (hy i).le
  obtain ⟨h1, h2⟩ := hR x y hx hb hy
  exact ⟨(h y x hy0 hx).1 h1, fun h' => h2 ((h x y hx hy0).2 h')⟩

/-- **Aumann (1964, 1966) for Cobb–Douglas-type preference relations.** Types
range over a Polish (complete separable metric) space `K`; each `≿ₜ` is rational, strictly monotone
in the interior, ranks interior bundles above boundary ones, and the graph
`{(t, x, y) | x, y ≥ 0, x ≿ₜ y}` is closed. On a finite nonatomic population
with measurable characteristics, nonnegative integrable endowments and
`∫ e ≫ 0`, a Walrasian equilibrium with `p ≫ 0` exists, the core is nonempty,
and the core equals the set of Walrasian allocations. (`Rational` is asked on
all of `ℝ^ι`; only the orthant matters, see `relEconomyOn` and the orthant
congruence lemmas.) -/
theorem relEconomyOn_interior_core [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {K : Type*}
    [MetricSpace K] [SecondCountableTopology K] [CompleteSpace K]
    [MeasurableSpace K] [BorelSpace K]
    {R : K → (ι → ℝ) → (ι → ℝ) → Prop} (hrat : ∀ t, Rational (R t))
    (hism : ∀ t, InteriorStronglyMonotone (R t)) (hbw : ∀ t, BoundaryWorse (R t))
    (hcl : IsClosed {z : K × (ι → ℝ) × (ι → ℝ) | 0 ≤ z.2.1 ∧ 0 ≤ z.2.2 ∧ R z.1 z.2.1 z.2.2})
    {c : Ω → K × (ι → ℝ)} (hc : Measurable c) (hc0 : ∀ a, 0 ≤ (c a).2)
    (hint : Integrable (fun a => (c a).2) μ) (hagg : ∀ i, 0 < ∫ a, (c a).2 i ∂μ) :
    (∃ p x, PositivePrices p ∧ (relEconomyOn μ R hc0 hint).IsWalrasianEquilibrium p x) ∧
      (∃ x, (relEconomyOn μ R hc0 hint).InCore x) ∧
      ∀ x, (relEconomyOn μ R hc0 hint).InCore x ↔ ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧
        (relEconomyOn μ R hc0 hint).IsWalrasianEquilibrium p x := by
  have hm : ∀ t, MonotonePref (R t) := fun t => monotonePref_of_interior (hism t) (hbw t)
  have hcp := continuousPref_of_isClosed_graph hcl
  set U : K → (ι → ℝ) → ℝ := fun t x => diagUtility (R t) (posVec x) with hUdef
  have hU : Continuous (Function.uncurry U) := continuous_diagUtility_family hrat hm hcl
  have hUt : ∀ t, Continuous (U t) := fun t => hU.comp (Continuous.prodMk_right t)
  have hag : ∀ t x y, 0 ≤ x → 0 ≤ y → (R t x y ↔ prefOf (U t) x y) := by
    intro t x y hx hy
    simp only [hUdef, prefOf, posVec_of_nonneg hx, posVec_of_nonneg hy]
    exact R_iff_diagUtility_le (hrat t) (hm t) (hcp t) hx hy
  have hismU : ∀ t, InteriorStronglyMonotone (prefOf (U t)) := fun t =>
    interiorStronglyMonotone_congr (hag t) (hism t)
  have hbwU : ∀ t, BoundaryWorse (prefOf (U t)) := fun t => boundaryWorse_congr (hag t) (hbw t)
  have hmU : ∀ t, MonotonePref (prefOf (U t)) := fun t =>
    monotonePref_of_interior (hismU t) (hbwU t)
  have hfree : ∀ t, FreeGoodImproves (U t) := fun t =>
    freeGoodImproves_of_interior (hUt t) (hismU t) (hbwU t)
  have hagree : ∀ a x y, 0 ≤ x → 0 ≤ y → (prefOf (U (c a).1) x y ↔ R (c a).1 x y) :=
    fun a x y hx hy => (hag _ x y hx hy).symm
  have hWE := fun p x => isWalrasianEquilibrium_iff_of_pref_orthant (μ := μ)
    (e := fun a => (c a).2) (he0 := hc0) (hei := hint) hagree p x
  have hCore := fun x => inCore_iff_of_pref_orthant (μ := μ)
    (e := fun a => (c a).2) (he0 := hc0) (hei := hint) hagree x
  obtain ⟨p, x, hp, hx⟩ :=
    exists_isWalrasianEquilibrium_charEconomyOn_of_monotone hμ hU hmU hfree hc hc0 hint hagg
  refine ⟨⟨p, x, hp, (hWE p x).1 hx⟩, ⟨x, ((hWE p x).1 hx).inCore⟩, fun y => ?_⟩
  set E := charEconomyOn μ U hc0 hint with hE
  have hfin : IsFiniteMeasure E.μ := ‹IsFiniteMeasure μ›
  have hR : MeasurableSet {q : Ω × (ι → ℝ) × (ι → ℝ) | P (E.pref q.1) q.2.1 q.2.2} := by
    have hmeas : ∀ j : Ω × (ι → ℝ) × (ι → ℝ) → (ι → ℝ), Measurable j →
        Measurable fun q : Ω × (ι → ℝ) × (ι → ℝ) => U (c q.1).1 (j q) := fun j hj =>
      hU.measurable.comp (((measurable_fst.comp hc).comp measurable_fst).prodMk hj)
    have h1 := hmeas _ (measurable_fst.comp measurable_snd)
    have h2 := hmeas _ (measurable_snd.comp measurable_snd)
    exact (measurableSet_le h2 h1).inter (measurableSet_le h1 h2).compl
  have he : ∀ i, 0 < (∫ a, E.endow a ∂E.μ) i := by
    intro i
    rw [eval_integral (fun j => E.endow_integrable.eval j)]
    exact hagg i
  have hiff := ContinuumEconomy.inCore_iff_of_interior_agg (E := E) hμ he
    (ae_of_all _ fun a => (represents_prefOf _).rational) (ae_of_all _ fun a => hismU _)
    (ae_of_all _ fun a => hbwU _) (ae_of_all _ fun a => continuousPref_prefOf (hUt _)) hR y
  exact (hCore y).symm.trans (hiff.trans ⟨fun ⟨q, hq, h⟩ => ⟨q, hq, (hWE q y).1 h⟩,
    fun ⟨q, hq, h⟩ => ⟨q, hq, (hWE q y).2 h⟩⟩)

/-! ### Witness: a Cobb–Douglas-like family with unbounded endowments -/

/-- Type `t ∈ [0,1]` has utility `x₀ x₁ (1 + t x₀)`. -/
def cdTilt (t : unitInterval) (x : Fin 2 → ℝ) : ℝ := x 0 * x 1 * (1 + (t : ℝ) * x 0)

/-- The corresponding preference relations. -/
def cdRel (t : unitInterval) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop := prefOf (cdTilt t)

theorem continuous_cdTilt : Continuous (Function.uncurry cdTilt) := by
  unfold cdTilt Function.uncurry
  fun_prop

theorem interiorStronglyMonotone_cdRel (t : unitInterval) :
    InteriorStronglyMonotone (cdRel t) := by
  intro x y hx hxy hne
  have hx0 := hx 0
  have hx1 := hx 1
  have hprod : x 0 * x 1 < y 0 * y 1 := by
    by_cases h0 : x 0 < y 0
    · nlinarith [hxy 1]
    · have he0 : x 0 = y 0 := le_antisymm (hxy 0) (not_lt.1 h0)
      have h1 : x 1 < y 1 := by
        refine lt_of_le_of_ne (hxy 1) fun he1 => hne (funext fun i => ?_)
        fin_cases i
        · exact he0
        · exact he1
      rw [← he0]
      exact mul_lt_mul_of_pos_left h1 hx0
  have ht := t.2.1
  have hc : 1 + (t : ℝ) * x 0 ≤ 1 + (t : ℝ) * y 0 := by nlinarith [hxy 0]
  have hcpos : 0 < 1 + (t : ℝ) * x 0 := by nlinarith
  have hlt : cdTilt t x < cdTilt t y := by
    unfold cdTilt
    calc x 0 * x 1 * (1 + (t : ℝ) * x 0) < y 0 * y 1 * (1 + (t : ℝ) * x 0) :=
          mul_lt_mul_of_pos_right hprod hcpos
      _ ≤ y 0 * y 1 * (1 + (t : ℝ) * y 0) :=
          mul_le_mul_of_nonneg_left hc (by nlinarith [mul_pos hx0 hx1])
  exact ⟨hlt.le, not_le.2 hlt⟩

theorem boundaryWorse_cdRel (t : unitInterval) : BoundaryWorse (cdRel t) := by
  intro x y hx ⟨i, hi⟩ hy
  have hx0 : x 0 * x 1 = 0 := by
    fin_cases i
    · simp only [Fin.zero_eta] at hi; rw [hi, zero_mul]
    · simp only [Fin.mk_one] at hi; rw [hi, mul_zero]
  have ht := t.2.1
  have hlt : cdTilt t x < cdTilt t y := by
    unfold cdTilt
    rw [hx0, zero_mul]
    have := hy 0
    exact mul_pos (mul_pos (hy 0) (hy 1)) (by nlinarith)
  exact ⟨hlt.le, not_le.2 hlt⟩

theorem rational_cdRel (t : unitInterval) : Rational (cdRel t) := (represents_prefOf _).rational

theorem isClosed_cdRel_graph :
    IsClosed {z : unitInterval × (Fin 2 → ℝ) × (Fin 2 → ℝ) |
      0 ≤ z.2.1 ∧ 0 ≤ z.2.2 ∧ cdRel z.1 z.2.1 z.2.2} := by
  have h1 : Continuous fun z : unitInterval × (Fin 2 → ℝ) × (Fin 2 → ℝ) => cdTilt z.1 z.2.2 :=
    continuous_cdTilt.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have h2 : Continuous fun z : unitInterval × (Fin 2 → ℝ) × (Fin 2 → ℝ) => cdTilt z.1 z.2.1 :=
    continuous_cdTilt.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  exact (isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
    ((isClosed_le continuous_const (continuous_snd.comp continuous_snd)).inter
      (isClosed_le h1 h2))

/-- The witness preferences are not strongly monotone: on the boundary more of a
good does not help. -/
theorem not_stronglyMonotone_cdRel (t : unitInterval) : ¬ StronglyMonotone (cdRel t) := by
  intro hm
  have h := hm 0 ![1, 0] le_rfl (fun i => by fin_cases i <;> simp) (fun he => by
    have := congrFun he 0
    simp at this)
  exact h.2 (by simp [cdRel, cdTilt, prefOf])

/-- The family is genuinely heterogeneous: types `0` and `1` rank `(1, 5/2)` and
`(2, 1)` differently. -/
theorem cdRel_zero_ne_one : cdRel 0 ≠ cdRel 1 := by
  intro h
  have h1 := congrFun (congrFun h ![1, 5 / 2]) ![2, 1]
  simp only [cdRel, cdTilt, prefOf, eq_iff_iff] at h1
  norm_num at h1

/-- **Witness**: traders `a ∈ [0,1]` of type `a` (utility `x₀ x₁ (1 + a x₀)`,
not strongly monotone) owning `-log a` of each good (unbounded): an equilibrium
exists, the core is nonempty, and it equals the set of Walrasian allocations. -/
theorem cdTilt_logCharC_core :
    (∃ p x, PositivePrices p ∧ (relEconomyOn (volume.restrict (Icc (0 : ℝ) 1)) cdRel
        logCharC_nonneg integrable_logCharC).IsWalrasianEquilibrium p x) ∧
      (∃ x, (relEconomyOn (volume.restrict (Icc (0 : ℝ) 1)) cdRel logCharC_nonneg
        integrable_logCharC).InCore x) ∧
      ∀ x, (relEconomyOn (volume.restrict (Icc (0 : ℝ) 1)) cdRel logCharC_nonneg
        integrable_logCharC).InCore x ↔ ∃ p : Fin 2 → ℝ, (∀ i, 0 < p i) ∧
          (relEconomyOn (volume.restrict (Icc (0 : ℝ) 1)) cdRel logCharC_nonneg
            integrable_logCharC).IsWalrasianEquilibrium p x :=
  relEconomyOn_interior_core (K := unitInterval) (R := cdRel)
    (c := logCharC) Lyapunov.nonatomic_volume_Icc rational_cdRel
    interiorStronglyMonotone_cdRel boundaryWorse_cdRel isClosed_cdRel_graph measurable_logCharC
    logCharC_nonneg integrable_logCharC fun i => by rw [integral_logCharC]; exact one_pos

end DistExistence

end Econ
