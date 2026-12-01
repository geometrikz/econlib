/-
# Aumann (1964, 1966) for an arbitrary measurable assignment of preferences

Aumann's traders have arbitrary continuous, strongly monotone preference
relations `≿ₐ`, subject only to a measurability condition. Earlier files need
the preferences to come from a fixed family `R t`, `t ∈ K`, with closed graph in
`(t, x, y)`. Here no family is fixed: trader `a` has any rational, strongly
monotone, continuous `≿ₐ`, and the assignment need only be measurable in the
weak sense that `{a | x ≿ₐ y}` is measurable for every pair of bundles `x, y ≥ 0` (implied
by Aumann's joint measurability of `{(a, x, y) | x ≻ₐ y}`, and equivalent to it
for continuous complete preferences). Preferences are complete and transitive
(`Rational`, the MWG/Hildenbrand convention).

## Main results

* `measurable_continuousMap_of_eval`: a map into `C(ℝ^ι, ℝ)` (compact-open
  Borel σ-algebra) is measurable when every evaluation is.
* `prefUtil`: the canonical utility `x ↦ u_{≿}(x⁺)` (MWG 3.C.1) as a
  continuous map.
* `measurable_prefUtil`: the canonical utilities of a measurable assignment form
  a measurable map into `C(ℝ^ι, ℝ)`.
* `prefEconomy_core`: existence of a Walrasian equilibrium with `p ≫ 0`,
  nonempty core, and core = Walrasian allocations.
* Witness `prefEconomy_witness_core`: types jump at `a = 1/2` (no continuous
  dependence on the trader), non-convex preferences, unbounded endowments. The
  hypotheses are checked directly on the relations, with no type space; the
  same economy is also reachable from `relEconomyOn_core` by choosing
  `K = [0,1]` and the type map `jumpType`, as any concrete example is.

## Proof

Represent each `≿ₐ` by its canonical utility; measurability passes from the
relations to the utilities through the level sets `{a | u_a(x) ≤ s} =
{a | s·𝟙 ≿ₐ x⁺}`, and from evaluations to the map into `C(ℝ^ι, ℝ)` by
Mathlib's `ContinuousMap.measurable_iff_eval`. Apply `utilEconomy_core` and transfer back on the
orthant.
-/
module

public import EconLean.GE.PreferenceSpace
public import EconLean.GE.AumannRelations
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

noncomputable section

namespace Econ

namespace DistExistence

open MeasureTheory Set Filter Continuum ProbabilityTheory TopologicalSpace Metric

variable {ι : Type*} [Fintype ι]

/-- **Measurability into `C(ℝ^ι, ℝ)` from evaluations** (Mathlib's
`ContinuousMap.measurable_iff_eval`). -/
theorem measurable_continuousMap_of_eval {Ω : Type*} [MeasurableSpace Ω]
    {u : Ω → C(ι → ℝ, ℝ)} (h : ∀ x, Measurable fun a => u a x) : Measurable u :=
  ContinuousMap.measurable_iff_eval.2 h

theorem continuous_diagUtility_posVec {R : (ι → ℝ) → (ι → ℝ) → Prop} (h : Rational R)
    (hm : MonotonePref R) (hc : ContinuousPref R) :
    Continuous fun x => diagUtility R (posVec x) := by
  refine continuous_of_levels (fun x => (diagUtility_spec h hm hc (posVec_nonneg x)).1)
    (fun s hs => ?_) fun s hs => ?_
  · have : {x : ι → ℝ | diagUtility R (posVec x) ≤ s} =
        posVec ⁻¹' {y | 0 ≤ y ∧ R (diag s) y} := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, posVec_nonneg x, true_and]
      exact diagUtility_le_iff h hm hc (posVec_nonneg x) hs
    rw [this]
    exact (hc (diag s) (diag_nonneg hs)).2.preimage continuous_posVec
  · have : {x : ι → ℝ | s ≤ diagUtility R (posVec x)} =
        posVec ⁻¹' {y | 0 ≤ y ∧ R y (diag s)} := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, posVec_nonneg x, true_and]
      exact le_diagUtility_iff h hm hc (posVec_nonneg x) hs
    rw [this]
    exact (hc (diag s) (diag_nonneg hs)).1.preimage continuous_posVec

/-- The canonical utility `x ↦ u_{≿}(x⁺)` of a rational, monotone, continuous
preference, as an element of `C(ℝ^ι, ℝ)`. -/
def prefUtil {R : (ι → ℝ) → (ι → ℝ) → Prop} (h : Rational R) (hm : MonotonePref R)
    (hc : ContinuousPref R) : C(ι → ℝ, ℝ) :=
  ⟨fun x => diagUtility R (posVec x), continuous_diagUtility_posVec h hm hc⟩

theorem prefUtil_apply {R : (ι → ℝ) → (ι → ℝ) → Prop} (h : Rational R) (hm : MonotonePref R)
    (hc : ContinuousPref R) (x : ι → ℝ) : prefUtil h hm hc x = diagUtility R (posVec x) := rfl

/-- The canonical utility represents the preference on the orthant. -/
theorem prefOf_prefUtil_iff {R : (ι → ℝ) → (ι → ℝ) → Prop} (h : Rational R)
    (hm : MonotonePref R) (hc : ContinuousPref R) {x y : ι → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    prefOf (prefUtil h hm hc) x y ↔ R x y := by
  simp only [prefOf, prefUtil_apply, posVec_of_nonneg hx, posVec_of_nonneg hy]
  exact (R_iff_diagUtility_le h hm hc hx hy).symm

/-- **Measurable preferences have measurable canonical utilities**: if
`{a | x ≿ₐ y}` is measurable for all bundles `x, y ≥ 0`, then `a ↦ u_{≿ₐ}` is a measurable
map into `C(ℝ^ι, ℝ)`. -/
theorem measurable_prefUtil {Ω : Type*} [MeasurableSpace Ω]
    {R : Ω → (ι → ℝ) → (ι → ℝ) → Prop} (h : ∀ a, Rational (R a))
    (hm : ∀ a, MonotonePref (R a)) (hc : ∀ a, ContinuousPref (R a))
    (hR : ∀ x y, 0 ≤ x → 0 ≤ y → MeasurableSet {a | R a x y}) :
    Measurable fun a => prefUtil (h a) (hm a) (hc a) := by
  refine measurable_continuousMap_of_eval fun x => measurable_of_Iic fun s => ?_
  by_cases hs : 0 ≤ s
  · have : (fun a => prefUtil (h a) (hm a) (hc a) x) ⁻¹' Iic s = {a | R a (diag s) (posVec x)} := by
      ext a
      simp only [mem_preimage, mem_Iic, prefUtil_apply, mem_ofPred_eq]
      exact diagUtility_le_iff (h a) (hm a) (hc a) (posVec_nonneg x) hs
    rw [this]
    exact hR _ _ (diag_nonneg hs) (posVec_nonneg x)
  · have : (fun a => prefUtil (h a) (hm a) (hc a) x) ⁻¹' Iic s = ∅ := by
      ext a
      simp only [mem_preimage, mem_Iic, prefUtil_apply, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.1 hs)
        (diagUtility_spec (h a) (hm a) (hc a) (posVec_nonneg x)).1
    rw [this]
    exact MeasurableSet.empty

/-- The economy in which trader `a` has preference `R a` and endowment `e a`. -/
def prefEconomy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : Ω → (ι → ℝ) → (ι → ℝ) → Prop) {e : Ω → ι → ℝ} (he0 : ∀ a, 0 ≤ e a)
    (hei : Integrable e μ) : ContinuumEconomy Ω ι :=
  ContinuumEconomy.mk μ R e he0 hei

/-- **Aumann (1964, 1966) for an arbitrary measurable assignment of preferences.**
On a finite nonatomic population, trader `a` has a rational, strongly monotone,
continuous preference `≿ₐ` (no convexity, no parametrized family), with
`{a | x ≿ₐ y}` measurable for all bundles `x, y ≥ 0`, and an endowment `e a ≥ 0`,
measurable and integrable with `∫ e ≫ 0`. Then a Walrasian equilibrium with
`p ≫ 0` exists, the core is nonempty, and the core equals the set of Walrasian
allocations. -/
theorem prefEconomy_core [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {R : Ω → (ι → ℝ) → (ι → ℝ) → Prop}
    (hrat : ∀ a, Rational (R a)) (hsm : ∀ a, StronglyMonotone (R a))
    (hc : ∀ a, ContinuousPref (R a))
    (hR : ∀ x y, 0 ≤ x → 0 ≤ y → MeasurableSet {a | R a x y})
    {e : Ω → ι → ℝ} (he : Measurable e) (he0 : ∀ a, 0 ≤ e a) (hei : Integrable e μ)
    (hagg : ∀ i, 0 < ∫ a, e a i ∂μ) :
    (∃ p x, PositivePrices p ∧ (prefEconomy μ R he0 hei).IsWalrasianEquilibrium p x) ∧
      (∃ x, (prefEconomy μ R he0 hei).InCore x) ∧
      ∀ x, (prefEconomy μ R he0 hei).InCore x ↔ ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧
        (prefEconomy μ R he0 hei).IsWalrasianEquilibrium p x := by
  have hm : ∀ a, MonotonePref (R a) := fun a => (hsm a).monotonePref
  set u : Ω → C(ι → ℝ, ℝ) := fun a => prefUtil (hrat a) (hm a) (hc a) with hu
  have hum : Measurable u := measurable_prefUtil hrat hm hc hR
  have husm : ∀ a, StronglyMonotone (prefOf (u a)) := fun a =>
    stronglyMonotone_prefOf_diagUtility (hrat a) (hsm a) (hc a)
  have hagree : ∀ a x y, 0 ≤ x → 0 ≤ y → (prefOf (u a) x y ↔ R a x y) :=
    fun a x y hx hy => prefOf_prefUtil_iff (hrat a) (hm a) (hc a) hx hy
  have hWE := fun p x => isWalrasianEquilibrium_iff_of_pref_orthant (μ := μ)
    (e := e) (he0 := he0) (hei := hei) hagree p x
  have hCore := fun x => inCore_iff_of_pref_orthant (μ := μ)
    (e := e) (he0 := he0) (hei := hei) hagree x
  obtain ⟨⟨p, x, hp, hx⟩, -, hiff⟩ := utilEconomy_core hμ hum husm he he0 hei hagg
  refine ⟨⟨p, x, hp, (hWE p x).1 hx⟩, ⟨x, ((hWE p x).1 hx).inCore⟩, fun y => ?_⟩
  exact (hCore y).symm.trans ((hiff y).trans ⟨fun ⟨q, hq, h⟩ => ⟨q, hq, (hWE q y).1 h⟩,
    fun ⟨q, hq, h⟩ => ⟨q, hq, (hWE q y).2 h⟩⟩)

/-! ### Witness: types that jump -/

/-- Trader `a`'s type: `fract (2a)` clamped to `[0,1]`; it jumps from `≈1` to `0`
at `a = 1/2`. -/
def jumpType (a : ℝ) : unitInterval := idType (Int.fract (2 * a))

theorem measurable_jumpType : Measurable jumpType :=
  measurable_idType.comp ((measurable_const.mul measurable_id).fract)

/-- Trader `a` has the non-convex, strongly monotone utility `uTilt (jumpType a)`. -/
def jumpPref (a : ℝ) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop := prefOf (uTilt (jumpType a))

theorem measurableSet_jumpPref (x y : Fin 2 → ℝ) : MeasurableSet {a | jumpPref a x y} := by
  have hm : ∀ z : Fin 2 → ℝ, Measurable fun a => uTilt (jumpType a) z := fun z =>
    continuous_uTilt.measurable.comp (measurable_jumpType.prodMk measurable_const)
  exact measurableSet_le (hm y) (hm x)

theorem measurable_logEndowC : Measurable logEndowC :=
  measurable_snd.comp measurable_logCharC

/-- **Witness**: traders `a ∈ [0,1]` with the non-convex utility
`uTilt (fract (2a))`, which jumps at `a = 1/2`, and `-log a` of each good
(unbounded): an equilibrium exists, the core is nonempty, and the core equals
the set of Walrasian allocations. -/
theorem prefEconomy_witness_core :
    (∃ p x, PositivePrices p ∧ (prefEconomy (volume.restrict (Icc (0 : ℝ) 1)) jumpPref
        (fun a => logCharC_nonneg a) integrable_logCharC).IsWalrasianEquilibrium p x) ∧
      (∃ x, (prefEconomy (volume.restrict (Icc (0 : ℝ) 1)) jumpPref
        (fun a => logCharC_nonneg a) integrable_logCharC).InCore x) ∧
      ∀ x, (prefEconomy (volume.restrict (Icc (0 : ℝ) 1)) jumpPref
        (fun a => logCharC_nonneg a) integrable_logCharC).InCore x ↔
          ∃ p : Fin 2 → ℝ, (∀ i, 0 < p i) ∧
            (prefEconomy (volume.restrict (Icc (0 : ℝ) 1)) jumpPref
              (fun a => logCharC_nonneg a) integrable_logCharC).IsWalrasianEquilibrium p x :=
  prefEconomy_core (R := jumpPref) (e := fun a => (logCharC a).2)
    Lyapunov.nonatomic_volume_Icc (fun a => (represents_prefOf _).rational)
    (fun a => stronglyMonotone_uTilt _)
    (fun a => continuousPref_prefOf (continuous_uTilt.comp (Continuous.prodMk_right _)))
    (fun x y _ _ => measurableSet_jumpPref x y) measurable_logEndowC (fun a => logCharC_nonneg a) integrable_logCharC
    fun i => by rw [integral_logCharC]; exact one_pos

end DistExistence

end Econ
