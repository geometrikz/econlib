/-
# Convexity cannot be dropped for non-transitive preferences

`GE.OpenGraphAllocation` proves existence of equilibrium allocations on a
nonatomic population when strict preferences have an open graph, are
irreflexive, monotone and have **convex** upper sections. For transitive
preferences, nonatomicity makes convexity unnecessary (Aumann 1966; Schmeidler
1969; earlier files). This file shows that without transitivity it cannot be
dropped: all the other hypotheses hold, yet demand is empty at every price, so
no population of traders, atomless or not, has an equilibrium.

## Main results

* `neQ y x :⟺ y ≠ x`: the strict relation "every other bundle is better". Its
  graph is open (jointly in any type parameter, `isOpen_neQ`), it is irreflexive
  (`irrefl_neQ`) and monotone (`mono_neQ`), but its upper sections are not
  convex (`not_convex_neQ`).
* `neQ_no_maximal`: at any prices in the simplex and positive wealth, every
  affordable bundle has a strictly better affordable bundle.
* `neQ_no_equilibriumAllocation`: for any nonzero measure space of traders and
  any strictly positive endowments there are no prices and no allocation with
  almost every bundle affordable and maximal. So the conclusion of
  `exists_equilibriumAllocation_openGraph` fails once `hconv` is dropped.

## Scope

`neQ` is irreflexive but not asymmetric (every bundle is preferred to every
other), so it is an extreme example: demand is already empty for a single
consumer, and the point is only that averaging over a continuum of traders
cannot create maximal elements that do not exist individually. An asymmetric
(open-graph, monotone, non-convex, cyclic) counterexample is not formalized
here; by Bergstrom (1975) and Walker (1977) any such example must have cycles,
since acyclic relations with open lower sections have maximal elements on
compact sets. Positive results for non-transitive relations need convexity:
Sonnenschein (1971) gives nonempty demand under convexity and continuity, and
Khan–Vohra (1984) assume a convexity condition of the type `x ∉ conv P(x)`.
The classical convexity-free continuum results (Aumann 1966; Hildenbrand 1974)
assume ordered preferences.
-/
module

public import EconLean.GE.OpenGraphAllocation

@[expose] public section

noncomputable section

namespace Econ

namespace OpenGraph

open MeasureTheory Set

variable {ι : Type*} [Fintype ι]

/-- "Every other bundle is strictly better." -/
def neQ (y x : ι → ℝ) : Prop := y ≠ x

omit [Fintype ι] in
theorem isOpen_neQ {K : Type*} [TopologicalSpace K] :
    IsOpen {w : K × (ι → ℝ) × (ι → ℝ) | neQ w.2.2 w.2.1} :=
  isOpen_ne_fun (continuous_snd.comp continuous_snd) (continuous_fst.comp continuous_snd)

omit [Fintype ι] in
theorem irrefl_neQ (x : ι → ℝ) : ¬ neQ x x := fun h => h rfl

omit [Fintype ι] in
theorem mono_neQ [Nonempty ι] (x y : ι → ℝ) (_ : 0 ≤ x) (h : ∀ i, x i < y i) : neQ y x :=
  fun hyx => by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := h i
    rw [hyx] at this
    exact lt_irrefl _ this

omit [Fintype ι] in
/-- The upper sections are not convex: `x` is the midpoint of two better bundles. -/
theorem not_convex_neQ [Nonempty ι] (x : ι → ℝ) : ¬ Convex ℝ {y | neQ y x} := by
  intro h
  have h1 : x + (fun _ => 1) ∈ {y | neQ y x} := fun hx => by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := congrFun hx i
    simp at this
  have h2 : x - (fun _ => 1) ∈ {y | neQ y x} := fun hx => by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := congrFun hx i
    simp at this
  have hmid := h h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  apply hmid
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Demand is empty**: at prices in the simplex and positive wealth, every
bundle (in particular every affordable one) has a strictly better affordable
bundle. -/
theorem neQ_no_maximal {p : ι → ℝ} (hp : p ∈ priceSimplex ι) {w : ℝ} (hw : 0 < w)
    (x : ι → ℝ) : ∃ y ∈ budgetSet p w, neQ y x := by
  by_cases h0 : x = 0
  · refine ⟨fun _ => w, ⟨fun i => hw.le, ?_⟩, ?_⟩
    · rw [cost_const, hp.2, one_mul]
    · rw [h0]
      intro h
      have hne : Nonempty ι := by
        by_contra hne
        rw [not_nonempty_iff] at hne
        have : ∑ i, p i = 0 := Finset.sum_of_isEmpty _
        rw [hp.2] at this
        exact one_ne_zero this
      obtain ⟨i⟩ := hne
      have := congrFun h i
      simp only [Pi.zero_apply] at this
      exact hw.ne' this
  · refine ⟨0, ⟨le_rfl, ?_⟩, fun h => h0 h.symm⟩
    simp [cost]
    exact hw.le

/-- **No equilibrium without convexity.** For any nonzero measure space of
traders, any type map and strictly positive endowments, there are no prices in
the simplex and no allocation in which almost every trader's bundle is
affordable and has no strictly better affordable bundle, when every trader has
the (open-graph, irreflexive, monotone, non-convex) relation `neQ`. -/
theorem neQ_no_equilibriumAllocation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NeZero μ] {ω : Ω → ι → ℝ} (hωpos : ∀ a i, 0 < ω a i) :
    ¬ ∃ p ∈ priceSimplex ι, ∃ x : Ω → ι → ℝ,
      ∀ᵐ a ∂μ, x a ∈ budgetSet p (cost p (ω a)) ∧
        ∀ y ∈ budgetSet p (cost p (ω a)), ¬ neQ y (x a) := by
  rintro ⟨p, hp, x, hx⟩
  have hfalse : ∀ᵐ a ∂μ, False := hx.mono fun a ha => by
    obtain ⟨y, hy, hne⟩ := neQ_no_maximal hp
      (cost_pos_of_mem_priceSimplex hp (hωpos a)) (x a)
    exact ha.2 y hy hne
  rw [ae_iff] at hfalse
  simp only [not_false_eq_true, ofPred_true] at hfalse
  exact NeZero.ne μ (Measure.measure_univ_eq_zero.1 hfalse)

/-- **Convexity cannot be dropped**, packaged: with one type (`K = Unit`), the
nonatomic population `[0, 1]` with Lebesgue measure and endowment `(1, 1)`, the
relation `neQ` satisfies every hypothesis of `exists_equilibriumAllocation_openGraph`
except convex upper sections, and no prices and allocation make almost every
bundle affordable and maximal. -/
theorem convexity_needed :
    IsOpen {w : Unit × (Fin 2 → ℝ) × (Fin 2 → ℝ) | neQ w.2.2 w.2.1} ∧
    (∀ x : Fin 2 → ℝ, ¬ neQ x x) ∧
    (∀ x y : Fin 2 → ℝ, 0 ≤ x → (∀ i, x i < y i) → neQ y x) ∧
    (∀ x : Fin 2 → ℝ, ¬ Convex ℝ {y | neQ y x}) ∧
    Lyapunov.Nonatomic (volume.restrict (Icc (0 : ℝ) 1)) ∧
    ¬ ∃ p ∈ priceSimplex (Fin 2), ∃ x : ℝ → Fin 2 → ℝ,
      ∀ᵐ a ∂(volume.restrict (Icc (0 : ℝ) 1)),
        x a ∈ budgetSet p (cost p (fun _ => 1)) ∧
        ∀ y ∈ budgetSet p (cost p (fun _ => 1)), ¬ neQ y (x a) := by
  have : NeZero (volume.restrict (Icc (0 : ℝ) 1)) := ⟨fun h => by
    have := congrArg (fun m : Measure ℝ => m univ) h
    simp [Measure.restrict_apply MeasurableSet.univ, Real.volume_Icc] at this⟩
  exact ⟨isOpen_neQ, irrefl_neQ, mono_neQ, not_convex_neQ, Lyapunov.nonatomic_volume_Icc,
    neQ_no_equilibriumAllocation (ω := fun _ _ => 1) fun _ _ => one_pos⟩

end OpenGraph

end Econ
