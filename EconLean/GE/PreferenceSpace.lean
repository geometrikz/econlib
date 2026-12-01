/-
# The space of utilities `C(ℝ^ι, ℝ)` as a type space

Aumann (1966) assigns each trader an arbitrary continuous, strongly monotone
preference, measurably. Here a type is a continuous utility `f ∈ C(ℝ^ι, ℝ)`
(compact-open topology, a Polish space; Borel σ-algebra
`ContinuousMap.measurableSpace` from Mathlib), and the type space is all of it:
no compact or parametrized family is fixed in advance.

## Main results

* `smSet`: utilities that are strongly monotone on the orthant.
* `isGδ_smSet`: `smSet` is a Gδ subset (monotone on the orthant is closed; strict
  increase along each axis on a compact box of steps is open).
* `utilEconomy`: trader `a` has utility `u a` and endowment `e a`.
* `utilEconomy_core`: for every measurable `u : Ω → C(ℝ^ι, ℝ)` with strongly
  monotone values, and measurable nonnegative integrable `e` with `∫ e ≫ 0`, on
  a finite nonatomic population: a Walrasian equilibrium with `p ≫ 0` exists,
  the core is nonempty, and the core equals the set of Walrasian allocations.
-/
module

public import EconLean.GE.PolishSubspace
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

noncomputable section

namespace Econ

namespace DistExistence

open MeasureTheory Set Filter Continuum ProbabilityTheory TopologicalSpace

variable {ι : Type*} [Fintype ι]

/-- Utilities that are strongly monotone on the orthant. -/
def smSet : Set C(ι → ℝ, ℝ) := {f | StronglyMonotone (prefOf f)}

omit [Fintype ι] in
theorem mem_smSet {f : C(ι → ℝ, ℝ)} :
    f ∈ smSet ↔ ∀ x y : ι → ℝ, 0 ≤ x → x ≤ y → x ≠ y → f x < f y := by
  simp only [smSet, StronglyMonotone, mem_ofPred_eq, P, prefOf, not_le]
  exact forall₄_congr fun x y _ _ => forall_congr' fun _ => ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- Utilities weakly increasing on the orthant. -/
def monoSet : Set C(ι → ℝ, ℝ) := ⋂ x : ι → ℝ, ⋂ y : ι → ℝ, {f | 0 ≤ x → x ≤ y → f x ≤ f y}

omit [Fintype ι] in
theorem isClosed_monoSet : IsClosed (monoSet (ι := ι)) := by
  refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
  by_cases h : 0 ≤ x ∧ x ≤ y
  · have : {f : C(ι → ℝ, ℝ) | 0 ≤ x → x ≤ y → f x ≤ f y} = {f | f x ≤ f y} := by
      ext f; simp [h.1, h.2]
    rw [this]
    exact isClosed_le (continuous_eval_const x) (continuous_eval_const y)
  · have : {f : C(ι → ℝ, ℝ) | 0 ≤ x → x ≤ y → f x ≤ f y} = univ := by
      ext f; simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro hx hy; exact absurd ⟨hx, hy⟩ h
    rw [this]; exact isClosed_univ

/-- Box of base points and steps at level `n`. -/
def stepBox (n : ℕ) : Set ((ι → ℝ) × ℝ) :=
  Icc (0 : ι → ℝ) (fun _ => (n : ℝ)) ×ˢ Icc (1 / ((n : ℝ) + 1)) n

omit [Fintype ι] in
theorem isCompact_stepBox (n : ℕ) : IsCompact (stepBox (ι := ι) n) :=
  isCompact_Icc.prod isCompact_Icc

/-- Strict increase along axis `i` for base points and steps in `stepBox n`. -/
def axisSet [DecidableEq ι] (n : ℕ) (i : ι) : Set C(ι → ℝ, ℝ) :=
  {f | ∀ z ∈ stepBox n, f z.1 < f (z.1 + z.2 • Pi.single i 1)}

theorem isOpen_axisSet [DecidableEq ι] (n : ℕ) (i : ι) : IsOpen (axisSet (ι := ι) n i) := by
  have hc : CompactSpace (stepBox (ι := ι) n) := isCompact_iff_compactSpace.1 (isCompact_stepBox n)
  set F : Set (C(ι → ℝ, ℝ) × stepBox (ι := ι) n) :=
    {q | q.1 ((q.2 : (ι → ℝ) × ℝ).1 + (q.2 : (ι → ℝ) × ℝ).2 • Pi.single i 1) ≤
      q.1 (q.2 : (ι → ℝ) × ℝ).1} with hF
  have hz : Continuous fun q : C(ι → ℝ, ℝ) × stepBox (ι := ι) n => (q.2 : (ι → ℝ) × ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hFc : IsClosed F := isClosed_le
    (continuous_fst.eval ((continuous_fst.comp hz).add
      ((continuous_snd.comp hz).smul continuous_const)))
    (continuous_fst.eval (continuous_fst.comp hz))
  have himg := isClosedMap_fst_of_compactSpace _ hFc
  have : axisSet n i = (Prod.fst '' F)ᶜ := by
    ext f
    simp only [axisSet, mem_compl_iff, mem_image, hF, mem_ofPred_eq]
    constructor
    · rintro h ⟨q, hq, rfl⟩
      exact not_le.2 (h q.2 q.2.2) hq
    · intro h z hz
      by_contra hle
      exact h ⟨(f, ⟨z, hz⟩), not_lt.1 hle, rfl⟩
  rw [this]
  exact himg.isOpen_compl

theorem smSet_eq [DecidableEq ι] :
    smSet (ι := ι) = monoSet ∩ ⋂ n : ℕ, ⋂ i : ι, axisSet n i := by
  ext f
  rw [mem_smSet]
  simp only [monoSet, axisSet, stepBox, mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_prod,
    mem_Icc]
  constructor
  · intro h
    refine ⟨fun x y hx hxy => ?_, fun n i z hz => ?_⟩
    · by_cases he : x = y
      · rw [he]
      · exact (h x y hx hxy he).le
    · have hs : 0 < z.2 := lt_of_lt_of_le (by positivity) hz.2.1
      refine h _ _ hz.1.1 (fun j => ?_) fun he => ?_
      · by_cases hj : j = i
        · subst hj; simp [hs.le]
        · simp [hj]
      · have := congrFun he i
        simp at this
        exact hs.ne' this
  · rintro ⟨hm, ha⟩ x y hx hxy hne
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc
      exact hne (funext fun j => by_contra fun h => hc ⟨j, h⟩)
    have hlt : x i < y i := lt_of_le_of_ne (hxy i) hi
    set s := y i - x i with hs
    have hs0 : 0 < s := sub_pos.2 hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (∑ j, x j + s + 1 / s)
    have hxs : ∀ j, x j ≤ ∑ k, x k := fun j =>
      Finset.single_le_sum (f := x) (fun k _ => hx k) (Finset.mem_univ j)
    have h1 : 0 ≤ 1 / s := by positivity
    have hzbox : (0 ≤ x ∧ x ≤ fun _ => (n : ℝ)) ∧ 1 / ((n : ℝ) + 1) ≤ s ∧ s ≤ n := by
      refine ⟨⟨hx, fun j => ?_⟩, ?_, ?_⟩
      · have := hxs j; have := hx j; linarith
      · rw [div_le_iff₀ (by positivity)]
        have : 1 / s < n + 1 := by
          have : 0 ≤ ∑ k, x k := Finset.sum_nonneg fun k _ => hx k
          linarith
        rw [div_lt_iff₀ hs0] at this
        linarith
      · have : 0 ≤ ∑ k, x k := Finset.sum_nonneg fun k _ => hx k
        linarith
    have h2 := ha n i (x, s) hzbox
    refine lt_of_lt_of_le h2 (hm _ _ (fun j => ?_) fun j => ?_)
    · by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
          Pi.zero_apply]
        exact add_nonneg (hx _) hs0.le
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_eq_mul, mul_zero,
          add_zero, Pi.zero_apply]
        exact hx j
    · by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        rw [hs]; linarith
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_eq_mul, mul_zero,
          add_zero]
        exact hxy j

theorem isGδ_smSet [DecidableEq ι] : IsGδ (smSet (ι := ι)) := by
  rw [smSet_eq]
  exact isClosed_monoSet.isGδ.inter
    (.iInter fun n => .iInter fun i => (isOpen_axisSet n i).isGδ)

theorem continuous_evalUtil :
    Continuous (Function.uncurry fun (f : C(ι → ℝ, ℝ)) (x : ι → ℝ) => f x) :=
  continuous_eval

/-- The economy in which trader `a` has utility `u a` and endowment `e a`. -/
def utilEconomy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (u : Ω → C(ι → ℝ, ℝ))
    {e : Ω → ι → ℝ} (he0 : ∀ a, 0 ≤ e a) (hei : Integrable e μ) : ContinuumEconomy Ω ι :=
  charEconomyOn μ (fun f x => f x) (c := fun a => (u a, e a)) he0 hei

/-- **Aumann (1964, 1966) for an arbitrary measurable assignment of continuous,
strongly monotone utilities.** On a finite nonatomic population, let trader `a`
have utility `u a`, continuous and strongly monotone on the orthant (no
convexity), with `a ↦ u a` measurable for the Borel σ-algebra of the
compact-open topology, and endowment `e a ≥ 0`, measurable and integrable with
`∫ e ≫ 0`. Then a Walrasian equilibrium with `p ≫ 0` exists, the core is
nonempty, and the core equals the set of Walrasian allocations. -/
theorem utilEconomy_core [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {u : Ω → C(ι → ℝ, ℝ)} (hu : Measurable u)
    (hsm : ∀ a, StronglyMonotone (prefOf (u a)))
    {e : Ω → ι → ℝ} (he : Measurable e) (he0 : ∀ a, 0 ≤ e a) (hei : Integrable e μ)
    (hagg : ∀ i, 0 < ∫ a, e a i ∂μ) :
    (∃ p x, PositivePrices p ∧ (utilEconomy μ u he0 hei).IsWalrasianEquilibrium p x) ∧
      (∃ x, (utilEconomy μ u he0 hei).InCore x) ∧
      ∀ x, (utilEconomy μ u he0 hei).InCore x ↔ ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧
        (utilEconomy μ u he0 hei).IsWalrasianEquilibrium p x :=
  charEconomyOn_core_of_isGδ (K := C(ι → ℝ, ℝ)) (U := fun f x => f x)
    (c := fun a => (u a, e a)) hμ isGδ_smSet continuous_evalUtil (fun _ ht => ht)
    (hu.prodMk he) hsm he0 hei hagg

end DistExistence

end Econ
