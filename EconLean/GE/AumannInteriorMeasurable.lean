/-
# Aumann for arbitrary measurable assignments of Cobb–Douglas-type preferences

`GE.AumannMeasurable` needs strongly monotone preferences, which excludes
Cobb–Douglas (on the boundary more of one good need not help). Here each trader
has any continuous preference that is strictly monotone in the interior and
ranks every interior bundle above every boundary bundle (the class of
`GE.AumannInterior`), assigned measurably, with no fixed type family.

## Main results

* `isOpen_forall_lt`: for compact `B` and continuous `g, h`, the utilities with
  `f (g z) < f (h z)` on `B` form an open set.
* `cdSet`: utilities `f ∈ C(ℝ^ι, ℝ)` with `prefOf f` interior strongly monotone
  and boundary-worse; `isGδ_cdSet`.
* `utilEconomy_interior_core`: measurable `a ↦ u a ∈ cdSet`, integrable
  endowments with `∫ e ≫ 0`: an equilibrium with `p ≫ 0` exists, the core is
  nonempty, and core = Walrasian allocations.
* `prefEconomy_interior_core`: the same for preference relations with
  `{a | x ≿ₐ y}` measurable for bundles `x, y ≥ 0`.
* Witnesses `prefEconomy_interior_witness_core` and
  `prefEconomy_interior_boundary_witness_core`: utility `x₀ x₁ (1 + t x₀)` with
  type `t = fract (2a)` (jumps at `a = 1/2`; not strongly monotone,
  `not_stronglyMonotone_cdRel`), endowments `-log a` of each good, resp. `-log a`
  of good `0` and good `1` only for `a ≤ 1/2` (boundary endowments on a set of
  positive measure, so only `∫ e ≫ 0`).
-/
module

public import EconLean.GE.AumannMeasurable
public import EconLean.GE.AumannInteriorExistence

@[expose] public section

noncomputable section

namespace Econ

namespace DistExistence

open MeasureTheory Set Filter Continuum ProbabilityTheory TopologicalSpace

variable {ι : Type*} [Fintype ι]

/-- For a compact set `B` of parameters and continuous `g, h`, the utilities
with `f (g z) < f (h z)` for all `z ∈ B` form an open set. -/
theorem isOpen_forall_lt {Z : Type*} [TopologicalSpace Z] {B : Set Z} (hB : IsCompact B)
    {g h : Z → ι → ℝ} (hg : Continuous g) (hh : Continuous h) :
    IsOpen {f : C(ι → ℝ, ℝ) | ∀ z ∈ B, f (g z) < f (h z)} := by
  have hc : CompactSpace B := isCompact_iff_compactSpace.1 hB
  set F : Set (C(ι → ℝ, ℝ) × B) := {q | q.1 (h q.2) ≤ q.1 (g q.2)} with hF
  have hz : Continuous fun q : C(ι → ℝ, ℝ) × B => (q.2 : Z) :=
    continuous_subtype_val.comp continuous_snd
  have hFc : IsClosed F :=
    isClosed_le (continuous_fst.eval (hh.comp hz)) (continuous_fst.eval (hg.comp hz))
  have himg := isClosedMap_fst_of_compactSpace _ hFc
  have : {f : C(ι → ℝ, ℝ) | ∀ z ∈ B, f (g z) < f (h z)} = (Prod.fst '' F)ᶜ := by
    ext f
    simp only [mem_compl_iff, mem_image, hF, mem_ofPred_eq]
    constructor
    · rintro hf ⟨q, hq, rfl⟩
      exact not_le.2 (hf q.2 q.2.2) hq
    · intro hf z hz
      by_contra hle
      exact hf ⟨(f, ⟨z, hz⟩), not_lt.1 hle, rfl⟩
  rw [this]
  exact himg.isOpen_compl

/-- Utilities whose preference is strictly monotone in the interior and ranks
interior bundles above boundary bundles (Cobb–Douglas type). -/
def cdSet : Set C(ι → ℝ, ℝ) :=
  {f | InteriorStronglyMonotone (prefOf f) ∧ BoundaryWorse (prefOf f)}

omit [Fintype ι] in
theorem mem_cdSet {f : C(ι → ℝ, ℝ)} :
    f ∈ cdSet ↔ (∀ x y : ι → ℝ, (∀ i, 0 < x i) → x ≤ y → x ≠ y → f x < f y) ∧
      ∀ x y : ι → ℝ, 0 ≤ x → (∃ i, x i = 0) → (∀ i, 0 < y i) → f x < f y := by
  simp only [cdSet, InteriorStronglyMonotone, BoundaryWorse, mem_ofPred_eq, P, prefOf, not_le]
  refine and_congr ?_ ?_
  · exact forall₄_congr fun x y _ _ => forall_congr' fun _ =>
      ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
  · exact forall₄_congr fun x y _ _ => forall_congr' fun _ =>
      ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- Weak monotonicity in the interior. -/
def intMonoSet : Set C(ι → ℝ, ℝ) :=
  ⋂ x : ι → ℝ, ⋂ y : ι → ℝ, {f | (∀ i, 0 < x i) → x ≤ y → f x ≤ f y}

omit [Fintype ι] in
theorem isClosed_intMonoSet : IsClosed (intMonoSet (ι := ι)) := by
  refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
  by_cases h : (∀ i, 0 < x i) ∧ x ≤ y
  · have : {f : C(ι → ℝ, ℝ) | (∀ i, 0 < x i) → x ≤ y → f x ≤ f y} = {f | f x ≤ f y} := by
      ext f; simp [h.1, h.2]
    rw [this]
    exact isClosed_le (continuous_eval_const x) (continuous_eval_const y)
  · have : {f : C(ι → ℝ, ℝ) | (∀ i, 0 < x i) → x ≤ y → f x ≤ f y} = univ := by
      ext f; simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro hx hy; exact absurd ⟨hx, hy⟩ h
    rw [this]; exact isClosed_univ

/-- Interior base points and steps at level `n`. -/
def intStepBox (n : ℕ) : Set ((ι → ℝ) × ℝ) :=
  Icc (fun _ => 1 / ((n : ℝ) + 1)) (fun _ => (n : ℝ)) ×ˢ Icc (1 / ((n : ℝ) + 1)) n

/-- Boundary bundles against interior bundles at level `n`. -/
def bdBox (n : ℕ) : Set ((ι → ℝ) × (ι → ℝ)) :=
  (Icc (0 : ι → ℝ) (fun _ => (n : ℝ)) ∩ {x | ∃ i, x i = 0}) ×ˢ
    Icc (fun _ => 1 / ((n : ℝ) + 1)) (fun _ => (n : ℝ))

theorem isCompact_bdBox (n : ℕ) : IsCompact (bdBox (ι := ι) n) := by
  refine (isCompact_Icc.inter_right ?_).prod isCompact_Icc
  have : {x : ι → ℝ | ∃ i, x i = 0} = ⋃ i, {x | x i = 0} := by ext; simp
  rw [this]
  exact isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply i) continuous_const

theorem cdSet_eq [DecidableEq ι] :
    cdSet (ι := ι) = intMonoSet ∩ (⋂ n : ℕ, ⋂ i : ι,
      {f : C(ι → ℝ, ℝ) | ∀ z ∈ intStepBox n, f z.1 < f (z.1 + z.2 • Pi.single i 1)}) ∩
      ⋂ n : ℕ, {f : C(ι → ℝ, ℝ) | ∀ z ∈ bdBox n, f z.1 < f z.2} := by
  ext f
  rw [mem_cdSet]
  simp only [intMonoSet, intStepBox, bdBox, mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_prod,
    mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun x y hx hxy => ?_, fun n i z hz => ?_⟩, fun n z hz => ?_⟩
    · by_cases he : x = y
      · rw [he]
      · exact (h1 x y hx hxy he).le
    · have hs : 0 < z.2 := lt_of_lt_of_le (by positivity) hz.2.1
      have hx : ∀ j, 0 < z.1 j := fun j => lt_of_lt_of_le (by positivity) (hz.1.1 j)
      refine h1 _ _ hx (fun j => ?_) fun he => ?_
      · by_cases hj : j = i
        · subst hj; simp [hs.le]
        · simp [hj]
      · have := congrFun he i
        simp at this
        exact hs.ne' this
    · exact h2 _ _ hz.1.1.1 hz.1.2 fun j => lt_of_lt_of_le (by positivity) (hz.2.1 j)
  · rintro ⟨⟨hm, ha⟩, hb⟩
    refine ⟨fun x y hx hxy hne => ?_, fun x y hx hbd hy => ?_⟩
    · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra hc
        exact hne (funext fun j => by_contra fun h => hc ⟨j, h⟩)
      have hlt : x i < y i := lt_of_le_of_ne (hxy i) hi
      set s := y i - x i with hs
      have hs0 : 0 < s := sub_pos.2 hlt
      have : Nonempty ι := ⟨i⟩
      have hmin : ∃ m : ℕ, ∀ j, 1 / ((m : ℝ) + 1) ≤ x j := by
        obtain ⟨m, hm⟩ := (Finite.exists_min x)
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (hx m)
        exact ⟨k, fun j => (hk.le.trans (hm j))⟩
      obtain ⟨m, hmj⟩ := hmin
      obtain ⟨n, hn⟩ := exists_nat_gt (∑ j, x j + s + 1 / s + m)
      have hxs : ∀ j, x j ≤ ∑ k, x k := fun j =>
        Finset.single_le_sum (f := x) (fun k _ => (hx k).le) (Finset.mem_univ j)
      have hsum0 : 0 ≤ ∑ k, x k := Finset.sum_nonneg fun k _ => (hx k).le
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hnm : (m : ℝ) ≤ n := by linarith [show 0 ≤ 1 / s by positivity]
      have hzbox : ((fun _ => 1 / ((n : ℝ) + 1)) ≤ x ∧ x ≤ fun _ => (n : ℝ)) ∧
          1 / ((n : ℝ) + 1) ≤ s ∧ s ≤ n := by
        refine ⟨⟨fun j => ?_, fun j => ?_⟩, ?_, ?_⟩
        · refine le_trans ?_ (hmj j)
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        · have := hxs j; linarith [show 0 ≤ 1 / s by positivity]
        · rw [div_le_iff₀ (by positivity)]
          have : 1 / s < n + 1 := by linarith
          rw [div_lt_iff₀ hs0] at this
          linarith
        · linarith [show 0 ≤ 1 / s by positivity]
      have h2 := ha n i (x, s) hzbox
      refine lt_of_lt_of_le h2 (hm _ _ (fun j => ?_) fun j => ?_)
      · by_cases hj : j = i
        · subst hj
          simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          exact add_pos (hx _) hs0
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_eq_mul, mul_zero,
            add_zero]
          exact hx j
      · by_cases hj : j = i
        · subst hj
          simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          rw [hs]; linarith
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_eq_mul, mul_zero,
            add_zero]
          exact hxy j
    · have : Nonempty ι := ⟨hbd.choose⟩
      obtain ⟨m, hm⟩ := Finite.exists_min y
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (hy m)
      obtain ⟨n, hn⟩ := exists_nat_gt (∑ j, x j + ∑ j, y j + k)
      have hxs : ∀ j, x j ≤ ∑ l, x l := fun j =>
        Finset.single_le_sum (f := x) (fun l _ => hx l) (Finset.mem_univ j)
      have hys : ∀ j, y j ≤ ∑ l, y l := fun j =>
        Finset.single_le_sum (f := y) (fun l _ => (hy l).le) (Finset.mem_univ j)
      have hx0 : 0 ≤ ∑ l, x l := Finset.sum_nonneg fun l _ => hx l
      have hy0 : 0 ≤ ∑ l, y l := Finset.sum_nonneg fun l _ => (hy l).le
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      refine hb n (x, y) ⟨⟨⟨hx, fun j => ?_⟩, hbd⟩, fun j => ?_, fun j => ?_⟩
      · have := hxs j; linarith
      · refine le_trans ?_ (hk.le.trans (hm j))
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      · have := hys j; linarith

theorem isGδ_cdSet [DecidableEq ι] : IsGδ (cdSet (ι := ι)) := by
  rw [cdSet_eq]
  refine (isClosed_intMonoSet.isGδ.inter (.iInter fun n => .iInter fun i =>
    (isOpen_forall_lt ?_ continuous_fst ?_).isGδ)).inter
    (.iInter fun n => (isOpen_forall_lt (isCompact_bdBox n) continuous_fst continuous_snd).isGδ)
  · exact isCompact_Icc.prod isCompact_Icc
  · exact continuous_fst.add (continuous_snd.smul continuous_const)

/-- **Aumann (1964, 1966) for measurable assignments of Cobb–Douglas-type
utilities.** On a finite nonatomic population, trader `a` has a utility `u a`,
continuous, strictly monotone in the interior and ranking interior above
boundary bundles (no convexity), with `a ↦ u a` measurable, and endowment
`e a ≥ 0`, measurable and integrable with `∫ e ≫ 0`. Then a Walrasian
equilibrium with `p ≫ 0` exists, the core is nonempty, and the core equals the
set of Walrasian allocations. -/
theorem utilEconomy_interior_core [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {u : Ω → C(ι → ℝ, ℝ)} (hu : Measurable u)
    (hism : ∀ a, InteriorStronglyMonotone (prefOf (u a)))
    (hbw : ∀ a, BoundaryWorse (prefOf (u a)))
    {e : Ω → ι → ℝ} (he : Measurable e) (he0 : ∀ a, 0 ≤ e a) (hei : Integrable e μ)
    (hagg : ∀ i, 0 < ∫ a, e a i ∂μ) :
    (∃ p x, PositivePrices p ∧ (utilEconomy μ u he0 hei).IsWalrasianEquilibrium p x) ∧
      (∃ x, (utilEconomy μ u he0 hei).InCore x) ∧
      ∀ x, (utilEconomy μ u he0 hei).InCore x ↔ ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧
        (utilEconomy μ u he0 hei).IsWalrasianEquilibrium p x := by
  obtain ⟨p, x, hp, hx⟩ := exists_isWalrasianEquilibrium_charEconomyOn_of_isGδ
    (K := C(ι → ℝ, ℝ)) (U := fun f x => f x) (c := fun a => (u a, e a)) hμ isGδ_cdSet
    continuous_evalUtil (fun f hf => monotonePref_of_interior hf.1 hf.2)
    (fun f hf => freeGoodImproves_of_interior f.continuous hf.1 hf.2) (hu.prodMk he)
    (fun a => ⟨hism a, hbw a⟩) he0 hei hagg
  refine ⟨⟨p, x, hp, hx⟩, ⟨x, hx.inCore⟩, fun y => ?_⟩
  set E := utilEconomy μ u he0 hei with hE
  have hfin : IsFiniteMeasure E.μ := ‹IsFiniteMeasure μ›
  have hR : MeasurableSet {q : Ω × (ι → ℝ) × (ι → ℝ) | P (E.pref q.1) q.2.1 q.2.2} := by
    have hmeas : ∀ j : Ω × (ι → ℝ) × (ι → ℝ) → (ι → ℝ), Measurable j →
        Measurable fun q : Ω × (ι → ℝ) × (ι → ℝ) => u q.1 (j q) := fun j hj =>
      continuous_evalUtil.measurable.comp ((hu.comp measurable_fst).prodMk hj)
    have h1 := hmeas _ (measurable_fst.comp measurable_snd)
    have h2 := hmeas _ (measurable_snd.comp measurable_snd)
    exact (measurableSet_le h2 h1).inter (measurableSet_le h1 h2).compl
  have he' : ∀ i, 0 < (∫ a, E.endow a ∂E.μ) i := by
    intro i
    rw [eval_integral (fun j => E.endow_integrable.eval j)]
    exact hagg i
  exact ContinuumEconomy.inCore_iff_of_interior_agg (E := E) hμ he'
    (ae_of_all _ fun a => (represents_prefOf _).rational) (ae_of_all _ fun a => hism a)
    (ae_of_all _ fun a => hbw a) (ae_of_all _ fun a => continuousPref_prefOf (u a).continuous)
    hR y

/-- **Aumann (1964, 1966) for measurable assignments of Cobb–Douglas-type
preference relations.** On a finite nonatomic population, trader `a` has a
rational, continuous preference `≿ₐ`, strictly monotone in the interior and
ranking every interior bundle above every boundary bundle (no convexity, no
parametrized family), with `{a | x ≿ₐ y}` measurable for bundles `x, y ≥ 0`, and
an endowment `e a ≥ 0`, measurable and integrable with `∫ e ≫ 0`. Then a
Walrasian equilibrium with `p ≫ 0` exists, the core is nonempty, and the core
equals the set of Walrasian allocations. -/
theorem prefEconomy_interior_core [Nonempty ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : Lyapunov.Nonatomic μ) {R : Ω → (ι → ℝ) → (ι → ℝ) → Prop}
    (hrat : ∀ a, Rational (R a)) (hism : ∀ a, InteriorStronglyMonotone (R a))
    (hbw : ∀ a, BoundaryWorse (R a)) (hc : ∀ a, ContinuousPref (R a))
    (hR : ∀ x y, 0 ≤ x → 0 ≤ y → MeasurableSet {a | R a x y})
    {e : Ω → ι → ℝ} (he : Measurable e) (he0 : ∀ a, 0 ≤ e a) (hei : Integrable e μ)
    (hagg : ∀ i, 0 < ∫ a, e a i ∂μ) :
    (∃ p x, PositivePrices p ∧ (prefEconomy μ R he0 hei).IsWalrasianEquilibrium p x) ∧
      (∃ x, (prefEconomy μ R he0 hei).InCore x) ∧
      ∀ x, (prefEconomy μ R he0 hei).InCore x ↔ ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧
        (prefEconomy μ R he0 hei).IsWalrasianEquilibrium p x := by
  have hm : ∀ a, MonotonePref (R a) := fun a => monotonePref_of_interior (hism a) (hbw a)
  set u : Ω → C(ι → ℝ, ℝ) := fun a => prefUtil (hrat a) (hm a) (hc a) with hu
  have hum : Measurable u := measurable_prefUtil hrat hm hc hR
  have hagree : ∀ a x y, 0 ≤ x → 0 ≤ y → (prefOf (u a) x y ↔ R a x y) :=
    fun a x y hx hy => prefOf_prefUtil_iff (hrat a) (hm a) (hc a) hx hy
  have hismU : ∀ a, InteriorStronglyMonotone (prefOf (u a)) := fun a =>
    interiorStronglyMonotone_congr (fun x y hx hy => (hagree a x y hx hy).symm) (hism a)
  have hbwU : ∀ a, BoundaryWorse (prefOf (u a)) := fun a =>
    boundaryWorse_congr (fun x y hx hy => (hagree a x y hx hy).symm) (hbw a)
  have hWE := fun p x => isWalrasianEquilibrium_iff_of_pref_orthant (μ := μ)
    (e := e) (he0 := he0) (hei := hei) hagree p x
  have hCore := fun x => inCore_iff_of_pref_orthant (μ := μ)
    (e := e) (he0 := he0) (hei := hei) hagree x
  obtain ⟨⟨p, x, hp, hx⟩, -, hiff⟩ := utilEconomy_interior_core hμ hum hismU hbwU he he0 hei hagg
  refine ⟨⟨p, x, hp, (hWE p x).1 hx⟩, ⟨x, ((hWE p x).1 hx).inCore⟩, fun y => ?_⟩
  exact (hCore y).symm.trans ((hiff y).trans ⟨fun ⟨q, hq, h⟩ => ⟨q, hq, (hWE q y).1 h⟩,
    fun ⟨q, hq, h⟩ => ⟨q, hq, (hWE q y).2 h⟩⟩)

/-! ### Witness: Cobb–Douglas-type types that jump -/

/-- Trader `a` has utility `x₀ x₁ (1 + t x₀)` with `t = jumpType a`. -/
def jumpCD (a : ℝ) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop := cdRel (jumpType a)

theorem measurableSet_jumpCD (x y : Fin 2 → ℝ) : MeasurableSet {a | jumpCD a x y} := by
  have hm : ∀ z : Fin 2 → ℝ, Measurable fun a => cdTilt (jumpType a) z := fun z =>
    continuous_cdTilt.measurable.comp (measurable_jumpType.prodMk measurable_const)
  exact measurableSet_le (hm y) (hm x)

/-- **Witness**: traders `a ∈ [0,1]` with the Cobb–Douglas-type utility
`x₀ x₁ (1 + t x₀)`, `t = fract (2a)` (jumping at `a = 1/2`; not strongly
monotone), owning `-log a` of each good (unbounded): an equilibrium exists, the
core is nonempty, and it equals the set of Walrasian allocations. -/
theorem prefEconomy_interior_witness_core :
    (∃ p x, PositivePrices p ∧ (prefEconomy (volume.restrict (Icc (0 : ℝ) 1)) jumpCD
        (fun a => logCharC_nonneg a) integrable_logCharC).IsWalrasianEquilibrium p x) ∧
      (∃ x, (prefEconomy (volume.restrict (Icc (0 : ℝ) 1)) jumpCD
        (fun a => logCharC_nonneg a) integrable_logCharC).InCore x) ∧
      ∀ x, (prefEconomy (volume.restrict (Icc (0 : ℝ) 1)) jumpCD
        (fun a => logCharC_nonneg a) integrable_logCharC).InCore x ↔
          ∃ p : Fin 2 → ℝ, (∀ i, 0 < p i) ∧
            (prefEconomy (volume.restrict (Icc (0 : ℝ) 1)) jumpCD
              (fun a => logCharC_nonneg a) integrable_logCharC).IsWalrasianEquilibrium p x :=
  prefEconomy_interior_core (R := jumpCD) (e := fun a => (logCharC a).2)
    Lyapunov.nonatomic_volume_Icc (fun a => rational_cdRel _)
    (fun a => interiorStronglyMonotone_cdRel _) (fun a => boundaryWorse_cdRel _)
    (fun a => continuousPref_prefOf (continuous_cdTilt.comp (Continuous.prodMk_right _)))
    (fun x y _ _ => measurableSet_jumpCD x y) measurable_logEndowC
    (fun a => logCharC_nonneg a) integrable_logCharC
    fun i => by rw [integral_logCharC]; exact one_pos

/-! ### Witness with boundary endowments -/

/-- Trader `a` owns `-log a` of good `0`, and one unit of good `1` only if
`a ≤ 1/2`: traders `a > 1/2` (half the population) hold boundary endowments. -/
def bdEndow (a : ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then -Real.log (idType a : ℝ) else (Iic (1 / 2 : ℝ)).indicator 1 a

theorem bdEndow_nonneg (a : ℝ) : 0 ≤ bdEndow a := by
  intro i
  by_cases hi : i = 0
  · simp only [bdEndow, hi, ite_true, Pi.zero_apply]
    exact neg_nonneg.2 (Real.log_nonpos (idType a).2.1 (idType a).2.2)
  · simp only [bdEndow, hi, ite_false, Pi.zero_apply]
    exact indicator_nonneg (fun _ _ => zero_le_one) a

/-- Half the traders own none of good `1`. -/
theorem bdEndow_one_of_gt {a : ℝ} (ha : 1 / 2 < a) : bdEndow a 1 = 0 := by
  simp only [bdEndow, one_ne_zero, ite_false]
  exact indicator_of_notMem (show a ∉ Iic (1 / 2 : ℝ) from not_le.2 ha) _

theorem measurable_bdEndow : Measurable bdEndow := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases hi : i = 0
  · simp only [bdEndow, hi, ite_true]
    exact (Real.measurable_log.comp (measurable_subtype_coe.comp measurable_idType)).neg
  · simp only [bdEndow, hi, ite_false]
    exact measurable_const.indicator measurableSet_Iic

theorem integrable_bdEndow :
    Integrable bdEndow (volume.restrict (Icc (0 : ℝ) 1)) := by
  refine integrable_pi_iff.2 fun i => ?_
  by_cases hi : i = 0
  · have : (fun a => bdEndow a i) = fun a => (logCharC a).2 0 := by
      funext a; simp [bdEndow, hi, logCharC, logEndowC]
    rw [this]
    exact integrable_logCharC.eval 0
  · simp only [bdEndow, hi, ite_false]
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Iic

theorem integral_bdEndow_pos (i : Fin 2) :
    0 < ∫ a in Icc (0 : ℝ) 1, bdEndow a i := by
  fin_cases i
  · have : (fun a => bdEndow a 0) = fun a => (logCharC a).2 0 := by
      funext a; simp [bdEndow, logCharC, logEndowC]
    simp only [Fin.zero_eta]
    rw [this, integral_logCharC]
    exact one_pos
  · simp only [Fin.mk_one, bdEndow, one_ne_zero, ite_false]
    rw [integral_indicator_one measurableSet_Iic, measureReal_def,
      Measure.restrict_apply measurableSet_Iic]
    have : Iic (1 / 2 : ℝ) ∩ Icc 0 1 = Icc 0 (1 / 2) := by
      ext a; simp only [mem_inter_iff, mem_Iic, mem_Icc]; constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [this, Real.volume_Icc]
    norm_num

/-- **Witness with boundary endowments**: traders `a ∈ [0,1]` with the
Cobb–Douglas-type utility `x₀ x₁ (1 + t x₀)`, `t = fract (2a)`; trader `a` owns
`-log a` of good `0` (unbounded) and one unit of good `1` only if `a ≤ 1/2`, so
half the population holds boundary endowments and only `∫ e ≫ 0` holds. An
equilibrium exists, the core is nonempty, and it equals the set of Walrasian
allocations. -/
theorem prefEconomy_interior_boundary_witness_core :
    (∃ p x, PositivePrices p ∧ (prefEconomy (volume.restrict (Icc (0 : ℝ) 1)) jumpCD
        bdEndow_nonneg integrable_bdEndow).IsWalrasianEquilibrium p x) ∧
      (∃ x, (prefEconomy (volume.restrict (Icc (0 : ℝ) 1)) jumpCD
        bdEndow_nonneg integrable_bdEndow).InCore x) ∧
      ∀ x, (prefEconomy (volume.restrict (Icc (0 : ℝ) 1)) jumpCD
        bdEndow_nonneg integrable_bdEndow).InCore x ↔
          ∃ p : Fin 2 → ℝ, (∀ i, 0 < p i) ∧
            (prefEconomy (volume.restrict (Icc (0 : ℝ) 1)) jumpCD
              bdEndow_nonneg integrable_bdEndow).IsWalrasianEquilibrium p x :=
  prefEconomy_interior_core (R := jumpCD) (e := bdEndow)
    Lyapunov.nonatomic_volume_Icc (fun _ => rational_cdRel _)
    (fun _ => interiorStronglyMonotone_cdRel _) (fun _ => boundaryWorse_cdRel _)
    (fun _ => continuousPref_prefOf (continuous_cdTilt.comp (Continuous.prodMk_right _)))
    (fun x y _ _ => measurableSet_jumpCD x y) measurable_bdEndow bdEndow_nonneg integrable_bdEndow
    integral_bdEndow_pos

end DistExistence

end Econ
