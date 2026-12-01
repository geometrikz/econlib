/-
# Monotone comparative statics with infinite choice sets

Milgrom and Shannon (1994), *Monotone Comparative Statics*, Econometrica, Thm. 4, on a chain,
for arbitrary (possibly infinite) choice sets; existence of extremal maximizers on compact sets
with upper semicontinuous objectives, cf. Topkis (1998), §2.8. `Foundations/MonotoneCS` and
`Foundations/MonotoneCSJoint` treat finite choice sets; here `S` is any `Set X` on a chain `X`.

* `argmaxSet f t S`: the maximizers of `f(·, t)` on `S` (possibly empty).
* `StrongSetLESet A B`: the strong set order on sets.
* `milgrom_shannon_set`: `f` has single crossing iff `argmax_S f(·, t)` is nondecreasing in
  `(t, S)` in the strong set order, over all choice sets.
* `argmaxSet_nonempty`, `isCompact_argmaxSet`, `exists_greatest_argmaxSet`,
  `exists_least_argmaxSet`: on a nonempty compact `S` with `f(·, t)` upper semicontinuous on
  `S`, maximizers exist and there are a greatest and a least one.
* `greatest_argmaxSet_mono`, `least_argmaxSet_mono`: under single crossing the greatest and the
  least maximizers rise with `(t, S)`.
* `exists_argmaxSet_mono`: existence and monotonicity together, on compact sets.
* `strongSetLESet_Icc`, `moving_witness`: rising intervals, and an example where the greatest
  maximizer moves.
* `argmaxSet_eq_empty_witness`, `not_upperSemicontinuousOn_witness`,
  `argmaxSet_Ico_eq_empty_witness`: without upper semicontinuity or without compactness
  maximizers need not exist.
-/
module

public import EconLean.Foundations.MonotoneCSJoint
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

namespace Econ

variable {X T : Type*} [LinearOrder X] [Preorder T]

/-- The maximizers of `f(·, t)` on the set `S`. -/
def argmaxSet (f : X → T → ℝ) (t : T) (S : Set X) : Set X :=
  {x | x ∈ S ∧ ∀ y ∈ S, f y t ≤ f x t}

/-- The **strong set order** on sets (Veinott). -/
def StrongSetLESet (A B : Set X) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, min a b ∈ A ∧ max a b ∈ B

omit [Preorder T] in
/-- On a chain every set is below itself in the strong set order. -/
theorem strongSetLESet_refl (S : Set X) : StrongSetLESet S S := fun a ha b hb => by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]; exact ⟨ha, hb⟩
  · rw [min_eq_right h, max_eq_left h]; exact ⟨hb, ha⟩

/-- **Milgrom–Shannon theorem for arbitrary choice sets** (1994, Thm. 4, on a chain): `f` has
the single crossing property iff for all sets `S ≤ₛ S'` and `t ≤ t'`,
`argmax_S f(·, t) ≤ₛ argmax_{S'} f(·, t')`. -/
theorem milgrom_shannon_set (f : X → T → ℝ) :
    SingleCrossing f ↔
      ∀ (S S' : Set X), StrongSetLESet S S' → ∀ t t' : T, t ≤ t' →
        StrongSetLESet (argmaxSet f t S) (argmaxSet f t' S') := by
  constructor
  · intro hsc S S' hSS' t t' htt' a ha b hb
    obtain ⟨haS, ha⟩ := ha
    obtain ⟨hbS', hb⟩ := hb
    obtain ⟨hminS, hmaxS'⟩ := hSS' a haS b hbS'
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab]
      exact ⟨⟨haS, ha⟩, ⟨hbS', hb⟩⟩
    · rw [min_eq_right hba, max_eq_left hba] at *
      -- `b ∈ S` and `a ∈ S'`
      have h1 : f b t ≤ f a t := ha b hminS
      have h2 : f a t' ≤ f b t' := hb a hmaxS'
      have h3 : f b t' ≤ f a t' := (hsc b a hba t t' htt').1 h1
      have h4 : f a t ≤ f b t := by
        by_contra hlt
        push Not at hlt
        have := (hsc b a hba t t' htt').2 hlt
        linarith
      exact ⟨⟨hminS, fun y hy => (ha y hy).trans h4⟩,
        ⟨hmaxS', fun y hy => (hb y hy).trans h3⟩⟩
  · intro hmono
    refine (milgrom_shannon f).2 fun S t t' htt' a ha b hb => ?_
    have hS := hmono (S : Set X) S (strongSetLESet_refl _) t t' htt' a
      ⟨(mem_argmaxOn.1 ha).1, (mem_argmaxOn.1 ha).2⟩ b
      ⟨(mem_argmaxOn.1 hb).1, (mem_argmaxOn.1 hb).2⟩
    exact ⟨mem_argmaxOn.2 hS.1, mem_argmaxOn.2 hS.2⟩

/-! ### Existence on compact sets -/

section Compact

variable [TopologicalSpace X] [OrderTopology X]

omit [LinearOrder X] [Preorder T] [OrderTopology X] in
/-- On a nonempty compact set an upper semicontinuous objective has a maximizer. -/
theorem argmaxSet_nonempty {f : X → T → ℝ} {t : T} {S : Set X} (hne : S.Nonempty)
    (hS : IsCompact S) (hf : UpperSemicontinuousOn (fun x => f x t) S) :
    (argmaxSet f t S).Nonempty := by
  obtain ⟨a, ha, hmax⟩ := hf.exists_isMaxOn hne hS
  exact ⟨a, ha, fun y hy => hmax hy⟩

omit [LinearOrder X] [Preorder T] [OrderTopology X] in
/-- The maximizers form a compact set. -/
theorem isCompact_argmaxSet {f : X → T → ℝ} {t : T} {S : Set X} (hS : IsCompact S)
    (hf : UpperSemicontinuousOn (fun x => f x t) S) : IsCompact (argmaxSet f t S) := by
  rcases (argmaxSet f t S).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · rw [h]; exact isCompact_empty
  · have : argmaxSet f t S = S ∩ (fun x => f x t) ⁻¹' Set.Ici (f a t) := by
      ext x
      simp only [argmaxSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_Ici]
      exact ⟨fun h => ⟨h.1, h.2 a ha.1⟩, fun h => ⟨h.1, fun y hy => (ha.2 y hy).trans h.2⟩⟩
    rw [this]
    exact hf.isCompact_inter_preimage_Ici hS _

omit [Preorder T] in
/-- On a nonempty compact set with an upper semicontinuous objective there is a **greatest
maximizer**. -/
theorem exists_greatest_argmaxSet {f : X → T → ℝ} {t : T} {S : Set X} (hne : S.Nonempty)
    (hS : IsCompact S) (hf : UpperSemicontinuousOn (fun x => f x t) S) :
    ∃ a, IsGreatest (argmaxSet f t S) a :=
  (isCompact_argmaxSet hS hf).exists_isGreatest (argmaxSet_nonempty hne hS hf)

omit [Preorder T] in
/-- … and a **least maximizer**. -/
theorem exists_least_argmaxSet {f : X → T → ℝ} {t : T} {S : Set X} (hne : S.Nonempty)
    (hS : IsCompact S) (hf : UpperSemicontinuousOn (fun x => f x t) S) :
    ∃ a, IsLeast (argmaxSet f t S) a :=
  (isCompact_argmaxSet hS hf).exists_isLeast (argmaxSet_nonempty hne hS hf)

end Compact

/-! ### Monotone extremal maximizers -/

/-- Under single crossing, the **greatest maximizer rises** with `(t, S)`. -/
theorem greatest_argmaxSet_mono {f : X → T → ℝ} (hsc : SingleCrossing f) {S S' : Set X}
    (hSS' : StrongSetLESet S S') {t t' : T} (htt' : t ≤ t') {a b : X}
    (ha : IsGreatest (argmaxSet f t S) a) (hb : IsGreatest (argmaxSet f t' S') b) : a ≤ b :=
  (le_max_left a b).trans
    (hb.2 ((milgrom_shannon_set f).1 hsc S S' hSS' t t' htt' a ha.1 b hb.1).2)

/-- Under single crossing, the **least maximizer rises** with `(t, S)`. -/
theorem least_argmaxSet_mono {f : X → T → ℝ} (hsc : SingleCrossing f) {S S' : Set X}
    (hSS' : StrongSetLESet S S') {t t' : T} (htt' : t ≤ t') {a b : X}
    (ha : IsLeast (argmaxSet f t S) a) (hb : IsLeast (argmaxSet f t' S') b) : a ≤ b :=
  (ha.2 ((milgrom_shannon_set f).1 hsc S S' hSS' t t' htt' a ha.1 b hb.1).1).trans
    (min_le_right a b)

section Compact

variable [TopologicalSpace X] [OrderTopology X]

/-- **Existence and monotonicity together** (chain case of Topkis 1998, §2.8): with nonempty
compact choice sets `S ≤ₛ S'`, objectives upper semicontinuous at `t` and `t'` and single
crossing, greatest maximizers exist and the one at `(t, S)` is below the one at `(t', S')`;
likewise for least maximizers. -/
theorem exists_argmaxSet_mono {f : X → T → ℝ} (hsc : SingleCrossing f) {S S' : Set X}
    (hne : S.Nonempty) (hne' : S'.Nonempty) (hS : IsCompact S) (hS' : IsCompact S')
    (hSS' : StrongSetLESet S S') {t t' : T} (htt' : t ≤ t')
    (hf : UpperSemicontinuousOn (fun x => f x t) S)
    (hf' : UpperSemicontinuousOn (fun x => f x t') S') :
    (∃ a b, IsGreatest (argmaxSet f t S) a ∧ IsGreatest (argmaxSet f t' S') b ∧ a ≤ b) ∧
      ∃ a b, IsLeast (argmaxSet f t S) a ∧ IsLeast (argmaxSet f t' S') b ∧ a ≤ b := by
  obtain ⟨a, ha⟩ := exists_greatest_argmaxSet hne hS hf
  obtain ⟨b, hb⟩ := exists_greatest_argmaxSet hne' hS' hf'
  obtain ⟨c, hc⟩ := exists_least_argmaxSet hne hS hf
  obtain ⟨d, hd⟩ := exists_least_argmaxSet hne' hS' hf'
  exact ⟨⟨a, b, ha, hb, greatest_argmaxSet_mono hsc hSS' htt' ha hb⟩,
    ⟨c, d, hc, hd, least_argmaxSet_mono hsc hSS' htt' hc hd⟩⟩

end Compact

omit [Preorder T] in
/-- Intervals rising at both ends rise in the strong set order (e.g. a budget interval under a
rising cap). -/
theorem strongSetLESet_Icc {a b a' b' : X} (ha : a ≤ a') (hb : b ≤ b') :
    StrongSetLESet (Set.Icc a b) (Set.Icc a' b') := fun _ hx _ hy =>
  ⟨⟨le_min hx.1 (ha.trans hy.1), (min_le_left _ _).trans hx.2⟩,
    ⟨hy.1.trans (le_max_right _ _), max_le (hx.2.trans hb) hy.2⟩⟩

/-! ### Witnesses -/

/-- The hypotheses are satisfiable on an infinite choice set: `f x t = x * t` on `[0, 1]` has
single crossing and is continuous, and its greatest maximizer at `t = 1` is `1`. -/
theorem infinite_witness :
    SingleCrossing (fun x t : ℝ => x * t) ∧ IsCompact (Set.Icc (0 : ℝ) 1) ∧
      UpperSemicontinuousOn (fun x : ℝ => x * 1) (Set.Icc 0 1) ∧
      IsGreatest (argmaxSet (fun x t : ℝ => x * t) 1 (Set.Icc 0 1)) 1 := by
  refine ⟨singleCrossing_of_increasingDiff fun x x' hx t t' ht => by nlinarith,
    isCompact_Icc, (continuous_id.mul continuous_const).continuousOn.upperSemicontinuousOn,
    ⟨⟨⟨zero_le_one, le_rfl⟩, fun y hy => by simpa using hy.2⟩, fun x hx => hx.1.2⟩⟩

/-- **Upper semicontinuity is needed for existence**: on `[0, 1]`, `f x = x` for `x < 1` and
`f 1 = 0` has no maximizer. (Monotonicity, `milgrom_shannon_set`, needs no topology.) -/
theorem argmaxSet_eq_empty_witness :
    argmaxSet (fun (x : ℝ) (_ : Unit) => if x < 1 then x else 0) () (Set.Icc 0 1) = ∅ := by
  ext x
  simp only [argmaxSet, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false,
    not_and, not_forall]
  intro ⟨hx0, hx1⟩
  rcases lt_or_eq_of_le hx1 with h | rfl
  · refine ⟨(x + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [h, ite_true, show (x + 1) / 2 < 1 by linarith]
    linarith
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

/-- The objective of `argmaxSet_eq_empty_witness` is **not upper semicontinuous** on `[0, 1]`
(so the witness does not contradict `argmaxSet_nonempty`). -/
theorem not_upperSemicontinuousOn_witness :
    ¬ UpperSemicontinuousOn (fun x : ℝ => if x < 1 then x else 0) (Set.Icc 0 1) := fun h => by
  have := argmaxSet_nonempty (f := fun (x : ℝ) (_ : Unit) => if x < 1 then x else 0) (t := ())
    ⟨0, Set.left_mem_Icc.2 zero_le_one⟩ isCompact_Icc h
  rw [argmaxSet_eq_empty_witness] at this
  exact Set.not_nonempty_empty this

/-- **Compactness is needed for existence**: the continuous objective `f x = x` has no maximizer
on `[0, 1)`. -/
theorem argmaxSet_Ico_eq_empty_witness :
    Continuous (fun x : ℝ => x) ∧
      argmaxSet (fun (x : ℝ) (_ : Unit) => x) () (Set.Ico 0 1) = ∅ := by
  refine ⟨continuous_id, ?_⟩
  ext x
  simp only [argmaxSet, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_empty_iff_false, iff_false,
    not_and, not_forall]
  intro ⟨hx0, hx1⟩
  exact ⟨(x + 1) / 2, ⟨by linarith, by linarith⟩, by intro h; linarith⟩

/-- **The maximizer moves**: for `f x t = x * t`, raising `(t, S)` from `(−1, [0, 1])` to
`(1, [0, 2])` (with `[0, 1] ≤ₛ [0, 2]`) moves the greatest maximizer from `0` to `2`. -/
theorem moving_witness :
    StrongSetLESet (Set.Icc (0 : ℝ) 1) (Set.Icc 0 2) ∧
      IsGreatest (argmaxSet (fun x t : ℝ => x * t) (-1) (Set.Icc 0 1)) 0 ∧
      IsGreatest (argmaxSet (fun x t : ℝ => x * t) 1 (Set.Icc 0 2)) 2 := by
  refine ⟨strongSetLESet_Icc le_rfl (by norm_num), ⟨⟨⟨le_rfl, zero_le_one⟩, fun y hy => ?_⟩,
    fun x hx => ?_⟩, ⟨⟨⟨by norm_num, le_rfl⟩, fun y hy => ?_⟩, fun x hx => hx.1.2⟩⟩
  · simp only; linarith [hy.1]
  · have := hx.2 0 ⟨le_rfl, zero_le_one⟩
    simp only at this
    linarith [hx.1.1]
  · simp only; linarith [hy.2]

end Econ
