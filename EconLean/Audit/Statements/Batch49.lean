/-
# Frozen statements: Milgrom–Shannon with infinite choice sets

Headline statements of `Foundations/MonotoneCSInfinite`, copied after the adversarial review
recorded in `Audit/REVIEW-batch49.md`. Each is closed by the library theorem, so if a library
statement is ever weakened this file stops compiling. Do not edit a statement here without a new
review.
-/
module

public import EconLean.Foundations.MonotoneCSInfinite

@[expose] public section

namespace Econ.Audit

open Econ

variable {X T : Type*} [LinearOrder X] [Preorder T] [TopologicalSpace X] [OrderTopology X]

omit [TopologicalSpace X] [OrderTopology X] in
theorem frozen_b49_milgrom_shannon_set (f : X → T → ℝ) :
    SingleCrossing f ↔
      ∀ (S S' : Set X), StrongSetLESet S S' → ∀ t t' : T, t ≤ t' →
        StrongSetLESet (argmaxSet f t S) (argmaxSet f t' S') :=
  milgrom_shannon_set f

theorem frozen_b49_exists_argmaxSet_mono {f : X → T → ℝ} (hsc : SingleCrossing f) {S S' : Set X}
    (hne : S.Nonempty) (hne' : S'.Nonempty) (hS : IsCompact S) (hS' : IsCompact S')
    (hSS' : StrongSetLESet S S') {t t' : T} (htt' : t ≤ t')
    (hf : UpperSemicontinuousOn (fun x => f x t) S)
    (hf' : UpperSemicontinuousOn (fun x => f x t') S') :
    (∃ a b, IsGreatest (argmaxSet f t S) a ∧ IsGreatest (argmaxSet f t' S') b ∧ a ≤ b) ∧
      ∃ a b, IsLeast (argmaxSet f t S) a ∧ IsLeast (argmaxSet f t' S') b ∧ a ≤ b :=
  exists_argmaxSet_mono hsc hne hne' hS hS' hSS' htt' hf hf'

omit [TopologicalSpace X] [OrderTopology X] in
theorem frozen_b49_greatest_argmaxSet_mono {f : X → T → ℝ} (hsc : SingleCrossing f) {S S' : Set X}
    (hSS' : StrongSetLESet S S') {t t' : T} (htt' : t ≤ t') {a b : X}
    (ha : IsGreatest (argmaxSet f t S) a) (hb : IsGreatest (argmaxSet f t' S') b) : a ≤ b :=
  greatest_argmaxSet_mono hsc hSS' htt' ha hb

omit [TopologicalSpace X] [OrderTopology X] in
theorem frozen_b49_least_argmaxSet_mono {f : X → T → ℝ} (hsc : SingleCrossing f) {S S' : Set X}
    (hSS' : StrongSetLESet S S') {t t' : T} (htt' : t ≤ t') {a b : X}
    (ha : IsLeast (argmaxSet f t S) a) (hb : IsLeast (argmaxSet f t' S') b) : a ≤ b :=
  least_argmaxSet_mono hsc hSS' htt' ha hb

theorem frozen_b49_argmaxSet_eq_empty_witness :
    argmaxSet (fun (x : ℝ) (_ : Unit) => if x < 1 then x else 0) () (Set.Icc 0 1) = ∅ :=
  argmaxSet_eq_empty_witness

theorem frozen_b49_not_upperSemicontinuousOn_witness :
    ¬ UpperSemicontinuousOn (fun x : ℝ => if x < 1 then x else 0) (Set.Icc 0 1) :=
  not_upperSemicontinuousOn_witness

theorem frozen_b49_argmaxSet_Ico_eq_empty_witness :
    Continuous (fun x : ℝ => x) ∧
      argmaxSet (fun (x : ℝ) (_ : Unit) => x) () (Set.Ico 0 1) = ∅ :=
  argmaxSet_Ico_eq_empty_witness

theorem frozen_b49_moving_witness :
    StrongSetLESet (Set.Icc (0 : ℝ) 1) (Set.Icc 0 2) ∧
      IsGreatest (argmaxSet (fun x t : ℝ => x * t) (-1) (Set.Icc 0 1)) 0 ∧
      IsGreatest (argmaxSet (fun x t : ℝ => x * t) 1 (Set.Icc 0 2)) 2 :=
  moving_witness

end Econ.Audit
