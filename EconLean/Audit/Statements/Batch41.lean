/-
# Frozen statements: Milgrom–Shannon on lattices

Headline statements of `Foundations/MonotoneCSLattice`, copied after the adversarial review
recorded in `Audit/REVIEW-batch41.md`. Each is closed by the library theorem, so if a library
statement is ever weakened this file stops compiling. Do not edit a statement here without a new
review.
-/
module

public import EconLean.Foundations.MonotoneCSLattice

@[expose] public section

namespace Econ.Audit

open Econ Finset

theorem frozen_milgrom_shannon_lattice {X T : Type*} [Lattice X] [Preorder T] [DecidableEq X]
    (f : X → T → ℝ) :
    QuasiSupermodular f ∧ SingleCrossingOn f ↔
      ∀ (S S' : Finset X), LatticeStrongSetLE S S' → ∀ t t' : T, t ≤ t' →
        LatticeStrongSetLE (argmaxOn f t S) (argmaxOn f t' S') :=
  milgrom_shannon_lattice f

theorem frozen_argmax_sup'_inf'_mono {X T : Type*} [Lattice X] [Preorder T] [DecidableEq X]
    {f : X → T → ℝ} (h : QuasiSupermodular f ∧ SingleCrossingOn f)
    {S S' : Finset X} (hS : LatticeStrongSetLE S S) (hS' : LatticeStrongSetLE S' S')
    (hSS' : LatticeStrongSetLE S S') (hne : S.Nonempty) (hne' : S'.Nonempty) {t t' : T}
    (htt' : t ≤ t') :
    (argmaxOn f t S).sup' (argmaxOn_nonempty f t hne) id ≤
        (argmaxOn f t' S').sup' (argmaxOn_nonempty f t' hne') id ∧
      (argmaxOn f t S).inf' (argmaxOn_nonempty f t hne) id ≤
        (argmaxOn f t' S').inf' (argmaxOn_nonempty f t' hne') id :=
  argmax_sup'_inf'_mono h hS hS' hSS' hne hne' htt'

theorem frozen_quasiSupermodular_of_linearOrder {X T : Type*} [LinearOrder X] [Preorder T]
    (f : X → T → ℝ) : QuasiSupermodular f :=
  quasiSupermodular_of_linearOrder f

theorem frozen_xorPayoff_not_quasiSupermodular : ¬ QuasiSupermodular xorPayoff :=
  xorPayoff_not_quasiSupermodular

end Econ.Audit
