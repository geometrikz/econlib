/-
# Frozen statements: point-rationalizable strategies lie between the extremal equilibria

Headline statements of `Games/PointRationalizable`, copied after the adversarial review recorded
in `Audit/REVIEW-batch45.md`. Each is closed by the library theorem, so if a library statement
is ever weakened this file stops compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Games.PointRationalizable

@[expose] public section

namespace Econ.Audit

open Econ

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, CompleteLattice (S i)]

theorem frozen_b45_pointRationalizable_le_greatest_nash {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hg : HasGreatestBR u) {x' : ∀ j, S j} (hgr : ∀ y, IsNash u y → y ≤ x') {i : I} {a : S i}
    (ha : PointRationalizable u i a) : a ≤ x' i :=
  pointRationalizable_le_greatest_nash hq hs hg hgr ha

theorem frozen_b45_least_nash_le_pointRationalizable {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hl : HasLeastBR u) {x : ∀ j, S j} (hle : ∀ y, IsNash u y → x ≤ y) {i : I} {a : S i}
    (ha : PointRationalizable u i a) : x i ≤ a :=
  least_nash_le_pointRationalizable hq hs hl hle ha

theorem frozen_b45_isGreatest_pointRationalizable {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hg : HasGreatestBR u) {x' : ∀ j, S j} (hx' : IsNash u x')
    (hgr : ∀ y, IsNash u y → y ≤ x') (i : I) :
    IsGreatest {a | PointRationalizable u i a} (x' i) :=
  isGreatest_pointRationalizable hq hs hg hx' hgr i

theorem frozen_b45_rpGame_two (i : Fin 2) :
    IsBestResponse rpGame i (fun _ => 3) 2 ∧ ¬ PointRationalizable rpGame i 2 :=
  rpGame_two_bestResponse_not_pointRationalizable i

end Econ.Audit
