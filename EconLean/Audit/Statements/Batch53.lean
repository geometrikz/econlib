/-
# Frozen statements: marriage markets with unacceptable partners

Headline statements of `Matching/Acceptable`, copied after the adversarial review recorded in
`Audit/REVIEW-batch53.md`. Each is closed by the library theorem, so if a library statement is
ever weakened this file stops compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Matching.Acceptable

@[expose] public section

namespace Econ.Audit

open Econ

variable {M W : Type*} [Fintype M] [Fintype W] {um : M → W → ℝ} {uw : W → M → ℝ}

omit [Fintype M] [Fintype W] in
theorem frozen_b53_isAccStable_iff_of_pos (hum : ∀ m w, 0 < um m w) (huw : ∀ w m, 0 < uw w m)
    (μ : M → Option W) : IsAccStable um uw μ ↔ IsStableMatching um uw μ :=
  isAccStable_iff_of_pos hum huw μ

theorem frozen_b53_isStableAlloc_accToAlloc
    (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w}) (huw : ∀ w, Set.InjOn (uw w) {m | 0 < uw w m})
    {μ : M → Option W} (h : IsAccStable um uw μ) :
    IsStableAlloc (accD um uw) (accH um uw) (accToAlloc um uw μ) :=
  isStableAlloc_accToAlloc hum huw h

theorem frozen_b53_isAccStable_accOfAlloc
    (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w}) (huw : ∀ w, Set.InjOn (uw w) {m | 0 < uw w m})
    {Y : Set (AccPair um uw)} (hY : IsStableAlloc (accD um uw) (accH um uw) Y) :
    IsAccStable um uw (accOfAlloc Y) :=
  isAccStable_accOfAlloc hum huw hY

theorem frozen_b53_accToAlloc_accOfAlloc (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w})
    {Y : Set (AccPair um uw)} (hY : IsStableAlloc (accD um uw) (accH um uw) Y) :
    accToAlloc um uw (accOfAlloc Y) = Y :=
  accToAlloc_accOfAlloc hum hY

theorem frozen_b53_accOfAlloc_accToAlloc (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w})
    (huw : ∀ w, Set.InjOn (uw w) {m | 0 < uw w m}) {μ : M → Option W}
    (h : IsAccStable um uw μ) : accOfAlloc (accToAlloc um uw μ) = μ :=
  accOfAlloc_accToAlloc hum huw h

theorem frozen_b53_exists_isAccStable
    (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w}) (huw : ∀ w, Set.InjOn (uw w) {m | 0 < uw w m}) :
    ∃ μ, IsAccStable um uw μ :=
  exists_isAccStable hum huw

theorem frozen_b53_accStable_rural [DecidableEq M] [DecidableEq W]
    (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w}) (huw : ∀ w, Set.InjOn (uw w) {m | 0 < uw w m})
    {μ ν : M → Option W} (hμ : IsAccStable um uw μ) (hν : IsAccStable um uw ν) :
    (∀ m, (∃ w, μ m = some w) ↔ ∃ w, ν m = some w) ∧
      ∀ w, (∃ m, μ m = some w) ↔ ∃ m, ν m = some w :=
  accStable_rural hum huw hμ hν

theorem frozen_b53_rothTrunc_stable :
    (∀ μ, IsAccStable (natU rothMen) (natU rothWomen) μ ↔ μ = rothWomenOpt ∨ μ = rothMenOpt) ∧
      daMatching (natU rothMen) (natU rothWomen) = rothMenOpt ∧ rothMenOpt 2 = some 0 ∧
      (∀ μ, IsAccStable (natU rothMen) (natU rothWomenTrunc) μ ↔ μ = rothWomenOpt) ∧
      rothWomenOpt 0 = some 0 ∧ rothWomen 0 2 < rothWomen 0 0 ∧ rothWomen 0 1 < rothWomen 0 2 :=
  rothTrunc_stable

theorem frozen_b53_rothTrunc_manipulates
    (Φ : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Option (Fin 3))
    (hΦ : IsAccStableMechanism Φ) (htrue : Φ (natU rothMen) (natU rothWomen) = rothMenOpt) :
    Φ (natU rothMen) (natU rothWomen) 2 = some 0 ∧
      Φ (natU rothMen) (natU rothWomenTrunc) 0 = some 0 ∧
      natU rothWomen 0 2 < natU rothWomen 0 0 ∧
      (∀ w, w ≠ 0 → rothWomenTrunc w = rothWomen w) ∧
      ∀ m, 0 < rothWomenTrunc 0 m → rothWomenTrunc 0 m = rothWomen 0 m ∧
        ∀ m', rothWomen 0 m < rothWomen 0 m' → 0 < rothWomenTrunc 0 m' :=
  rothTrunc_manipulates Φ hΦ htrue

end Econ.Audit
