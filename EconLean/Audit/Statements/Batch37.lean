/-
# Frozen statements: Conway's lattice theorem, the women's side

Headline statements of `Matching/StableLatticeDual`, copied after the adversarial review recorded
in `Audit/REVIEW-batch37.md`. Each is closed by the library theorem, so if a library statement is
ever weakened this file stops compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Matching.StableLatticeDual

@[expose] public section

namespace Econ.Audit

open Econ

variable {M W : Type*} [Fintype M] [Fintype W] [DecidableEq W] {um : M → W → ℝ}
  {uw : W → M → ℝ}

theorem frozen_menJoin_eq_some_iff (hum : ∀ m, Function.Injective (um m))
    (huw : ∀ w, Function.Injective (uw w)) {μ ν : M → Option W}
    (hμ : IsStableMatching um uw μ) (hν : IsStableMatching um uw ν) (m : M) (w : W) :
    menJoin um μ ν m = some w ↔ (μ m = some w ∨ ν m = some w) ∧
      ∀ m', (μ m' = some w ∨ ν m' = some w) → uw w m ≤ uw w m' :=
  menJoin_eq_some_iff hum huw hμ hν m w

theorem frozen_menMeet_eq_some_iff (hum : ∀ m, Function.Injective (um m))
    (huw : ∀ w, Function.Injective (uw w)) {μ ν : M → Option W}
    (hμ : IsStableMatching um uw μ) (hν : IsStableMatching um uw ν) (m : M) (w : W) :
    menMeet um μ ν m = some w ↔ (μ m = some w ∨ ν m = some w) ∧
      ∀ m', (μ m' = some w ∨ ν m' = some w) → uw w m' ≤ uw w m :=
  menMeet_eq_some_iff hum huw hμ hν m w

theorem frozen_woman_prefers_left_of_man_prefers_right (hum : ∀ m, Function.Injective (um m))
    (huw : ∀ w, Function.Injective (uw w)) {μ ν : M → Option W}
    (hμ : IsStableMatching um uw μ) (hν : IsStableMatching um uw ν) {m : M} {w b : W}
    (hμm : μ m = some w) (hνm : ν m = some b) (hlt : um m w < um m b) :
    ∃ m', ν m' = some w ∧ uw w m' < uw w m :=
  woman_prefers_left_of_man_prefers_right hum huw hμ hν hμm hνm hlt

omit [Fintype M] [Fintype W] [DecidableEq W] in
theorem frozen_woman_prefers_right_of_man_prefers_left (huw : ∀ w, Function.Injective (uw w))
    {μ ν : M → Option W} (hν : IsStableMatching um uw ν) {m : M} {w b : W}
    (hμm : μ m = some w) (hνm : ν m = some b) (hlt : um m b < um m w) :
    (∃ m', ν m' = some w) ∧ ∀ m', ν m' = some w → uw w m < uw w m' :=
  woman_prefers_right_of_man_prefers_left huw hν hμm hνm hlt

theorem frozen_menPrefers_iff_womenPrefers (hum : ∀ m, Function.Injective (um m))
    (huw : ∀ w, Function.Injective (uw w)) {μ ν : M → Option W}
    (hμ : IsStableMatching um uw μ) (hν : IsStableMatching um uw ν) :
    MenPrefers um μ ν ↔ WomenPrefers uw ν μ :=
  menPrefers_iff_womenPrefers hum huw hμ hν

end Econ.Audit
