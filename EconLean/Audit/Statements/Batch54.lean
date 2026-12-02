/-
# Frozen statements: optimal stable matchings with unacceptable partners

Headline statements of `Matching/AcceptableOptimal`, copied after the adversarial review recorded
in `Audit/REVIEW-batch54.md`. Each is closed by the library theorem, so if a library statement is
ever weakened this file stops compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Matching.AcceptableOptimal

@[expose] public section

namespace Econ.Audit

open Econ Function

variable {M W : Type*} [Fintype M] [Fintype W] {um : M → W → ℝ} {uw : W → M → ℝ}

theorem frozen_b54_exists_accStable_menOptimal
    (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w}) (huw : ∀ w, Set.InjOn (uw w) {m | 0 < uw w m}) :
    ∃ μ, IsAccStable um uw μ ∧
      ∀ ν, IsAccStable um uw ν → MenPrefers um μ ν ∧ WomenPrefers uw ν μ :=
  exists_accStable_menOptimal hum huw

theorem frozen_b54_exists_accStable_womenOptimal
    (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w}) (huw : ∀ w, Set.InjOn (uw w) {m | 0 < uw w m}) :
    ∃ μ, IsAccStable um uw μ ∧
      ∀ ν, IsAccStable um uw ν → WomenPrefers uw μ ν ∧ MenPrefers um ν μ :=
  exists_accStable_womenOptimal hum huw

omit [Fintype M] [Fintype W] in
theorem frozen_b54_womenPrefers_of_menPrefers (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w})
    {μ ν : M → Option W} (hμ : IsAccStable um uw μ) (hν : IsAccStable um uw ν)
    (h : MenPrefers um μ ν) : WomenPrefers uw ν μ :=
  womenPrefers_of_menPrefers hum hμ hν h

omit [Fintype M] [Fintype W] in
theorem frozen_b54_accStable_menOptimal_unique (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w})
    {μ μ' : M → Option W} (hμ : IsAccStable um uw μ) (hμ' : IsAccStable um uw μ')
    (h : ∀ ν, IsAccStable um uw ν → MenPrefers um μ ν)
    (h' : ∀ ν, IsAccStable um uw ν → MenPrefers um μ' ν) : μ = μ' :=
  accStable_menOptimal_unique hum hμ hμ' h h'

omit [Fintype M] [Fintype W] in
theorem frozen_b54_accStable_womenOptimal_unique (huw : ∀ w, Set.InjOn (uw w) {m | 0 < uw w m})
    {μ μ' : M → Option W} (hμ : IsAccStable um uw μ) (hμ' : IsAccStable um uw μ')
    (h : ∀ ν, IsAccStable um uw ν → WomenPrefers uw μ ν)
    (h' : ∀ ν, IsAccStable um uw ν → WomenPrefers uw μ' ν) : μ = μ' :=
  accStable_womenOptimal_unique huw hμ hμ' h h'

theorem frozen_b54_daMatching_accMenOptimal [DecidableEq W] (hpm : ∀ m w, 0 < um m w)
    (hpw : ∀ w m, 0 < uw w m) (hum : ∀ m, Injective (um m)) (huw : ∀ w, Injective (uw w)) :
    IsAccStable um uw (daMatching um uw) ∧
      ∀ ν, IsAccStable um uw ν → MenPrefers um (daMatching um uw) ν :=
  daMatching_accMenOptimal hpm hpw hum huw

theorem frozen_b54_roth_menOptimal :
    (IsAccStable (natU rothMen) (natU rothWomen) rothMenOpt ∧
      ∀ ν, IsAccStable (natU rothMen) (natU rothWomen) ν → MenPrefers (natU rothMen) rothMenOpt ν) ∧
    (IsAccStable (natU rothMen) (natU rothWomen) rothWomenOpt ∧
      ∀ ν, IsAccStable (natU rothMen) (natU rothWomen) ν →
        WomenPrefers (natU rothWomen) rothWomenOpt ν) ∧
    rothMenOpt ≠ rothWomenOpt :=
  roth_menOptimal

end Econ.Audit
