/-
# Frozen statements: the lattice of stable matchings (Conway; Knuth 1976)

Headline statements of `Matching/StableLattice`, copied after the adversarial review recorded in
`Audit/REVIEW-batch36.md`. Each is closed by the library theorem, so if a library statement is
ever weakened this file stops compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Matching.StableLattice

@[expose] public section

namespace Econ.Audit

open Econ

section
variable {M W : Type*} [Fintype M] [Fintype W] [DecidableEq W] {um : M → W → ℝ}
  {uw : W → M → ℝ}

omit [Fintype M] [Fintype W] [DecidableEq W] in
theorem frozen_knuth_lemma_gen (huw : ∀ w, Function.Injective (uw w)) {ν : M → Option W}
    (hν : IsStableMatching um uw ν) {m : M} {w : W}
    (hlt : ∀ w', ν m = some w' → um m w' < um m w) :
    ∃ m₂, ν m₂ = some w ∧ uw w m < uw w m₂ :=
  knuth_lemma_gen huw hν hlt

theorem frozen_stable_decomposition (hum : ∀ m, Function.Injective (um m))
    (huw : ∀ w, Function.Injective (uw w)) {μ ν : M → Option W}
    (hμ : IsStableMatching um uw μ) (hν : IsStableMatching um uw ν) :
    (∀ w ∈ prefSetW uw μ ν, ∃ m ∈ prefSetM um μ ν, μ m = some w) ∧
      ∀ m ∈ prefSetM um μ ν, ∃ w ∈ prefSetW uw μ ν, ν m = some w :=
  stable_decomposition hum huw hμ hν

theorem frozen_menJoin_isStable (hum : ∀ m, Function.Injective (um m))
    (huw : ∀ w, Function.Injective (uw w)) {μ ν : M → Option W}
    (hμ : IsStableMatching um uw μ) (hν : IsStableMatching um uw ν) :
    IsStableMatching um uw (menJoin um μ ν) :=
  menJoin_isStable hum huw hμ hν

theorem frozen_menMeet_isStable (hum : ∀ m, Function.Injective (um m))
    (huw : ∀ w, Function.Injective (uw w)) {μ ν : M → Option W}
    (hμ : IsStableMatching um uw μ) (hν : IsStableMatching um uw ν) :
    IsStableMatching um uw (menMeet um μ ν) :=
  menMeet_isStable hum huw hμ hν

omit [Fintype M] [Fintype W] [DecidableEq W] in
theorem frozen_menJoin_le {μ ν ρ : M → Option W} (h₁ : MenPrefers um ρ μ)
    (h₂ : MenPrefers um ρ ν) : MenPrefers um ρ (menJoin um μ ν) :=
  menJoin_le h₁ h₂

omit [Fintype M] [Fintype W] [DecidableEq W] in
theorem frozen_le_menMeet {μ ν ρ : M → Option W} (h₁ : MenPrefers um μ ρ)
    (h₂ : MenPrefers um ν ρ) : MenPrefers um (menMeet um μ ν) ρ :=
  le_menMeet h₁ h₂

omit [Fintype M] [Fintype W] [DecidableEq W] in
theorem frozen_MenPrefers_antisymm (hum : ∀ m, Function.Injective (um m))
    {μ ν : M → Option W} (h₁ : MenPrefers um μ ν) (h₂ : MenPrefers um ν μ) : μ = ν :=
  MenPrefers_antisymm hum h₁ h₂

end

theorem frozen_latEx_menMeet :
    menMeet (fun m w => (latMen m w : ℝ)) latNu₁ latNu₂ = latBot ∧ latBot ≠ latNu₁ ∧
      latBot ≠ latNu₂ :=
  latEx_menMeet

theorem frozen_latEx_stable_iff_four (μ : Fin 4 → Option (Fin 4)) :
    StableNat latMen latWomen μ ↔ μ = latTop ∨ μ = latNu₁ ∨ μ = latNu₂ ∨ μ = latBot :=
  latEx_stable_iff_four μ

end Econ.Audit
