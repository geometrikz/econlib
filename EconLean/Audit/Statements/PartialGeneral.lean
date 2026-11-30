/-
# Frozen statements: partial versus general equilibrium (bridge B4)

Headline statements of `Bridges/Equilibrium/PartialGeneral.lean`, copied
verbatim after the context-isolated adversarial review (record in
`Audit/REVIEW-partial-general.md`). Each statement is closed by the library
theorem, so this file stops compiling if a library statement is ever weakened.
-/
module

public import EconLean.Bridges.Equilibrium.PartialGeneral

@[expose] public section

namespace Econ.Audit

open Econ.PEGE

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem frozen_pege_isGE_eq_self_iff (A : E →L[ℝ] E) {b u : E} (h : IsGE A b u) :
    u = b ↔ A u = 0 :=
  isGE_eq_self_iff A h

theorem frozen_pege_norm_le_of_isGE {A : E →L[ℝ] E} (hA : ‖A‖ < 1) {b u : E} (h : IsGE A b u) :
    ‖u‖ ≤ ‖b‖ / (1 - ‖A‖) :=
  norm_le_of_isGE hA h

theorem frozen_pege_norm_pe_le_of_isGE {A : E →L[ℝ] E} {b u : E} (h : IsGE A b u) :
    ‖b‖ ≤ (1 + ‖A‖) * ‖u‖ :=
  norm_pe_le_of_isGE h

theorem frozen_pege_norm_sub_le_of_isGE {A : E →L[ℝ] E} (hA : ‖A‖ < 1) {b u : E}
    (h : IsGE A b u) : ‖u - b‖ ≤ ‖A‖ * ‖b‖ / (1 - ‖A‖) :=
  norm_sub_le_of_isGE hA h

theorem frozen_pege_smul_isGE {μ : ℝ} (hμ : μ ≠ 1) (b : E) :
    IsGE (μ • (1 : E →L[ℝ] E)) b ((1 - μ)⁻¹ • b) :=
  smul_isGE hμ b

theorem frozen_pege_isGE_self_of_map_eq_zero {A : E →L[ℝ] E} {b : E} (h : A b = 0) :
    IsGE A b b :=
  isGE_self_of_map_eq_zero h

theorem frozen_pege_existsUnique_isGE_of_isUnit {A : E →L[ℝ] E} (hA : IsUnit (1 - A)) (b : E) :
    ∃! u, IsGE A b u :=
  existsUnique_isGE_of_isUnit hA b

theorem frozen_pege_map_pe_eq_zero_of_invariant {A : E →L[ℝ] E} (φ : E →L[ℝ] ℝ)
    (h : φ.comp A = φ) {b u : E} (hu : IsGE A b u) : φ b = 0 :=
  map_pe_eq_zero_of_invariant φ h hu

theorem frozen_pege_not_isUnit_one_sub_of_invariant {A : E →L[ℝ] E} (φ : E →L[ℝ] ℝ)
    (hφ : φ ≠ 0) (h : φ.comp A = φ) : ¬ IsUnit (1 - A) :=
  not_isUnit_one_sub_of_invariant φ hφ h

variable [CompleteSpace E]

theorem frozen_pege_one_le_norm_of_invariant {A : E →L[ℝ] E} (φ : E →L[ℝ] ℝ) (hφ : φ ≠ 0)
    (h : φ.comp A = φ) : 1 ≤ ‖A‖ :=
  one_le_norm_of_invariant φ hφ h

theorem frozen_pege_existsUnique_isGE {A : E →L[ℝ] E} (hA : ‖A‖ < 1) (b : E) :
    ∃! u, IsGE A b u :=
  existsUnique_isGE hA b

theorem frozen_pege_isGE_iff_eq_tsum {A : E →L[ℝ] E} (hA : ‖A‖ < 1) (b u : E) :
    IsGE A b u ↔ u = ∑' n : ℕ, (A ^ n) b :=
  isGE_iff_eq_tsum hA b u

variable [PartialOrder E] [IsOrderedAddMonoid E] [OrderClosedTopology E]

theorem frozen_pege_le_of_isGE {A : E →L[ℝ] E} (hA : ‖A‖ < 1) (hpos : IsPositive A) {b u : E}
    (hb : 0 ≤ b) (h : IsGE A b u) : b ≤ u :=
  le_of_isGE hA hpos hb h

theorem frozen_pege_isGE_mono {A : E →L[ℝ] E} (hA : ‖A‖ < 1) (hpos : IsPositive A)
    {b b' u u' : E} (hbb : b ≤ b') (h : IsGE A b u) (h' : IsGE A b' u') : u ≤ u' :=
  isGE_mono hA hpos hbb h h'

end Banach

section CrossSection

variable {J : Type*} [Fintype J]

theorem frozen_pege_crossSection_slope [Nonempty J] (ε γ Z : ℝ) (z : J → ℝ)
    (hz : cov z z ≠ 0) : slope z (response ε γ Z z) = ε :=
  crossSection_slope ε γ Z z hz

theorem frozen_pege_mean_response [Nonempty J] (ε γ Z : ℝ) (z : J → ℝ) :
    mean (response ε γ Z z) = ε * mean z + γ * Z :=
  mean_response ε γ Z z

theorem frozen_pege_crossSection_not_identified [Nonempty J] (ε γ Z : ℝ) (z : J → ℝ)
    (hZ : Z ≠ 0) (T : ℝ) : ∃ γ' : ℝ,
      (∀ i j, response ε γ' Z z i - response ε γ' Z z j =
        response ε γ Z z i - response ε γ Z z j) ∧
      (cov z z ≠ 0 → slope z (response ε γ' Z z) = slope z (response ε γ Z z)) ∧
      mean (response ε γ' Z z) = T :=
  crossSection_not_identified ε γ Z z hZ T

end CrossSection

end Econ.Audit
