/-
# Frozen statements: Kiyotaki–Moore persistence and Angeletos–Lian dampening

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch21.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.Credit.KMPersistence
public import EconLean.Macro.Information.AngeletosLian

@[expose] public section

namespace Econ.Audit

open Real

theorem frozen_km_holdings_law (P : Econ.KMPersistence.Params) {k q b : ℕ → ℝ}
    (hB : P.Binding k q b) (hBud : P.Budget k q b) (t : ℕ) :
    (q (t + 1) - q (t + 2) / P.R) * k (t + 1) = P.a * k t :=
  P.holdings_law hB hBud t

theorem frozen_km_log_path (P : Econ.KMPersistence.Params) {k q b : ℕ → ℝ}
    (hpos : ∀ t, 0 < k t) (hB : P.Binding k q b) (hBud : P.Budget k q b)
    (hC : P.Clearing k q) (t : ℕ) :
    log (k t / P.kstar) = (P.η / (1 + P.η)) ^ t * log (k 0 / P.kstar) :=
  P.log_path hpos hB hBud hC t

theorem frozen_km_tendsto (P : Econ.KMPersistence.Params) {k q b : ℕ → ℝ}
    (hpos : ∀ t, 0 < k t) (hB : P.Binding k q b) (hBud : P.Budget k q b)
    (hC : P.Clearing k q) : Filter.Tendsto k Filter.atTop (nhds P.kstar) :=
  P.tendsto_kstar hpos hB hBud hC

theorem frozen_km_exists_path (P : Econ.KMPersistence.Params) (k0 : ℝ) (hk0 : 0 < k0) :
    ∃ k q b : ℕ → ℝ, k 0 = k0 ∧ (∀ t, 0 < k t) ∧ P.Binding k q b ∧ P.Budget k q b ∧
      P.Clearing k q :=
  P.exists_path k0 hk0

theorem frozen_km_bridge (P : Econ.KMPersistence.Params) {k q b : ℕ → ℝ}
    (hpos : ∀ t, 0 < k t) (hB : P.Binding k q b) (hBud : P.Budget k q b)
    (hC : P.Clearing k q) (D : Econ.DynamicKM.Params) (hD : D.lam = P.η / (1 + P.η)) :
    D.HoldingsEq fun t => log (k t / P.kstar) :=
  P.holdingsEq_bridge hpos hB hBud hC D hD

theorem frozen_al_isEq_iff (P : Econ.AngeletosLian.Params) (κ : ℝ) :
    κ = P.φ * P.lam + P.γ * κ * P.lam ↔ κ = P.φ * P.lam / (1 - P.γ * P.lam) :=
  P.isEq_iff κ

theorem frozen_al_lam (P : Econ.AngeletosLian.Params) : P.lam = P.β / (P.α + P.β) := rfl

theorem frozen_al_ge_dampened (P : Econ.AngeletosLian.Params) (h : P.γ ≠ 0) :
    |P.γ * P.lam| < |P.γ| :=
  P.ge_dampened h

theorem frozen_al_higherOrder (P : Econ.AngeletosLian.Params) (h : -1 < P.γ * P.lam) :
    HasSum (fun n : ℕ => P.φ * P.γ ^ n * P.lam ^ (n + 1)) P.kappa :=
  P.hasSum_higherOrder h

theorem frozen_al_attenuation (P : Econ.AngeletosLian.Params) (hφ : 0 < P.φ) :
    0 < P.kappa ∧ P.kappa < P.φ / (1 - P.γ) :=
  P.attenuation hφ

theorem frozen_al_full_info_limit (φ γ α : ℝ) (hγ : γ < 1) (hα : 0 < α) :
    Filter.Tendsto (fun β => φ * (β / (α + β)) / (1 - γ * (β / (α + β)))) Filter.atTop
      (nhds (φ / (1 - γ))) :=
  Econ.AngeletosLian.Params.full_info_limit φ γ α hγ hα

theorem frozen_al_ratio_lt_iff (P : Econ.AngeletosLian.Params) :
    (1 - P.γ) / (1 - P.γ * P.lam) < 1 ↔ 0 < P.γ :=
  P.ratio_lt_iff

theorem frozen_al_ratio_strictAnti (P P' : Econ.AngeletosLian.Params) (hα : P.α = P'.α)
    (hβ : P.β = P'.β) (h : P.γ < P'.γ) :
    P.kappa / (P.φ / (1 - P.γ)) > P'.kappa / (P'.φ / (1 - P'.γ)) ∨ P.φ = 0 ∨ P'.φ = 0 := by
  by_cases h1 : P.φ = 0
  · exact Or.inr (Or.inl h1)
  by_cases h2 : P'.φ = 0
  · exact Or.inr (Or.inr h2)
  left
  have e1 := P.kappa_div_fullInfo h1
  have e2 := P'.kappa_div_fullInfo h2
  simp only [Econ.AngeletosLian.Params.fullInfo] at e1 e2
  rw [e1, e2]
  have hl : P.lam = P'.lam := by simp [Econ.AngeletosLian.Params.lam, hα, hβ]
  rw [hl]
  exact mul_lt_mul_of_pos_left (P.ratio_strictAnti P' hα hβ h) (hl ▸ P.lam_pos)

theorem frozen_al_attenuation_lam (P P' : Econ.AngeletosLian.Params) (hγ : P.γ = P'.γ)
    (h : P.lam < P'.lam) : P.lam * P.ratio < P'.lam * P'.ratio :=
  P.attenuation_strictMono_lam P' hγ h

end Econ.Audit
