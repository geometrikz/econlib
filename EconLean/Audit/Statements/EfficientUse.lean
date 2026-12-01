/-
# Frozen statements: efficient use of information and higher-order reasoning (bridge B8)

Headline statements of `Bridges/Information/EfficientUse.lean`, copied
verbatim after the context-isolated adversarial review (record in
`Audit/REVIEW-efficient-use.md`). Each statement is closed by the library
theorem, so this file stops compiling if a library statement is ever changed.
-/
module

public import EconLean.Bridges.Information.EfficientUse

@[expose] public section

namespace Econ.Audit

open Filter Topology Set Econ.MorrisShin

variable {r α β : ℝ}

/-- Pins the best-response map. -/
theorem frozen_effu_bestResp_def (κ : ℝ) :
    bestResp r α β κ = (1 - r * κ) * (α / (α + β)) + r * κ := rfl

/-- Pins the equilibrium condition. -/
theorem frozen_effu_isEqWeight_def (κ : ℝ) :
    IsEqWeight r α β κ ↔ (1 - r * κ) * (α / (α + β)) + r * κ = κ := Iff.rfl

/-- Pins the Morris–Shin objects this file builds on. -/
theorem frozen_effu_ms_defs (κ : ℝ) :
    lossOf α β κ = κ ^ 2 / α + (1 - κ) ^ 2 / β ∧ kappa r α β = α / (α + β * (1 - r)) ∧
      loss r α β = (α + β * (1 - r) ^ 2) / (α + β * (1 - r)) ^ 2 := ⟨rfl, rfl, rfl⟩

theorem frozen_effu_lossOf_eq_sq (hα : 0 < α) (hβ : 0 < β) (κ : ℝ) :
    lossOf α β κ = (α + β) / (α * β) * (κ - α / (α + β)) ^ 2 + 1 / (α + β) :=
  lossOf_eq_sq hα hβ κ

theorem frozen_effu_lossOf_ge (hα : 0 < α) (hβ : 0 < β) (κ : ℝ) : 1 / (α + β) ≤ lossOf α β κ :=
  lossOf_ge hα hβ κ

theorem frozen_effu_lossOf_eq_min_iff (hα : 0 < α) (hβ : 0 < β) (κ : ℝ) :
    lossOf α β κ = 1 / (α + β) ↔ κ = α / (α + β) :=
  lossOf_eq_min_iff hα hβ κ

theorem frozen_effu_lossOf_bayes (hα : 0 < α) (hβ : 0 < β) : lossOf α β (α / (α + β)) = 1 / (α + β) :=
  lossOf_bayes hα hβ

theorem frozen_effu_efficient_anti_alpha (hα : 0 < α) (hβ : 0 < β) {α' : ℝ} (h : α < α') :
    lossOf α' β (α' / (α' + β)) < lossOf α β (α / (α + β)) :=
  efficient_anti_alpha hα hβ h

theorem frozen_effu_efficient_anti_beta (hα : 0 < α) (hβ : 0 < β) {β' : ℝ} (h : β < β') :
    lossOf α β' (α / (α + β')) < lossOf α β (α / (α + β)) :=
  efficient_anti_beta hα hβ h

theorem frozen_effu_loss_decomp (hr : r < 1) (hα : 0 < α) (hβ : 0 < β) :
    loss r α β = 1 / (α + β) + (α + β) / (α * β) * (kappa r α β - α / (α + β)) ^ 2 :=
  loss_decomp hr hα hβ

theorem frozen_effu_public_info_harmful_imp (hr : r < 1) (hα : 0 < α) (hβ : 0 < β)
    (h : 0 < deriv (fun a => loss r a β) α) : 1 / 2 < r :=
  public_info_harmful_imp hr hα hβ h

theorem frozen_effu_kappa_eq_bayes_iff (hr : r < 1) (hα : 0 < α) (hβ : 0 < β) :
    kappa r α β = α / (α + β) ↔ r = 0 :=
  kappa_eq_bayes_iff hr hα hβ

theorem frozen_effu_loss_gt_efficient_iff (hr : r < 1) (hα : 0 < α) (hβ : 0 < β) :
    1 / (α + β) < loss r α β ↔ r ≠ 0 :=
  loss_gt_efficient_iff hr hα hβ

theorem frozen_effu_kappa_strictMonoOn (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (fun r => kappa r α β) (Iio 1) :=
  kappa_strictMonoOn hα hβ

theorem frozen_effu_kappa_lt_kappa_iff (hα : 0 < α) (hβ : 0 < β) {rs : ℝ} (hrs : rs < 1) (hr : r < 1) :
    kappa rs α β < kappa r α β ↔ rs < r :=
  kappa_lt_kappa_iff hα hβ hrs hr

theorem frozen_effu_isEqWeight_iff_bestResp {κ : ℝ} : IsEqWeight r α β κ ↔ bestResp r α β κ = κ :=
  isEqWeight_iff_bestResp

theorem frozen_effu_levelW_zero : levelW r α β 0 = α / (α + β) :=
  levelW_zero

theorem frozen_effu_levelW_succ (k : ℕ) : levelW r α β (k + 1) = bestResp r α β (levelW r α β k) :=
  levelW_succ k

theorem frozen_effu_bestResp_sub (hα : 0 < α) (hβ : 0 < β) (κ κ' : ℝ) :
    bestResp r α β κ - bestResp r α β κ' = r * (β / (α + β)) * (κ - κ') :=
  bestResp_sub hα hβ κ κ'

theorem frozen_effu_levelW_sub_kappa (hr : r < 1) (hα : 0 < α) (hβ : 0 < β) :
    ∀ k, levelW r α β k - kappa r α β = (r * (β / (α + β))) ^ k * (α / (α + β) - kappa r α β) :=
  levelW_sub_kappa hr hα hβ

theorem frozen_effu_tendsto_levelW (hr0 : -1 < r) (hr : r < 1) (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (levelW r α β) atTop (𝓝 (kappa r α β)) :=
  tendsto_levelW hr0 hr hα hβ

theorem frozen_effu_levelW_le_kappa (hr0 : 0 ≤ r) (hr : r < 1) (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    α / (α + β) ≤ levelW r α β k ∧ levelW r α β k ≤ kappa r α β :=
  levelW_le_kappa hr0 hr hα hβ k

theorem frozen_effu_levelW_mono (hr0 : 0 ≤ r) (hr : r < 1) (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    levelW r α β k ≤ levelW r α β (k + 1) :=
  levelW_mono hr0 hr hα hβ k

theorem frozen_effu_lossOf_levelW_mono (hr0 : 0 ≤ r) (hr : r < 1) (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    lossOf α β (levelW r α β k) ≤ lossOf α β (levelW r α β (k + 1)) :=
  lossOf_levelW_mono hr0 hr hα hβ k

theorem frozen_effu_levelW_strictMono (hr0 : 0 < r) (hr : r < 1) (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    levelW r α β k < levelW r α β (k + 1) :=
  levelW_strictMono hr0 hr hα hβ k

theorem frozen_effu_lossOf_levelW_strictMono (hr0 : 0 < r) (hr : r < 1) (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    lossOf α β (levelW r α β k) < lossOf α β (levelW r α β (k + 1)) :=
  lossOf_levelW_strictMono hr0 hr hα hβ k

end Econ.Audit
