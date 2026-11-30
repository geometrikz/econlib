/-
# Frozen statements: competitive equilibrium in the Brock–Mirman economy

Headline statements of `Macro/DP/CompetitiveGrowth.lean`, copied verbatim
after the context-isolated adversarial review (record in
`Audit/REVIEW-competitive-growth.md`). Each statement is closed by the library
theorem, so this file stops compiling if a library statement is ever weakened.
-/
module

public import EconLean.Macro.DP.CompetitiveGrowth

@[expose] public section

namespace Econ.Audit

open Filter Topology Set Finset Real Econ Econ.CompetitiveGrowth

theorem frozen_cg_isFirmOptimal_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k r w : ℝ} (hk : 0 < k) :
    IsFirmOptimal α r w k ↔ r = rental α k ∧ w = wage α k := by
  exact Econ.CompetitiveGrowth.isFirmOptimal_iff hα0 hα1 hk

theorem frozen_cg_goods_clearing {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k₀ : ℝ} {k r w : ℕ → ℝ} (h : IsCE α β k₀ k r w) (t : ℕ) :
    r t * k t + w t = k t ^ α := by
  exact Econ.CompetitiveGrowth.goods_clearing hα0 hα1 h t

theorem frozen_cg_planner_isCE {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {k₀ : ℝ} (hk₀ : 0 < k₀) :
    IsCE α β k₀ (planOf (fun k => α * β * k ^ α) k₀)
      (fun t => rental α (planOf (fun k => α * β * k ^ α) k₀ t))
      (fun t => wage α (planOf (fun k => α * β * k ^ α) k₀ t)) := by
  exact Econ.CompetitiveGrowth.planner_isCE hα0 hα1 hβ0 hβ1 hk₀

theorem frozen_cg_isCE_optimal {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {k₀ : ℝ} (hk₀ : 0 < k₀) {k r w : ℕ → ℝ} (h : IsCE α β k₀ k r w) :
    IsOptimalPlan (BrockMirman.Γ α) (BrockMirman.F α) β k₀ k ∧
      Tendsto (partialPayoff (BrockMirman.F α) β k) atTop
        (𝓝 ((log (1 - α * β) + (α * β / (1 - α * β)) * log (α * β)) / (1 - β) +
          α / (1 - α * β) * log k₀)) := by
  exact Econ.CompetitiveGrowth.isCE_optimal hα0 hα1 hβ0 hβ1 hk₀ h

theorem frozen_cg_optimal_plan_unique {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {k₀ : ℝ} (hk₀ : 0 < k₀) {x : ℕ → ℝ}
    (hx : IsOptimalPlan (BrockMirman.Γ α) (BrockMirman.F α) β k₀ x) :
    x = planOf (fun k => α * β * k ^ α) k₀ := by
  exact Econ.CompetitiveGrowth.optimal_plan_unique hα0 hα1 hβ0 hβ1 hk₀ hx

theorem frozen_cg_isCE_iff {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {k₀ : ℝ} (hk₀ : 0 < k₀) (k r w : ℕ → ℝ) :
    IsCE α β k₀ k r w ↔ k = planOf (fun k => α * β * k ^ α) k₀ ∧
      r = (fun t => rental α (k t)) ∧ w = (fun t => wage α (k t)) := by
  exact Econ.CompetitiveGrowth.isCE_iff hα0 hα1 hβ0 hβ1 hk₀ k r w

end Econ.Audit
