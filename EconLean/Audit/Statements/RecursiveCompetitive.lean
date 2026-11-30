/-
# Frozen statements: recursive competitive equilibrium and exact aggregation

Headline statements of `Macro/DP/RecursiveCompetitive.lean`, copied verbatim
after the context-isolated adversarial review (record in
`Audit/REVIEW-recursive-competitive.md`). Each statement is closed by the
library theorem, so this file stops compiling if a library statement is ever
weakened.
-/
module

public import EconLean.Macro.DP.RecursiveCompetitive

@[expose] public section

namespace Econ.Audit

open Filter Topology Set Finset Real Econ Econ.CompetitiveGrowth

theorem frozen_rce_hhOptimal_of_euler {β : ℝ} (hβ0 : 0 ≤ β) {r w : ℕ → ℝ} (hr : ∀ t, 0 ≤ r t)
    {a₀ : ℝ} {a : ℕ → ℝ} (hfeas : HHFeasible r w a₀ a)
    (heuler : ∀ t, β * (r (t + 1) / (r (t + 1) * a (t + 1) + w (t + 1) - a (t + 2))) =
      1 / (r t * a t + w t - a (t + 1)))
    (htvc : Tendsto (fun n => β ^ n * (r n / (r n * a n + w n - a (n + 1))) * a n) atTop
      (𝓝 0)) :
    HHOptimal β r w a₀ a :=
  Econ.CompetitiveGrowth.hhOptimal_of_euler hβ0 hr hfeas heuler htvc

theorem frozen_rce_isRCE_brockMirman {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsRCE α β (rental α) (wage α) (fun K => α * β * K ^ α) (fun k K => β * rental α K * k) :=
  Econ.CompetitiveGrowth.isRCE_brockMirman hα0 hα1 hβ0 hβ1

theorem frozen_rce_isRCE_unique {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {r w H : ℝ → ℝ} {g : ℝ → ℝ → ℝ} (h : IsRCE α β r w H g) {K : ℝ}
    (hK : 0 < K) :
    H K = α * β * K ^ α ∧ r K = rental α K ∧ w K = wage α K :=
  Econ.CompetitiveGrowth.isRCE_unique hα0 hα1 hβ0 hβ1 h hK

theorem frozen_rce_aggregate_capital {α β : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) {ι : Type*} (s : Finset ι) (μ : ι → ℝ) (k₀ : ι → ℝ) {K₀ : ℝ}
    (hK₀ : 0 < K₀) (hmean : ∑ i ∈ s, μ i * k₀ i = K₀) (t : ℕ) :
    ∑ i ∈ s, μ i * indPath (fun k K => β * rental α K * k) (fun K => α * β * K ^ α) K₀ (k₀ i) t =
      aggPath (fun K => α * β * K ^ α) K₀ t :=
  Econ.CompetitiveGrowth.aggregate_capital hα0 hβ0 s μ k₀ hK₀ hmean t

theorem frozen_rce_relative_wealth_const {α β : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) {K₀ k₀ : ℝ} (hK₀ : 0 < K₀) (t : ℕ) :
    indPath (fun k K => β * rental α K * k) (fun K => α * β * K ^ α) K₀ k₀ t /
      aggPath (fun K => α * β * K ^ α) K₀ t = k₀ / K₀ :=
  Econ.CompetitiveGrowth.relative_wealth_const hα0 hβ0 hK₀ t

theorem frozen_rce_heterogeneous_equilibrium {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {ι : Type*} (s : Finset ι) (μ : ι → ℝ) (k₀ : ι → ℝ)
    (_hμ : ∀ i ∈ s, 0 ≤ μ i) (hμ1 : ∑ i ∈ s, μ i = 1)
    (hk₀ : ∀ i ∈ s, 0 ≤ k₀ i) {K₀ : ℝ} (hK₀ : 0 < K₀)
    (hmean : ∑ i ∈ s, μ i * k₀ i = K₀) :
    let Ks := planOf (fun K => α * β * K ^ α) K₀
    let ks := fun i => indPath (fun k K => β * rental α K * k) (fun K => α * β * K ^ α) K₀ (k₀ i)
    (∀ i ∈ s, HHOptimal β (fun t => rental α (Ks t)) (fun t => wage α (Ks t)) (k₀ i) (ks i)) ∧
    (∀ t, ∑ i ∈ s, μ i * ks i t = Ks t) ∧
    (∀ t, IsFirmOptimal α (rental α (Ks t)) (wage α (Ks t)) (Ks t)) ∧
    (∀ t, ∑ i ∈ s, μ i * (rental α (Ks t) * ks i t + wage α (Ks t) - ks i (t + 1)) +
      Ks (t + 1) = Ks t ^ α) :=
  Econ.CompetitiveGrowth.heterogeneous_equilibrium hα0 hα1 hβ0 hβ1 s μ k₀ _hμ hμ1 hk₀ hK₀ hmean

end Econ.Audit
