/-
# Frozen statements: Cobb–Douglas from Pareto ideas

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch41.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.Growth.ParetoIdeas

@[expose] public section

namespace Econ.Audit

open MeasureTheory ProbabilityTheory Filter Topology

theorem frozen_pideas41_idea_tail {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {a b : Ω → ℝ} {α β K L y : ℝ} (ha : Econ.ParetoIdeas.IsPareto μ a α)
    (hb : Econ.ParetoIdeas.IsPareto μ b β) (hind : a ⟂ᵢ[μ] b) (hK : 0 < K) (hL : 0 < L)
    (hyK : K ≤ y) (hyL : L ≤ y) :
    μ {ω | y ≤ Econ.ParetoIdeas.out K L (a ω) (b ω)} =
      ENNReal.ofReal (Econ.ParetoIdeas.index α β K L * y ^ (-(α + β))) :=
  Econ.ParetoIdeas.idea_tail ha hb hind hK hL hyK hyL

theorem frozen_pideas41_best_idea_frechet {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a b : ℕ → Ω → ℝ} {α β K L z : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (ha : ∀ i, Econ.ParetoIdeas.IsPareto μ (a i) α) (hb : ∀ i, Econ.ParetoIdeas.IsPareto μ (b i) β)
    (hab : ∀ i, a i ⟂ᵢ[μ] b i) (hiid : iIndepFun (fun i ω => (a i ω, b i ω)) μ)
    (hK : 0 < K) (hL : 0 < L) (hz : 0 < z) :
    Tendsto (fun N : ℕ => μ {ω | Econ.ParetoIdeas.globalPF a b N K L ω /
        Econ.ParetoIdeas.frechetScale α β N K L < z})
      atTop (𝓝 (ENNReal.ofReal (Real.exp (-(z ^ (-(α + β))))))) :=
  Econ.ParetoIdeas.best_idea_frechet hα hβ ha hb hab hiid hK hL hz

theorem frozen_pideas41_globalPF_crs {Ω : Type*} (a b : ℕ → Ω → ℝ) (N : ℕ) {K L s : ℝ}
    (hs : 0 < s) (ω : Ω) :
    Econ.ParetoIdeas.globalPF a b N (s * K) (s * L) ω =
      s * Econ.ParetoIdeas.globalPF a b N K L ω :=
  Econ.ParetoIdeas.globalPF_crs a b N hs ω

theorem frozen_pideas41_exponents {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (N : ℕ) {K L : ℝ}
    (hK : 0 < K) (hL : 0 < L) :
    Econ.ParetoIdeas.frechetScale α β N K L =
      (N : ℝ) ^ (1 / (α + β)) * K ^ (α / (α + β)) * L ^ (β / (α + β)) :=
  Econ.ParetoIdeas.frechetScale_exponents hα hβ N hK hL

end Econ.Audit
