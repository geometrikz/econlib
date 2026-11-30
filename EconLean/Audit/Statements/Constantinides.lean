/-
# Frozen statements: representative agent under complete markets

Headline statements of `Bridges/Representative/Constantinides.lean`, copied
verbatim after the context-isolated adversarial review (record in
`Audit/REVIEW-constantinides.md`). Each statement is closed by the library
theorem, so this file stops compiling if a library statement is ever weakened.
-/
module

public import EconLean.Bridges.Representative.Constantinides

@[expose] public section

namespace Econ.Audit

open Filter Topology Set Econ Finset Constantinides Constantinides.Economy

namespace ConstantinidesFrozen

variable {I S : Type*} [Fintype I] [Fintype S] (E : Economy I S)

theorem frozen_ctd_foc {q : S → ℝ} {c : I → S → ℝ} (h : E.IsEquilibrium q c) (i : I) (s s' : S) :
    E.w s * E.u' i (c i s) / q s = E.w s' * E.u' i (c i s') / q s' :=
  E.foc h i s s'

theorem frozen_ctd_optimal_of_foc {q : S → ℝ} {i : I} {c : S → ℝ} (hc : ∀ s, 0 < c s) {μ : ℝ}
    (hμ : 0 < μ) (hfoc : ∀ s, E.w s * E.u' i (c s) = μ * q s)
    (hb : ∑ s, q s * c s = ∑ s, q s * E.e i s) (c' : S → ℝ) (hc' : E.Budget q i c') :
    E.V i c' ≤ E.V i c :=
  E.optimal_of_foc hc hμ hfoc hb c' hc'

theorem frozen_ctd_U_aggregate {q : S → ℝ} {c : I → S → ℝ} (h : E.IsEquilibrium q c) (s₀ s : S) :
    E.U (E.lam q c s₀) (∑ i, E.e i s) = ∑ i, E.lam q c s₀ i * E.u i (c i s) :=
  E.U_aggregate h s₀ s

theorem frozen_ctd_U_supergradient [Nonempty I] {q : S → ℝ} {c : I → S → ℝ}
    (h : E.IsEquilibrium q c) (s₀ s : S) {C' : ℝ} (hC : 0 < C') :
    E.U (E.lam q c s₀) C' ≤
      E.U (E.lam q c s₀) (∑ i, E.e i s) + q s / E.w s * (C' - ∑ i, E.e i s) :=
  E.U_supergradient h s₀ s hC

theorem frozen_ctd_U_hasDerivAt [Nonempty I] {q : S → ℝ} {c : I → S → ℝ}
    (h : E.IsEquilibrium q c) (s₀ s : S) :
    HasDerivAt (E.U (E.lam q c s₀)) (q s / E.w s) (∑ i, E.e i s) :=
  E.U_hasDerivAt h s₀ s

theorem frozen_ctd_lam_indep {q : S → ℝ} {c : I → S → ℝ} (h : E.IsEquilibrium q c) (s₀ s₁ : S) :
    E.lam q c s₀ = E.lam q c s₁ :=
  E.lam_indep h s₀ s₁

theorem frozen_ctd_representative_pricing [Nonempty I] {q : S → ℝ} {c : I → S → ℝ}
    (h : E.IsEquilibrium q c) (s₀ s : S) {d : ℝ}
    (hd : HasDerivAt (E.U (E.lam q c s₀)) d (∑ i, E.e i s)) : q s = E.w s * d :=
  E.representative_pricing h s₀ s hd

theorem frozen_ctd_representative_optimal [Nonempty I] {q : S → ℝ} {c : I → S → ℝ}
    (h : E.IsEquilibrium q c) (s₀ : S) (C' : S → ℝ) (hC' : ∀ s, 0 < C' s)
    (hb : ∑ s, q s * C' s ≤ ∑ s, q s * ∑ i, E.e i s) :
    ∑ s, E.w s * E.U (E.lam q c s₀) (C' s) ≤
      ∑ s, E.w s * E.U (E.lam q c s₀) (∑ i, E.e i s) :=
  E.representative_optimal h s₀ C' hC' hb

theorem frozen_ctd_example₁_equilibrium :
    example₁.IsEquilibrium ![1 / 6, 1 / 8] ![![13 / 8, 13 / 6], ![11 / 8, 11 / 6]] :=
  example₁_equilibrium

end ConstantinidesFrozen

end Econ.Audit
