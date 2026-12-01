/-
# Frozen statements: Brunnermeier–Sannikov (tractable, log utility)

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch43.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.Credit.BrunnermeierSannikov

@[expose] public section

namespace Econ.Audit

open Filter Topology Set

theorem frozen_brusan43_q_eq (P : Econ.BruSan.Params) {U : Set ℝ} {q ψ σq ση : ℝ → ℝ}
    (h : P.IsMarkovEq U q ψ σq ση) {η : ℝ} (hη : η ∈ U) :
    q η = P.qOf (ψ η) ∧ (q η < P.qOf 1 ↔ ψ η < 1) :=
  ⟨P.q_eq h hη, P.fire_sale h hη⟩

theorem frozen_brusan43_amplification (P : Econ.BruSan.Params) {U : Set ℝ}
    {q ψ σq ση : ℝ → ℝ} (h : P.IsMarkovEq U q ψ σq ση) {η : ℝ} (hη : η ∈ U) :
    0 < 1 - (ψ η - η) * deriv q η / q η ∧
      P.σ + σq η = P.σ / (1 - (ψ η - η) * deriv q η / q η) ∧
      (0 ≤ deriv q η → P.σ ≤ P.σ + σq η) ∧
      (0 < deriv q η → η < ψ η → P.σ < P.σ + σq η) :=
  P.amplification h hη

theorem frozen_brusan43_psi_crisis (P : Econ.BruSan.Params) {U : Set ℝ} {q ψ σq ση : ℝ → ℝ}
    (h : P.IsMarkovEq U q ψ σq ση) {η : ℝ} (hη : η ∈ U) (hψ : ψ η < 1) :
    ψ η = η + η * (1 - η) * (P.a - P.ah) / (q η * (P.σ + σq η) ^ 2) ∧ η < ψ η :=
  P.psi_crisis h hη hψ

theorem frozen_brusan43_crisis_near_zero (P : Econ.BruSan.Params) {U : Set ℝ}
    {q ψ σq ση : ℝ → ℝ} (h : P.IsMarkovEq U q ψ σq ση) {η : ℝ} (hη : η ∈ U)
    (hq' : 0 ≤ deriv q η) (hlow : η < P.etaStar) : ψ η < 1 ∧ q η < P.qOf 1 :=
  P.crisis_near_zero h hη hq' hlow

theorem frozen_brusan43_normal_times (P : Econ.BruSan.Params) {U : Set ℝ}
    {q ψ σq ση : ℝ → ℝ} (h : P.IsMarkovEq U q ψ σq ση) {η : ℝ} (hη : η ∈ U)
    (hloc : ∀ᶠ e in 𝓝 η, e ∈ U ∧ ψ e = 1) : σq η = 0 ∧ P.σ + σq η = P.σ :=
  P.normal_times h hη hloc

theorem frozen_brusan43_corner (P : Econ.BruSan.Params) (hstar : P.etaStar < 1) :
    (Ico P.etaStar 1).Nonempty ∧ P.IsMarkovEq (Ico P.etaStar 1) (fun _ => P.qOf 1) (fun _ => 1)
      (fun _ => 0) (fun η => (1 / η - 1) * P.σ) :=
  P.corner_isMarkovEq hstar

theorem frozen_brusan43_crisis_witness (P : Econ.BruSan.Params) :
    ∃ (η₀ : ℝ) (q ψ σq ση : ℝ → ℝ), P.IsMarkovEq {η₀} q ψ σq ση ∧
      ψ η₀ < 1 ∧ η₀ < ψ η₀ ∧ 0 < deriv q η₀ ∧ 0 < σq η₀ :=
  P.crisis_witness

end Econ.Audit
