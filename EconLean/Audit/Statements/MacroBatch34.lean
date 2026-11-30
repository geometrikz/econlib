/-
# Frozen statements: Uzawa's theorem and semi-endogenous growth

Headline statements copied verbatim after context-isolated adversarial review
(2026-11-30; see `Audit/REVIEW-macro-batch34.md`). Each is closed by the
library theorem, so if a library statement is weakened this file stops
compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Macro.Growth.Uzawa
public import EconLean.Macro.Growth.SemiEndogenous

@[expose] public section

namespace Econ.Audit

open Real Filter Topology

theorem frozen_uzawa34_rates {F : ℝ → ℝ → ℝ → ℝ} {δ n L0 K0 Y0 C0 gK gY gC : ℝ}
    (h : Econ.Uzawa.IsBGP F δ n L0 K0 Y0 C0 gK gY gC) : gY = gK ∧ gC = gK :=
  Econ.Uzawa.growth_rates_equal h

theorem frozen_uzawa34_uzawa {F : ℝ → ℝ → ℝ → ℝ} {δ n L0 K0 Y0 C0 gK gY gC : ℝ}
    (h : Econ.Uzawa.IsBGP F δ n L0 K0 Y0 C0 gK gY gC)
    (hcrs : ∀ lam K L, 0 < lam → 0 < K → 0 < L → F (lam * K) (lam * L) 0 = lam * F K L 0) :
    ∃ A : ℝ → ℝ, A 0 = 1 ∧ (∀ t, HasDerivAt A ((gY - n) * A t) t) ∧
      ∀ t, 0 ≤ t → Y0 * exp (gY * t) = F (K0 * exp (gK * t)) (A t * (L0 * exp (n * t))) 0 :=
  Econ.Uzawa.uzawa h hcrs

theorem frozen_jones34_tendsto (P : Econ.SemiEndogenous.Params) {A : ℝ → ℝ}
    (hA : P.IsPath A) : Tendsto (P.gA A) atTop (𝓝 (P.lam * P.n / (1 - P.φ))) :=
  P.tendsto_gA hA

theorem frozen_jones34_gA_eq (P : Econ.SemiEndogenous.Params) {A : ℝ → ℝ}
    (hA : P.IsPath A) {t : ℝ} (ht : 0 < t) : P.gA A t = deriv A t / A t :=
  P.gA_eq hA ht

theorem frozen_jones34_exists (P : Econ.SemiEndogenous.Params) {A0 : ℝ} (hA0 : 0 < A0) :
    ∃ A, P.IsPath A ∧ A 0 = A0 :=
  P.exists_path hA0

theorem frozen_jones34_zero (P : Econ.SemiEndogenous.Params) {A : ℝ → ℝ} (hA : P.IsPath A)
    (hn0 : P.n = 0) : Tendsto (P.gA A) atTop (𝓝 0) :=
  P.tendsto_gA_zero hA hn0

end Econ.Audit
