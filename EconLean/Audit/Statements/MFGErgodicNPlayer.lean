/-
# Frozen statements: ergodic mean field equilibria as approximate N-player equilibria

Headline statements of `Macro/MFG/ErgodicNPlayer.lean`, copied verbatim after
the context-isolated adversarial review (record in
`Audit/REVIEW-mfg-ergodic-nplayer.md`). Each statement is closed by the
library theorem. The definition pins guarantee only that the frozen
statements unfold to the same terms as the library's; `Inv`, `payoff`,
`IsErgodicEq`, `congGame` and `congStay` are pinned in
`Audit/Statements/MFGErgodic`.
-/
module

public import EconLean.Macro.MFG.ErgodicNPlayer

@[expose] public section

namespace Econ.ErgMFG.Audit

open Finset Econ Econ.StatMFG Econ.ErgMFG Econ.ErgMFG.ErgGame

section Main

variable {X A : Type*} [Fintype X] [Fintype A] (g : ErgGame X A)

omit [Fintype A] in
theorem frozen_ernp_l1_eq (m m' : X → ℝ) : l1 m m' = ∑ y, |m y - m' y| := rfl

theorem frozen_ernp_isLipschitz_iff (L : ℝ) :
    g.IsLipschitz L ↔ 0 ≤ L ∧ ∀ m m' x a, |g.r m x a - g.r m' x a| ≤ L * l1 m m' := Iff.rfl

omit [Fintype X] in
theorem frozen_ernp_devPop_eq (N : ℕ) (ρ σ : X × A → ℝ) (y : X) :
    devPop N ρ σ y = ((N - 1 : ℝ) / N) * marg ρ y + (1 / N) * marg σ y := rfl

theorem frozen_ernp_payoff_sub_le {L : ℝ} (hL : g.IsLipschitz L) {σ : X × A → ℝ} (hσ : σ ∈ SA X A)
    (m m' : X → ℝ) : g.payoff m σ - g.payoff m' σ ≤ L * l1 m m' :=
  g.payoff_sub_le hL hσ m m'

theorem frozen_ernp_l1_devPop_le {N : ℕ} (hN : 0 < N) {ρ σ : X × A → ℝ} (hρ : ρ ∈ SA X A)
    (hσ : σ ∈ SA X A) : l1 (devPop N ρ σ) (marg ρ) ≤ 2 / N :=
  l1_devPop_le hN hρ hσ

theorem frozen_ernp_epsNash {L : ℝ} (hL : g.IsLipschitz L) {ρ : X × A → ℝ} (h : g.IsErgodicEq ρ)
    {N : ℕ} (hN : 0 < N) {σ : X × A → ℝ} (hσ : σ ∈ g.Inv) :
    g.payoff (devPop N ρ σ) σ ≤ g.payoff (marg ρ) ρ + 2 * L / N :=
  g.epsNash hL h hN hσ

end Main

theorem frozen_ernp_cong_isLipschitz : congGame.IsLipschitz 1 :=
  cong_isLipschitz

theorem frozen_ernp_cong_epsNash {N : ℕ} (hN : 0 < N) {σ : Fin 2 × Fin 2 → ℝ} (hσ : σ ∈ congGame.Inv) :
    congGame.payoff (ErgGame.devPop N congStay σ) σ ≤
      congGame.payoff (marg congStay) congStay + 2 / N :=
  cong_epsNash hN hσ

end Econ.ErgMFG.Audit
