/-
# Frozen statements: large-game approximation with continuous costs

Headline statements of `Macro/MFG/NPlayerCont.lean`, copied verbatim after the
context-isolated adversarial review (record in `Audit/REVIEW-mfg-nplayer-cont.md`).
Each statement is closed by the library theorem, so this file stops compiling
if a library statement is ever weakened.
-/
module

public import EconLean.Macro.MFG.NPlayerCont

@[expose] public section

universe u

namespace Econ.Audit

open Finset Econ.MFG Econ.MFG.Game

theorem frozen_mfgc_abs_iidMean_sub_le_of_continuousOn {X : Type*} [Fintype X] [DecidableEq X]
    (g : Game X) {m : X → ℝ} (hm : IsDist m)
    {F : (X → ℝ) → X → ℝ} (x : X) (hF : ContinuousOn (fun μ => F μ x) g.distSet)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Type u) [Fintype Q] [DecidableEq Q], 0 < Fintype.card Q →
      |iidMean m (fun z : Q → X => F (emp z) x) - F m x| ≤ η + C / Fintype.card Q :=
  abs_iidMean_sub_le_of_continuousOn g hm x hF hη

theorem frozen_mfgc_isEpsNash_eventually {X : Type*} [Fintype X] [DecidableEq X] (g : Game X)
    {α : Policy X} {m : ℕ → X → ℝ} (h : g.IsEquilibrium α m)
    (hF : ∀ t < g.T, ContinuousOn (g.F t) g.distSet) (hG : ContinuousOn g.G g.distSet)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (P : Type u) [Fintype P] [DecidableEq P], N₀ ≤ Fintype.card P →
      g.IsEpsNash (fun _ : P => α) ε :=
  g.isEpsNash_eventually h hF hG hε

end Econ.Audit
