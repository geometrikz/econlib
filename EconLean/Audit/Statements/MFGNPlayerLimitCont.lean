/-
# Frozen statements: limits of N-player equilibria with continuous costs

Headline statements of `Macro/MFG/NPlayerLimitCont.lean`, copied verbatim after
the context-isolated adversarial review (record in
`Audit/REVIEW-mfg-nplayer-limit-cont.md`). Each statement is closed by the
library theorem, so this file stops compiling if a library statement is ever
weakened.
-/
module

public import EconLean.Macro.MFG.NPlayerLimitCont

@[expose] public section

universe u

namespace Econ.Audit

open Finset Filter Topology Econ.MFG Econ.MFG.Game

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem frozen_mfglc_abs_iidMean_sub_le_uniform (g : Game X) {F : (X → ℝ) → X → ℝ} (x : X)
    (hF : ContinuousOn (fun μ => F μ x) g.distSet) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : X → ℝ, IsDist m → ∀ (Q : Type u) [Fintype Q] [DecidableEq Q],
      0 < Fintype.card Q →
      |iidMean m (fun z : Q → X => F (emp z) x) - F m x| ≤ η + C / Fintype.card Q :=
  abs_iidMean_sub_le_uniform g x hF hη

theorem frozen_mfglc_cost_le_of_isEpsNash_of_bound (g : Game X) {P : Type*} [Fintype P] [DecidableEq P]
    (hP : 1 < Fintype.card P) {α : Policy X} (hα : α.Admissible) {ε : ℝ}
    (hN : g.IsEpsNash (fun _ : P => α) ε) {δ : ℝ}
    (hFb : ∀ i : P, ∀ t < g.T, ∀ x, |iidMean (g.flow α t)
      (fun z : {j // j ≠ i} → X => g.F t (emp z) x) - g.F t (g.flow α t) x| ≤ δ)
    (hGb : ∀ i : P, ∀ x, |iidMean (g.flow α g.T)
      (fun z : {j // j ≠ i} → X => g.G (emp z) x) - g.G (g.flow α g.T) x| ≤ δ)
    {β : Policy X} (hβ : β.Admissible) :
    g.cost α (g.flow α) ≤ g.cost β (g.flow α) + ε + 2 * ((g.T + 1) * δ) :=
  g.cost_le_of_isEpsNash_of_bound hP hα hN hFb hGb hβ

theorem frozen_mfglc_cost_le_of_isEpsNash_cont (g : Game X) (hF : ∀ t < g.T, ContinuousOn (g.F t) g.distSet)
    (hG : ContinuousOn g.G g.distSet) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Type u) [Fintype P] [DecidableEq P], 1 < Fintype.card P →
      ∀ {α : Policy X}, α.Admissible → ∀ {ε : ℝ}, g.IsEpsNash (fun _ : P => α) ε →
      ∀ {β : Policy X}, β.Admissible →
        g.cost α (g.flow α) ≤
          g.cost β (g.flow α) + ε + 2 * ((g.T + 1) * (η + C / (Fintype.card P - 1))) :=
  g.cost_le_of_isEpsNash_cont hF hG hη

theorem frozen_mfglc_isEquilibrium_of_tendsto_all_cont (g : Game X) {P : ℕ → Type u} [∀ n, Fintype (P n)]
    [∀ n, DecidableEq (P n)] (hP : Tendsto (fun n => Fintype.card (P n)) atTop atTop)
    {α : ℕ → Policy X} (hα : ∀ n, (α n).Admissible) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hN : ∀ n, g.IsEpsNash (fun _ : P n => α n) (ε n))
    {a : Policy X} (hlim : ∀ t x y, Tendsto (fun n => α n t x y) atTop (𝓝 (a t x y)))
    (hFc : ∀ t < g.T, ContinuousOn (g.F t) g.distSet) (hGc : ContinuousOn g.G g.distSet)
    (hL : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) {p | IsDist p}) :
    g.IsEquilibrium a (g.flow a) :=
  g.isEquilibrium_of_tendsto_all_cont hP hα hε hN hlim hFc hGc hL

theorem frozen_mfglc_isEquilibrium_of_tendsto_cont (g : Game X) {P : ℕ → Type u} [∀ n, Fintype (P n)]
    [∀ n, DecidableEq (P n)] (hP : Tendsto (fun n => Fintype.card (P n)) atTop atTop)
    {α : ℕ → Policy X} (hα : ∀ n, (α n).Admissible) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hN : ∀ n, g.IsEpsNash (fun _ : P n => α n) (ε n))
    {a : Policy X} (hlim : ∀ t < g.T, ∀ x y, Tendsto (fun n => α n t x y) atTop (𝓝 (a t x y)))
    (hFc : ∀ t < g.T, ContinuousOn (g.F t) g.distSet) (hGc : ContinuousOn g.G g.distSet)
    (hL : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) {p | IsDist p}) :
    g.IsEquilibrium (g.trunc a) (g.flow (g.trunc a)) :=
  g.isEquilibrium_of_tendsto_cont hP hα hε hN hlim hFc hGc hL

theorem frozen_mfglc_exists_isEquilibrium_of_isEpsNash_cont (g : Game X) {P : ℕ → Type u} [∀ n, Fintype (P n)]
    [∀ n, DecidableEq (P n)] (hP : Tendsto (fun n => Fintype.card (P n)) atTop atTop)
    {α : ℕ → Policy X} (hα : ∀ n, (α n).Admissible) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hN : ∀ n, g.IsEpsNash (fun _ : P n => α n) (ε n))
    (hFc : ∀ t < g.T, ContinuousOn (g.F t) g.distSet) (hGc : ContinuousOn g.G g.distSet)
    (hL : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) {p | IsDist p}) :
    ∃ (a : Policy X) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ t < g.T, ∀ x y, Tendsto (fun n => α (φ n) t x y) atTop (𝓝 (a t x y))) ∧
      g.IsEquilibrium a (g.flow a) :=
  g.exists_isEquilibrium_of_isEpsNash_cont hP hα hε hN hFc hGc hL

end Econ.Audit
