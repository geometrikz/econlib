/-
# Frozen statements: limits of N-player equilibria

Headline statements of `Macro/MFG/NPlayerLimit.lean`, copied verbatim after the
context-isolated adversarial review (record in `Audit/REVIEW-mfg-nplayer-limit.md`).
Each statement is closed by the library theorem, so this file stops compiling
if a library statement is ever weakened.
-/
module

public import EconLean.Macro.MFG.NPlayerLimit

@[expose] public section

universe u

namespace Econ.Audit

open Finset Filter Topology Econ.MFG Econ.MFG.Game

variable {X : Type*} [Fintype X] [DecidableEq X] (g : Game X)

theorem frozen_mfgl_cost_le_of_isEpsNash {P : Type*} [Fintype P] [DecidableEq P] (hP : 1 < Fintype.card P)
    {α : Policy X} (hα : α.Admissible) {ε : ℝ} (hN : g.IsEpsNash (fun _ : P => α) ε)
    {K : ℝ} (hK : 0 ≤ K)
    (hFL : ∀ t < g.T, ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.F t μ x - g.F t ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    (hGL : ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.G μ x - g.G ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    {β : Policy X} (hβ : β.Admissible) :
    g.cost α (g.flow α) ≤
      g.cost β (g.flow α) + ε + 2 * ((g.T + 1) * (K / Real.sqrt (Fintype.card P - 1))) :=
  g.cost_le_of_isEpsNash hP hα hN hK hFL hGL hβ

omit [DecidableEq X] in
theorem frozen_mfgl_admissible_of_tendsto {α : ℕ → Policy X} (hα : ∀ n, (α n).Admissible) {a : Policy X}
    (hlim : ∀ t x y, Tendsto (fun n => α n t x y) atTop (𝓝 (a t x y))) : a.Admissible :=
  admissible_of_tendsto hα hlim

theorem frozen_mfgl_isEquilibrium_of_tendsto_all {P : ℕ → Type u} [∀ n, Fintype (P n)]
    [∀ n, DecidableEq (P n)] (hP : Tendsto (fun n => Fintype.card (P n)) atTop atTop)
    {α : ℕ → Policy X} (hα : ∀ n, (α n).Admissible) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hN : ∀ n, g.IsEpsNash (fun _ : P n => α n) (ε n))
    {a : Policy X} (hlim : ∀ t x y, Tendsto (fun n => α n t x y) atTop (𝓝 (a t x y)))
    {K : ℝ} (hK : 0 ≤ K)
    (hFL : ∀ t < g.T, ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.F t μ x - g.F t ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    (hGL : ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.G μ x - g.G ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    (hL : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) {p | IsDist p}) :
    g.IsEquilibrium a (g.flow a) :=
  g.isEquilibrium_of_tendsto_all hP hα hε hN hlim hK hFL hGL hL

theorem frozen_mfgl_isEquilibrium_of_tendsto {P : ℕ → Type u} [∀ n, Fintype (P n)]
    [∀ n, DecidableEq (P n)] (hP : Tendsto (fun n => Fintype.card (P n)) atTop atTop)
    {α : ℕ → Policy X} (hα : ∀ n, (α n).Admissible) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hN : ∀ n, g.IsEpsNash (fun _ : P n => α n) (ε n))
    {a : Policy X} (hlim : ∀ t < g.T, ∀ x y, Tendsto (fun n => α n t x y) atTop (𝓝 (a t x y)))
    {K : ℝ} (hK : 0 ≤ K)
    (hFL : ∀ t < g.T, ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.F t μ x - g.F t ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    (hGL : ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.G μ x - g.G ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    (hL : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) {p | IsDist p}) :
    g.IsEquilibrium (g.trunc a) (g.flow (g.trunc a)) :=
  g.isEquilibrium_of_tendsto hP hα hε hN hlim hK hFL hGL hL

theorem frozen_mfgl_exists_isEquilibrium_of_isEpsNash {P : ℕ → Type u} [∀ n, Fintype (P n)]
    [∀ n, DecidableEq (P n)] (hP : Tendsto (fun n => Fintype.card (P n)) atTop atTop)
    {α : ℕ → Policy X} (hα : ∀ n, (α n).Admissible) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hN : ∀ n, g.IsEpsNash (fun _ : P n => α n) (ε n))
    {K : ℝ} (hK : 0 ≤ K)
    (hFL : ∀ t < g.T, ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.F t μ x - g.F t ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    (hGL : ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.G μ x - g.G ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    (hL : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) {p | IsDist p}) :
    ∃ (a : Policy X) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ t < g.T, ∀ x y, Tendsto (fun n => α (φ n) t x y) atTop (𝓝 (a t x y))) ∧
      g.IsEquilibrium a (g.flow a) :=
  g.exists_isEquilibrium_of_isEpsNash hP hα hε hN hK hFL hGL hL

theorem frozen_mfgl_trunc_of_lt (a : Policy X) {t : ℕ} (ht : t < g.T) : g.trunc a t = a t :=
  g.trunc_of_lt a ht

theorem frozen_mfgl_isEquilibrium_of_tendsto_of_admissible {P : ℕ → Type u} [∀ n, Fintype (P n)]
    [∀ n, DecidableEq (P n)] (hP : Tendsto (fun n => Fintype.card (P n)) atTop atTop)
    {α : ℕ → Policy X} (hα : ∀ n, (α n).Admissible) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hN : ∀ n, g.IsEpsNash (fun _ : P n => α n) (ε n))
    {a : Policy X} (ha : a.Admissible)
    (hlim : ∀ t < g.T, ∀ x y, Tendsto (fun n => α n t x y) atTop (𝓝 (a t x y)))
    {K : ℝ} (hK : 0 ≤ K)
    (hFL : ∀ t < g.T, ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.F t μ x - g.F t ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    (hGL : ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.G μ x - g.G ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    (hL : ∀ t < g.T, ∀ x, ContinuousOn (g.L t x) {p | IsDist p}) :
    g.IsEquilibrium a (g.flow a) :=
  g.isEquilibrium_of_tendsto_of_admissible hP hα hε hN ha hlim hK hFL hGL hL

end Econ.Audit
