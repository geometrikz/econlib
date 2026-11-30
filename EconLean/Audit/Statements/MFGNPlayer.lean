/-
# Frozen statements: mean field equilibria are approximate N-player equilibria

Headline statements of `Macro/MFG/NPlayer.lean`, copied verbatim after the
context-isolated adversarial review (record in `Audit/REVIEW-mfg-nplayer.md`).
Each statement is closed by the library theorem, so this file stops compiling
if a library statement is ever weakened.
-/
module

public import EconLean.Macro.MFG.NPlayer

@[expose] public section

namespace Econ.Audit

open Finset Econ.MFG Econ.MFG.Game

theorem frozen_mfgn_emp_eq {X Q : Type*} [Fintype X] [DecidableEq X] [Fintype Q]
    (z : Q → X) (x : X) :
    emp z x = ((univ.filter fun j => z j = x).card : ℝ) / Fintype.card Q :=
  rfl

theorem frozen_mfgn_iidMean_eq {X Q : Type*} [Fintype X] [DecidableEq X] [Fintype Q]
    [DecidableEq Q] (m : X → ℝ)
    (h : (Q → X) → ℝ) :
    iidMean m h = ∑ z : Q → X, (∏ j, m (z j)) * h z :=
  rfl

theorem frozen_mfgn_profLaw_eq {X P : Type*} [Fintype X] (g : Game X) [Fintype P]
    (pol : P → Policy X) (t : ℕ) (y : P → X) :
    g.profLaw pol t y = ∏ k, g.flow (pol k) t (y k) :=
  rfl

theorem frozen_mfgn_profLaw_succ {X P : Type*} [Fintype X] (g : Game X) [Fintype P]
    [DecidableEq P] (pol : P → Policy X) (t : ℕ) (y : P → X) :
    g.profLaw pol (t + 1) y = ∑ y' : P → X, g.profLaw pol t y' * ∏ k, pol k t (y' k) (y k) :=
  g.profLaw_succ pol t y

theorem frozen_mfgn_costN_eq {X P : Type*} [Fintype X] [DecidableEq X] (g : Game X) [Fintype P]
    [DecidableEq P] (pol : P → Policy X) (i : P) :
    g.costN pol i =
      ∑ t ∈ range g.T, ∑ y : P → X, g.profLaw pol t y *
          (g.L t (y i) (pol i t (y i)) + g.F t (emp fun j : {j // j ≠ i} => y j) (y i)) +
        ∑ y : P → X, g.profLaw pol g.T y * g.G (emp fun j : {j // j ≠ i} => y j) (y i) :=
  rfl

theorem frozen_mfgn_isEpsNash_iff {X P : Type*} [Fintype X] [DecidableEq X] (g : Game X)
    [Fintype P] [DecidableEq P] (pol : P → Policy X) (ε : ℝ) :
    g.IsEpsNash pol ε ↔ ∀ i (β : Policy X), β.Admissible →
      g.costN pol i ≤ g.costN (Function.update pol i β) i + ε :=
  Iff.rfl

theorem frozen_mfgn_iidMean_sqDist_le {X Q : Type*} [Fintype X] [DecidableEq X] [Fintype Q]
    [DecidableEq Q]
    {m : X → ℝ} (hm : IsDist m) (hQ : 0 < Fintype.card Q) :
    iidMean m (fun z : Q → X => ∑ x, (emp z x - m x) ^ 2) ≤ 1 / Fintype.card Q :=
  iidMean_sqDist_le hm hQ

theorem frozen_mfgn_isEpsNash_of_isEquilibrium {X P : Type*} [Fintype X] [DecidableEq X]
    (g : Game X) [Fintype P] [DecidableEq P] {α : Policy X} {m : ℕ → X → ℝ}
    (h : g.IsEquilibrium α m) {K : ℝ} (hK : 0 ≤ K)
    (hFL : ∀ t < g.T, ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.F t μ x - g.F t ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    (hGL : ∀ μ ν, IsDist μ → IsDist ν → ∀ x,
      |g.G μ x - g.G ν x| ≤ K * Real.sqrt (∑ y, (μ y - ν y) ^ 2))
    (hP : 1 < Fintype.card P) :
    g.IsEpsNash (fun _ : P => α) (2 * ((g.T + 1) * (K / Real.sqrt (Fintype.card P - 1)))) :=
  g.isEpsNash_of_isEquilibrium h hK hFL hGL hP

theorem frozen_mfgn_tendsto_epsNash_bound (T : ℕ) (K : ℝ) :
    Filter.Tendsto (fun N : ℕ => 2 * ((T + 1) * (K / Real.sqrt ((N : ℝ) - 1))))
      Filter.atTop (nhds 0) :=
  tendsto_epsNash_bound T K

end Econ.Audit
