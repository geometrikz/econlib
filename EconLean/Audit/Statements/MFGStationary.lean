/-
# Frozen statements: stationary equilibria of discounted mean field games

Headline statements of `Macro/MFG/Stationary.lean`, copied verbatim after the
context-isolated adversarial review (record in
`Audit/REVIEW-mfg-stationary.md`). Each statement is closed by the library
theorem. The definition pins guarantee only that the frozen statements unfold
to the same terms as the library's.
-/
module

public import EconLean.Macro.MFG.Stationary

@[expose] public section

namespace Econ.StatMFG.Audit

open Finset Filter Topology Function Econ Econ.StatMFG Econ.StatMFG.Game

section Defs

variable {X A : Type*} [Fintype X] [Fintype A]

omit [Fintype X] in
theorem frozen_sm_isPolicy_iff (α : X → A → ℝ) :
    IsPolicy α ↔ ∀ x, (∀ a, 0 ≤ α x a) ∧ ∑ a, α x a = 1 := Iff.rfl

omit [Fintype X] in
theorem frozen_sm_marg_eq (ρ : X × A → ℝ) (x : X) : marg ρ x = ∑ a, ρ (x, a) := rfl

theorem frozen_sm_SA_eq : SA X A = {ρ | (∀ p, 0 ≤ ρ p) ∧ ∑ p, ρ p = 1} := rfl

variable [Nonempty A] (g : Game X A)

omit [Nonempty A] in
theorem frozen_sm_qOf_eq (m v : X → ℝ) (x : X) (a : A) :
    g.qOf m v x a = g.r m x a + g.β * ∑ y, g.P x a y * v y := rfl

theorem frozen_sm_bellOp_eq (m v : X → ℝ) (x : X) :
    g.bellOp m v x = univ.sup' univ_nonempty (g.qOf m v x) := rfl

theorem frozen_sm_V_fixed (m : X → ℝ) : g.bellOp m (g.V m) = g.V m := g.bellOp_V m

theorem frozen_sm_Q_eq (m : X → ℝ) (x : X) (a : A) : g.Q m x a = g.qOf m (g.V m) x a := rfl

omit [Nonempty A] in
theorem frozen_sm_polOp_eq (m : X → ℝ) (α : X → A → ℝ) (v : X → ℝ) (x : X) :
    g.polOp m α v x = ∑ a, α x a * g.qOf m v x a := rfl

omit [Nonempty A] in
theorem frozen_sm_polVal_fixed (m : X → ℝ) {α : X → A → ℝ} (hα : IsPolicy α) :
    g.polOp m α (g.polVal m α) = g.polVal m α := g.polOp_polVal m hα

theorem frozen_sm_isGreedy_iff (m : X → ℝ) (α : X → A → ℝ) :
    g.IsGreedy m α ↔ ∀ x a, 0 < α x a → ∀ a', g.Q m x a' ≤ g.Q m x a := Iff.rfl

omit [Nonempty A] in
theorem frozen_sm_isStationaryMFE_iff (α : X → A → ℝ) (m : X → ℝ) :
    g.IsStationaryMFE α m ↔ (m ∈ Distributions X ∧ IsPolicy α ∧
      (∀ y, ∑ x, m x * ∑ a, α x a * g.P x a y = m y) ∧
      ∀ α', IsPolicy α' → ∀ x, g.polVal m α' x ≤ g.polVal m α x) := Iff.rfl

theorem frozen_sm_bestSA_eq (ρ : X × A → ℝ) : g.bestSA ρ =
    {ρ' | ρ' ∈ SA X A ∧ (∀ y, ∑ x, ∑ a, ρ' (x, a) * g.P x a y = marg ρ' y) ∧
      ∀ x a a', ρ' (x, a) * (g.Q (marg ρ) x a' - g.Q (marg ρ) x a) ≤ 0} := rfl

omit [Nonempty A] in
theorem frozen_sm_rGap_eq (m m' : X → ℝ) :
    g.rGap m m' = ∑ x, ∑ a, |g.r m x a - g.r m' x a| := rfl

theorem frozen_sm_polOf_eq [DecidableEq A] (ρ : X × A → ℝ) (x : X) (a : A) :
    g.polOf ρ x a = if 0 < marg ρ x then ρ (x, a) / marg ρ x
      else if a = g.greedyAct (marg ρ) x then 1 else 0 := rfl

theorem frozen_sm_greedyAct_spec (m : X → ℝ) (x : X) (a' : A) :
    g.Q m x a' ≤ g.Q m x (g.greedyAct m x) := g.greedyAct_spec m x a'

theorem frozen_sm_isStationaryEq_iff (ρ : X × A → ℝ) :
    g.IsStationaryEq ρ ↔ ρ ∈ g.bestSA ρ := Iff.rfl

end Defs

section Main

variable {X A : Type*} [Fintype X] [Fintype A] [Nonempty A] (g : Game X A)

theorem frozen_sm_V_eq_sup (m : X → ℝ) (x : X) : g.V m x = univ.sup' univ_nonempty (g.Q m x) :=
  g.V_eq_sup m x

theorem frozen_sm_dist_V_le (m m' : X → ℝ) : dist (g.V m) (g.V m') ≤ g.rGap m m' / (1 - g.β) :=
  g.dist_V_le m m'

theorem frozen_sm_continuous_V : Continuous g.V :=
  g.continuous_V

theorem frozen_sm_continuous_Q (x : X) (a : A) : Continuous fun m => g.Q m x a :=
  g.continuous_Q x a

theorem frozen_sm_polVal_greedy (m : X → ℝ) {α : X → A → ℝ} (hα : IsPolicy α) (hg : g.IsGreedy m α) :
    g.polVal m α = g.V m :=
  g.polVal_greedy m hα hg

theorem frozen_sm_polVal_le_V (m : X → ℝ) {α : X → A → ℝ} (hα : IsPolicy α) : g.polVal m α ≤ g.V m :=
  g.polVal_le_V m hα

theorem frozen_sm_exists_stationaryEq [Nonempty X] : ∃ ρ, IsStationaryEq g ρ :=
  g.exists_stationaryEq

theorem frozen_sm_isStationaryMFE_of_eq [DecidableEq A] {ρ : X × A → ℝ} (hρ : IsStationaryEq g ρ) :
    g.IsStationaryMFE (g.polOf ρ) (marg ρ) :=
  g.isStationaryMFE_of_eq hρ

theorem frozen_sm_exists_stationaryMFE [Nonempty X] : ∃ α m, g.IsStationaryMFE α m :=
  g.exists_stationaryMFE

end Main

section Example

theorem frozen_sm_exampleGame_β : exampleGame.β = 9 / 10 := rfl
theorem frozen_sm_exampleGame_P (x a y : Fin 2) :
    exampleGame.P x a y = if y = a then 1 else 0 := rfl
theorem frozen_sm_exampleGame_r (m : Fin 2 → ℝ) (x a : Fin 2) :
    exampleGame.r m x a = -m a - if a = x then 0 else 1 / 4 := rfl
theorem frozen_sm_stay_eq (x a : Fin 2) : stay x a = if a = x then 1 else 0 := rfl
theorem frozen_sm_half_eq (x : Fin 2) : half x = 1 / 2 := rfl

theorem frozen_sm_example_exists : ∃ α m, exampleGame.IsStationaryMFE α m :=
  example_exists

theorem frozen_sm_example_V : exampleGame.V half = fun _ => -5 :=
  example_V

theorem frozen_sm_example_Q (x a : Fin 2) :
    exampleGame.Q half x a = -5 - if a = x then 0 else 1 / 4 :=
  example_Q x a

theorem frozen_sm_example_isStationaryMFE : exampleGame.IsStationaryMFE stay half :=
  example_isStationaryMFE

end Example

end Econ.StatMFG.Audit
