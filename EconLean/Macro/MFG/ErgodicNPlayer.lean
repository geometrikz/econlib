/-
# Ergodic mean field equilibria are approximate equilibria of N-player games

Huang–Malhamé–Caines (2006); Carmona–Delarue, *Probabilistic Theory of Mean
Field Games* II (2018), ch. 6; Adlakha–Johari–Weintraub (2015), §5
(approximation by finite games); Kalai (2004), "Large robust games",
Econometrica 72, for the motivating idea that one player's influence vanishes
in large games.

`MFG/Ergodic` defines ergodic mean field equilibria: a stationary
state–action frequency `ρ` that maximizes the long-run average payoff
against its own state marginal. A continuum of agents is an idealization.
This file shows that an ergodic mean field equilibrium, played by each of
`N` players, is an `ε_N`-Nash equilibrium of the `N`-player game, with
`ε_N = 2 L / N` when payoffs are `L`-Lipschitz in the population
distribution.

**The `N`-player frequency game.** Each player `j` chooses a stationary
frequency `ρ_j ∈ Inv`. Player `i` is paid the long-run average payoff of
`ρ_i` against the population distribution `(1/N) Σ_j marg ρ_j`, which
**includes player `i`'s own state**: with finitely many players, one player
moves the aggregate. When every player follows `ρ`, the population is
`marg ρ`; when player `i` deviates to `σ`, it becomes
`devPop N ρ σ = ((N - 1)/N) marg ρ + (1/N) marg σ` (`devPop`).

**Results.**
* `IsLipschitz L`: `L ≥ 0` and `|r m x a - r m' x a| ≤ L Σ_y |m y - m' y|`.
* `payoff_sub_le`: against two populations, a frequency's payoffs differ by
  at most `L ‖m - m'‖₁`.
* `l1_devPop_le`: a single deviator moves the population by at most `2/N`
  in `ℓ¹`.
* `epsNash` (**the approximation theorem**): if `ρ` is an ergodic mean field
  equilibrium and payoffs are `L`-Lipschitz, no player gains more than
  `2 L / N` by deviating from the symmetric profile in which everyone plays
  `ρ`: `payoff (devPop N ρ σ) σ ≤ payoff (marg ρ) ρ + 2 L / N`.
* `cong_isLipschitz`, `cong_epsNash`: the congestion game of `MFG/Ergodic`
  is `1`-Lipschitz, so its equilibrium is a `2/N`-Nash equilibrium of every
  `N`-player version.

**Scope.** The `N`-player game is a game in long-run frequencies: payoffs
depend on the players' long-run state frequencies, not on the realized
(random) empirical distribution at each date. The two can differ even for
payoffs affine in `m` with independent players, through the player's own
state (an `O(1/N)` discrepancy), and the stochastic game is not formalized
here (the finite-horizon stochastic version is `MFG/NPlayer`). The `1/N`
rate reflects the absence of sampling noise; stochastic `N`-player
approximations typically give `O(1/√N)`. Only unilateral deviations from
the symmetric profile are considered, which is all the `ε`-Nash property
requires. `IsLipschitz` is required for all `m : X → ℝ`; only distributions
are used, and a Lipschitz payoff on the simplex extends (McShane).
-/
module

public import EconLean.Macro.MFG.Ergodic

@[expose] public section

noncomputable section

namespace Econ
namespace ErgMFG

open Finset StatMFG

namespace ErgGame

variable {X A : Type*} [Fintype X] [Fintype A] (g : ErgGame X A)

/-- The `ℓ¹` distance between population distributions. -/
def l1 (m m' : X → ℝ) : ℝ := ∑ y, |m y - m' y|

/-- Payoffs are `L`-Lipschitz in the population distribution (in `ℓ¹`). -/
def IsLipschitz (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ m m' x a, |g.r m x a - g.r m' x a| ≤ L * l1 m m'

/-- The population when every player but one follows `ρ` and the remaining
player follows `σ`, in an `N`-player game (own state included). -/
def devPop (N : ℕ) (ρ σ : X × A → ℝ) (y : X) : ℝ :=
  ((N - 1 : ℝ) / N) * marg ρ y + (1 / N) * marg σ y

/-- Payoffs of a frequency against two populations differ by at most
`L ‖m - m'‖₁`. -/
theorem payoff_sub_le {L : ℝ} (hL : g.IsLipschitz L) {σ : X × A → ℝ} (hσ : σ ∈ SA X A)
    (m m' : X → ℝ) : g.payoff m σ - g.payoff m' σ ≤ L * l1 m m' := by
  unfold payoff
  rw [← sum_sub_distrib]
  calc ∑ p, (σ p * g.r m p.1 p.2 - σ p * g.r m' p.1 p.2)
      ≤ ∑ p, σ p * (L * l1 m m') := by
        refine sum_le_sum fun p _ => ?_
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hL.2 m m' p.1 p.2)) (hσ.1 p)
    _ = L * l1 m m' := by rw [← sum_mul, hσ.2, one_mul]

omit [Fintype A] in
theorem l1_le_two {m m' : X → ℝ} (hm : m ∈ Distributions X) (hm' : m' ∈ Distributions X) :
    l1 m m' ≤ 2 := by
  unfold l1
  calc ∑ y, |m y - m' y| ≤ ∑ y, (m y + m' y) := sum_le_sum fun y _ => by
        rw [abs_le]; constructor <;> linarith [hm.1 y, hm'.1 y]
    _ = 2 := by rw [sum_add_distrib, hm.2, hm'.2]; norm_num

/-- A single deviator moves the population by at most `2/N` in `ℓ¹`. -/
theorem l1_devPop_le {N : ℕ} (hN : 0 < N) {ρ σ : X × A → ℝ} (hρ : ρ ∈ SA X A)
    (hσ : σ ∈ SA X A) : l1 (devPop N ρ σ) (marg ρ) ≤ 2 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e : ∀ y, devPop N ρ σ y - marg ρ y = (1 / N) * (marg σ y - marg ρ y) := fun y => by
    unfold devPop; field_simp; ring
  unfold l1
  simp only [e, abs_mul, abs_of_pos (one_div_pos.mpr hN'), ← mul_sum]
  have := l1_le_two (marg_mem hσ) (marg_mem hρ)
  unfold l1 at this
  calc 1 / (N : ℝ) * ∑ y, |marg σ y - marg ρ y| ≤ 1 / N * 2 := by gcongr
    _ = 2 / N := by ring

/-- **Ergodic mean field equilibria are `2L/N`-Nash equilibria of the
`N`-player frequency game.** If every other player follows the equilibrium
frequency `ρ`, a player who deviates to any stationary frequency `σ` gains at
most `2 L / N`. -/
theorem epsNash {L : ℝ} (hL : g.IsLipschitz L) {ρ : X × A → ℝ} (h : g.IsErgodicEq ρ)
    {N : ℕ} (hN : 0 < N) {σ : X × A → ℝ} (hσ : σ ∈ g.Inv) :
    g.payoff (devPop N ρ σ) σ ≤ g.payoff (marg ρ) ρ + 2 * L / N := by
  have h1 := g.payoff_sub_le hL hσ.1 (devPop N ρ σ) (marg ρ)
  have h2 := h.2 σ hσ
  have h3 := l1_devPop_le hN h.1.1 hσ.1
  have h4 : L * l1 (devPop N ρ σ) (marg ρ) ≤ L * (2 / N) := mul_le_mul_of_nonneg_left h3 hL.1
  have h5 : L * (2 / (N : ℝ)) = 2 * L / N := by ring
  linarith

end ErgGame

/-- The congestion game of `MFG/Ergodic` is `1`-Lipschitz. -/
theorem cong_isLipschitz : congGame.IsLipschitz 1 := by
  refine ⟨zero_le_one, fun m m' x a => ?_⟩
  simp only [congGame, one_mul, ErgGame.l1]
  have : |(if a = x then (0 : ℝ) else -(1 / 4)) - m x - ((if a = x then 0 else -(1 / 4)) - m' x)|
      = |m x - m' x| := by rw [← abs_neg]; congr 1; ring
  rw [this]
  exact single_le_sum (f := fun y => |m y - m' y|) (fun _ _ => abs_nonneg _) (mem_univ x)

/-- In every `N`-player version of the congestion game, half at each location
with everyone staying is a `2/N`-Nash equilibrium. (The bound is loose here: a
direct computation shows the profile is an exact Nash equilibrium; not
formalized.) -/
theorem cong_epsNash {N : ℕ} (hN : 0 < N) {σ : Fin 2 × Fin 2 → ℝ} (hσ : σ ∈ congGame.Inv) :
    congGame.payoff (ErgGame.devPop N congStay σ) σ ≤
      congGame.payoff (marg congStay) congStay + 2 / N := by
  have := congGame.epsNash cong_isLipschitz cong_isErgodicEq hN hσ
  simpa using this

end ErgMFG
end Econ
