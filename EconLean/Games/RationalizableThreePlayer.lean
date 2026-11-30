/-
# Three players: correlated rationalizability is strictly weaker

Fudenberg–Tirole (1991), Ch. 2 (rationalizability with independent vs correlated beliefs);
Osborne–Rubinstein (1994), §4.1, whose definition already allows correlated beliefs (their
rationalizability is `CorrRationalizable`; MWG's is `Rationalizable`); Brandenburger–Dekel
(1987).
With two players, rationalizability with independent beliefs equals rationalizability with
correlated beliefs and the limit of iterated deletion of mixed-dominated strategies
(`Games/RationalizableTwoPlayer`). With three players this fails. In `threeGame`, players `0`
and `1` are indifferent among all strategies, and player `2` picks one of four "matrices":

* `A` (`0`): `8` if both others play `0`, else `0`;
* `B` (`1`): `4` if both others play `0` or both play something else, else `0`;
* `C` (`2`): `8` if both others play something other than `0`, else `0`;
* `D` (`3`): `3` always.

`B` is a best response to the correlated belief "both play `0`, or both play `1`, with
probability `½` each" (`B`, `A` and `C` all give `4`). Against independent beliefs with
`p = P(player 0 plays 0)`, `q = P(player 1 plays 0)`, `B` earns `4pq + 4(1-p)(1-q)`, which is at
least `8pq` and `8(1-p)(1-q)` only when `pq = (1-p)(1-q)`, i.e. `p + q = 1`; then it earns
`8pq ≤ 2 < 3`. So `B` is never a best response to an independent belief.

All players use the strategy type `Fin 4`. Strategies `1`, `2`, `3` of players `0` and `1` are
payoff-identical, so merging them gives the textbook 2×2×4 game. Players `0` and `1` always get
`0`, so all their strategies are rationalizable and the failure concerns player `2` only. Only
three players are treated; dummy players would extend the example to any number (not
formalized).

* `sum_profileProb_mul_two`: under a product distribution, the expectation of `f(s₀) g(s₁)`
  is the product of the expectations (given that player `2`'s mixture sums to `1`).
* `threeGame_B_corrRationalizable`, `threeGame_B_not_rationalizable`.
* `exists_corrRationalizable_not_rationalizable`: a three-player game with a correlated-
  rationalizable strategy that is not rationalizable.
* `threeGame_B_mem_isdMixed`, `exists_isdMixed_not_rationalizable`: with three players,
  rationalizable strategies can be a strict subset of the strategies surviving iterated
  deletion of mixed-dominated strategies (the two-player equivalence fails).
* `not_atMostTwoPlayers_fin_three`: the two-player hypothesis fails for `Fin 3`.
-/
module

public import EconLean.Games.RationalizableTwoPlayer

@[expose] public section

namespace Econ

open Finset Function

/-- Indicator that a player plays strategy `0`. -/
def isZero (a : Fin 4) : ℝ := if a = 0 then 1 else 0

/-- Player `2`'s payoff from choosing `x` when players `0` and `1` play `a` and `b`. -/
def threeV (x a b : Fin 4) : ℝ :=
  if x = 0 then 8 * (isZero a * isZero b)
  else if x = 1 then 4 * (isZero a * isZero b) + 4 * ((1 - isZero a) * (1 - isZero b))
  else if x = 2 then 8 * ((1 - isZero a) * (1 - isZero b))
  else 3

/-- The three-player game: players `0` and `1` always get `0`; player `2` gets `threeV`. -/
def threeGame (i : Fin 3) (s : Fin 3 → Fin 4) : ℝ :=
  if i = 2 then threeV (s 2) (s 0) (s 1) else 0

/-- The two-player hypothesis fails for three players. -/
theorem not_atMostTwoPlayers_fin_three : ¬ AtMostTwoPlayers (Fin 3) := by
  intro h
  exact absurd (h 2 0 1 (by decide) (by decide)) (by decide)

/-- For `profileProb σ` over `Fin 3 → Fin 4` with `∑ σ 2 = 1`, the expectation of
`f(s₀) g(s₁)` is the product of the expectations. -/
theorem sum_profileProb_mul_two (σ : Fin 3 → Fin 4 → ℝ) (h2 : ∑ x, σ 2 x = 1)
    (f g : Fin 4 → ℝ) :
    ∑ s : Fin 3 → Fin 4, profileProb σ s * (f (s 0) * g (s 1)) =
      (∑ x, σ 0 x * f x) * ∑ y, σ 1 y * g y := by
  set h : Fin 3 → Fin 4 → ℝ := ![f, g, fun _ => 1] with hh
  have key : ∀ s : Fin 3 → Fin 4, profileProb σ s * (f (s 0) * g (s 1)) =
      ∏ j, σ j (s j) * h j (s j) := fun s => by
    simp only [profileProb, Fin.prod_univ_three, hh, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [Finset.sum_congr rfl fun s _ => key s, ← Fintype.prod_sum (fun j x => σ j x * h j x),
    Fin.prod_univ_three]
  simp only [hh, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_one, h2]

/-- The weight `τ` puts on strategy `0`. -/
theorem sum_isZero {τ : Fin 4 → ℝ} : ∑ x, τ x * isZero x = τ 0 := by
  simp [isZero]

/-- The weight a lottery `τ` puts on strategies other than `0`. -/
theorem sum_one_sub_isZero {τ : Fin 4 → ℝ} (hτ : τ ∈ lotteries (Fin 4)) :
    ∑ x, τ x * (1 - isZero x) = 1 - τ 0 := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hτ.2, sum_isZero]

/-- Expected payoff of player `2` from `x` against an independent mixture `σ`, with
`p = σ 0 0` and `q = σ 1 0`. -/
theorem pureDev_threeGame {σ : Fin 3 → Fin 4 → ℝ} (hσ : IsMixedProfile σ) (x : Fin 4) :
    pureDev threeGame σ 2 x =
      if x = 0 then 8 * (σ 0 0 * σ 1 0)
      else if x = 1 then 4 * (σ 0 0 * σ 1 0) + 4 * ((1 - σ 0 0) * (1 - σ 1 0))
      else if x = 2 then 8 * ((1 - σ 0 0) * (1 - σ 1 0))
      else 3 := by
  rw [pureDev_eq_sum_update threeGame (hσ 2) x]
  have hu : ∀ s : Fin 3 → Fin 4, threeGame 2 (update s 2 x) = threeV x (s 0) (s 1) :=
    fun s => by simp [threeGame]
  simp only [hu]
  have E1 := sum_profileProb_mul_two σ (hσ 2).2 isZero isZero
  have E2 := sum_profileProb_mul_two σ (hσ 2).2 (fun a => 1 - isZero a) (fun a => 1 - isZero a)
  rw [sum_isZero, sum_isZero] at E1
  rw [sum_one_sub_isZero (hσ 0), sum_one_sub_isZero (hσ 1)] at E2
  have Etot : ∑ s : Fin 3 → Fin 4, profileProb σ s = 1 := sum_profileProb hσ
  unfold threeV
  split_ifs
  · simp only [mul_left_comm _ (8 : ℝ), ← Finset.mul_sum, E1]
  · simp only [mul_add, mul_left_comm _ (4 : ℝ), Finset.sum_add_distrib, ← Finset.mul_sum, E1,
      E2]
  · simp only [mul_left_comm _ (8 : ℝ), ← Finset.mul_sum, E2]
  · rw [← Finset.sum_mul, Etot, one_mul]

/-- **`B` is never a best response to an independent belief.** -/
theorem threeGame_B_not_bestResponse {σ : Fin 3 → Fin 4 → ℝ} (hσ : IsMixedProfile σ) :
    ¬ IsBestResponseTo threeGame σ 2 1 := by
  intro h
  have hA := h 0
  have hC := h 2
  have hD := h 3
  rw [pureDev_threeGame hσ, pureDev_threeGame hσ] at hA hC hD
  simp only [show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte] at hA hC hD
  set p := σ 0 0
  set q := σ 1 0
  -- `B ≥ A` and `B ≥ C` force `pq = (1-p)(1-q)`, i.e. `p + q = 1`, so `B = 8pq ≤ 2 < 3`.
  have hpq : p + q = 1 := by nlinarith
  nlinarith [sq_nonneg (p - q)]

/-- **`B` is not rationalizable** (with independent beliefs). It fails already at the first
step: it is a best response to no independent belief, whatever the supports. -/
theorem threeGame_B_not_rationalizable : ¬ Rationalizable threeGame 2 1 := by
  rintro ⟨R, hR, hB⟩
  obtain ⟨σ, hσ, -, hbr⟩ := hR 2 1 hB
  exact threeGame_B_not_bestResponse hσ hbr

/-- The lottery putting `½` on `a` and `½` on `b` (mass `1` on `a` if `a = b`). -/
noncomputable def halfHalf (a b : Fin 3 → Fin 4) : (Fin 3 → Fin 4) → ℝ :=
  fun s => (if s = a then 1 / 2 else 0) + if s = b then 1 / 2 else 0

/-- Expectations under `halfHalf a b`. -/
theorem sum_halfHalf_mul (a b : Fin 3 → Fin 4) (F : (Fin 3 → Fin 4) → ℝ) :
    ∑ s, halfHalf a b s * F s = F a / 2 + F b / 2 := by
  simp only [halfHalf, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- `halfHalf a b` is a lottery. -/
theorem halfHalf_mem (a b : Fin 3 → Fin 4) : halfHalf a b ∈ lotteries (Fin 3 → Fin 4) := by
  refine ⟨fun s => by unfold halfHalf; split_ifs <;> norm_num, ?_⟩
  have := sum_halfHalf_mul a b (fun _ => 1)
  simp only [mul_one] at this
  rw [this]; norm_num

/-- **`B` is rationalizable with correlated beliefs**: against "both play `0`, or both play `1`,
with probability `½` each", `B` gives `4`, as do `A` and `C`, while `D` gives `3`, so `B` is a
(weak) best response, tied with `A` and `C`. The
best-response set is `{B}` for player `2` and everything for players `0` and `1`. -/
theorem threeGame_B_corrRationalizable : CorrRationalizable threeGame 2 1 := by
  refine ⟨fun j => if j = 2 then {1} else Set.univ, ?_, by simp⟩
  intro i t ht
  by_cases hi : i = 2
  · subst hi
    obtain rfl : t = 1 := by simpa using ht
    refine ⟨halfHalf (fun _ => 0) (fun j => if j = 2 then 0 else 1), halfHalf_mem _ _,
      fun s _ j hj => by simp [hj], fun t' => ?_⟩
    simp only [corrDev, sum_halfHalf_mul]
    have h0 : ∀ y : Fin 4, threeGame 2 (update (fun _ => (0 : Fin 4)) 2 y) = threeV y 0 0 :=
      fun y => by simp [threeGame]
    have h1 : ∀ y : Fin 4, threeGame 2 (update (fun j : Fin 3 => if j = 2 then (0 : Fin 4)
        else 1) 2 y) = threeV y 1 1 := fun y => by simp [threeGame]
    rw [h0, h0, h1, h1]
    fin_cases t' <;> simp [threeV, isZero] <;> norm_num
  · refine ⟨halfHalf (fun _ => 1) (fun _ => 1), halfHalf_mem _ _,
      fun s hs j hj => ?_, fun t' => by simp [corrDev, threeGame, hi]⟩
    by_cases hj2 : j = 2
    · subst hj2
      have : s = fun _ => 1 := by
        by_contra hne
        simp [halfHalf, hne] at hs
      simp [this]
    · simp [hj2]

/-- **A correlated-rationalizable strategy that is not rationalizable** (three players;
witness `threeGame`). -/
theorem exists_corrRationalizable_not_rationalizable :
    ∃ u : Fin 3 → (Fin 3 → Fin 4) → ℝ, CorrRationalizable u 2 1 ∧ ¬ Rationalizable u 2 1 :=
  ⟨threeGame, threeGame_B_corrRationalizable, threeGame_B_not_rationalizable⟩

/-- `B` survives every round of iterated deletion of mixed-dominated strategies. -/
theorem threeGame_B_mem_isdMixed (n : ℕ) : (1 : Fin 4) ∈ isdMixed threeGame n 2 :=
  (corrRationalizable_iff_forall (S := fun _ : Fin 3 => Fin 4) threeGame 2 1).1
    threeGame_B_corrRationalizable n

/-- **The two-player equivalence fails with three players**: a strategy can survive every
round of iterated mixed dominance without being rationalizable (witness `threeGame`). -/
theorem exists_isdMixed_not_rationalizable :
    ∃ u : Fin 3 → (Fin 3 → Fin 4) → ℝ,
      (∀ n, (1 : Fin 4) ∈ isdMixed u n 2) ∧ ¬ Rationalizable u 2 1 :=
  ⟨threeGame, threeGame_B_mem_isdMixed, threeGame_B_not_rationalizable⟩

end Econ
