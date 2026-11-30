/-
# Maxmin values, and maxmin = minmax with two players

Fudenberg–Tirole (1991), cf. §5.1.1 (minmax values) and the discussion of zero-sum games;
von Neumann (1928). Player `i`'s **maxmin value** (her security level) is

  `mᵢ = max_{αᵢ} min_{s₋ᵢ} uᵢ(αᵢ, s₋ᵢ)`,

what she can guarantee by committing to a mixed strategy before the others move (`maxmin`). The
others' play is taken pure, which is without loss: a mixture or correlated distribution of the
others cannot push `uᵢ(αᵢ, ·)` below its minimum over pure profiles.

* `exists_maxmin_attained`: the maximum is attained.
* `maxmin_le_corrMinmax`, and `maxmin_eq_corrMinmax` (from von Neumann's minimax theorem,
  `exists_saddle`, applied to `i` against the coalition of the others): `mᵢ = wᵢ` for any number
  of players, where `wᵢ` is the correlated minmax.
* Hence `mᵢ = wᵢ ≤ vᵢ` (`maxmin_le_mixedMinmax`); with at most two players `mᵢ = wᵢ = vᵢ`
  (`maxmin_eq_mixedMinmax_of_twoPlayers`); with three players `mᵢ = wᵢ < vᵢ` is possible
  (`exists_maxmin_lt_mixedMinmax`, witness `punishGame`). The gap between maxmin and minmax comes
  entirely from the punishers' inability to correlate.
* `maxmin_congr` (only `uᵢ` matters), `maxmin_le_of_isMixedNash` (security level ≤ equilibrium
  payoff).
-/
module

public import EconLean.Games.CorrelatedMinmax
public import EconLean.Games.ZeroSum

@[expose] public section

namespace Econ

open Function Finset

variable {I : Type*} [Fintype I] [DecidableEq I] {S : I → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]

/-- Player `i`'s worst payoff from committing to the lottery `α` over her strategies. -/
noncomputable def worstPayoff (u : I → (∀ j, S j) → ℝ) (i : I) (α : S i → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun s : ∀ j, S j => ∑ t, α t * u i (update s i t)

/-- Player `i`'s **maxmin value** `max_{αᵢ} min_{s₋ᵢ} uᵢ(αᵢ, s₋ᵢ)` (an `sSup`, attained by
`exists_maxmin_attained`). -/
noncomputable def maxmin (u : I → (∀ j, S j) → ℝ) (i : I) : ℝ :=
  sSup (worstPayoff u i '' lotteries (S i))

omit [∀ i, DecidableEq (S i)] in
/-- `worstPayoff` is continuous in the lottery. -/
theorem continuous_worstPayoff (u : I → (∀ j, S j) → ℝ) (i : I) :
    Continuous (worstPayoff u i) := by
  unfold worstPayoff
  exact Continuous.finset_inf'_apply _ fun s _ => by fun_prop

/-- **The maxmin is attained**, and it bounds `worstPayoff` above on all lotteries. -/
theorem exists_maxmin_attained (u : I → (∀ j, S j) → ℝ) (i : I) :
    ∃ α ∈ lotteries (S i), worstPayoff u i α = maxmin u i ∧
      ∀ β ∈ lotteries (S i), worstPayoff u i β ≤ maxmin u i := by
  have hne : (lotteries (S i)).Nonempty := ⟨_, degenerate_mem (Classical.arbitrary (S i))⟩
  obtain ⟨α, hα, hmax⟩ := (isCompact_lotteries (S i)).exists_isMaxOn hne
    (continuous_worstPayoff u i).continuousOn
  have hgreat : IsGreatest (worstPayoff u i '' lotteries (S i)) (worstPayoff u i α) :=
    ⟨⟨α, hα, rfl⟩, by rintro _ ⟨β, hβ, rfl⟩; exact hmax hβ⟩
  have heq : maxmin u i = worstPayoff u i α := hgreat.csSup_eq
  exact ⟨α, hα, heq.symm, fun β hβ => heq ▸ hmax hβ⟩

omit [∀ i, DecidableEq (S i)] in
/-- Committing to `α` earns at most `bestCorrDev μ` on average against any distribution `μ`: the
worst case is below the average, and the average is below the best pure reply. -/
theorem worstPayoff_le_bestCorrDev (u : I → (∀ j, S j) → ℝ) (i : I) {α : S i → ℝ}
    (hα : α ∈ lotteries (S i)) {μ : (∀ j, S j) → ℝ} (hμ : μ ∈ lotteries (∀ j, S j)) :
    worstPayoff u i α ≤ bestCorrDev u μ i := by
  calc worstPayoff u i α
      = ∑ s, μ s * worstPayoff u i α := by rw [← Finset.sum_mul, hμ.2, one_mul]
    _ ≤ ∑ s, μ s * ∑ t, α t * u i (update s i t) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
          (inf'_le (fun s : ∀ j, S j => ∑ t, α t * u i (update s i t)) (mem_univ s)) (hμ.1 s)
    _ = ∑ t, α t * corrDev u μ i t := by
        simp only [corrDev, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring
    _ ≤ ∑ t, α t * bestCorrDev u μ i :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
          (le_sup' (fun t : S i => corrDev u μ i t) (mem_univ t)) (hα.1 t)
    _ = bestCorrDev u μ i := by rw [← Finset.sum_mul, hα.2, one_mul]

/-- **Maxmin ≤ correlated minmax.** -/
theorem maxmin_le_corrMinmax (u : I → (∀ j, S j) → ℝ) (i : I) :
    maxmin u i ≤ corrMinmax u i := by
  obtain ⟨α, hα, hval, -⟩ := exists_maxmin_attained u i
  obtain ⟨μ, hμ, hμval, -⟩ := exists_corrMinmax_attained u i
  rw [← hval, ← hμval]
  exact worstPayoff_le_bestCorrDev u i hα hμ

/-- **Maxmin ≤ mixed minmax**, for any number of players. -/
theorem maxmin_le_mixedMinmax (u : I → (∀ j, S j) → ℝ) (i : I) :
    maxmin u i ≤ mixedMinmax u i :=
  (maxmin_le_corrMinmax u i).trans (corrMinmax_le_mixedMinmax u i)

/-! ### Maxmin = correlated minmax (von Neumann) -/

/-- **Maxmin = correlated minmax, for any number of players**: against the coalition of the
others, who may correlate, player `i` plays a two-person zero-sum game with payoff matrix
`(t, s) ↦ uᵢ(t, s₋ᵢ)`, so von Neumann's minimax theorem (`exists_saddle`) gives `mᵢ = wᵢ`. -/
theorem maxmin_eq_corrMinmax (u : I → (∀ j, S j) → ℝ) (i : I) :
    maxmin u i = corrMinmax u i := by
  classical
  refine le_antisymm (maxmin_le_corrMinmax u i) ?_
  set A : S i → (∀ j, S j) → ℝ := fun t s => u i (update s i t)
  obtain ⟨x, μ, hx, hμ, hsad⟩ := exists_saddle A
  set v := matrixPayoff A x μ
  have hrow : ∀ t, matrixPayoff A (degenerate t) μ = corrDev u μ i t := fun t => by
    simp only [matrixPayoff, A, degenerate, corrDev, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hcol : ∀ s, matrixPayoff A x (degenerate s) = ∑ t, x t * u i (update s i t) := fun s => by
    simp only [matrixPayoff, A, degenerate, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  -- the coalition holds `i` to `v` with `μ`
  have h1 : corrMinmax u i ≤ v := by
    obtain ⟨-, -, -, hle⟩ := exists_corrMinmax_attained u i
    refine (hle μ hμ).trans (sup'_le _ _ fun t _ => ?_)
    rw [← hrow]
    exact (hsad _ (degenerate_mem t) _ hμ).1
  -- `i` guarantees `v` with `x`
  have h2 : v ≤ maxmin u i := by
    obtain ⟨-, -, -, hle⟩ := exists_maxmin_attained u i
    refine le_trans (le_inf' _ _ fun s _ => ?_) (hle x hx)
    rw [← hcol]
    exact (hsad _ hx _ (degenerate_mem s)).2
  linarith

/-- **Maxmin = minmax with at most two players**: with a single opponent there is nothing to
correlate (`corrMinmax_eq_mixedMinmax_of_twoPlayers`), so `mᵢ = wᵢ = vᵢ`. -/
theorem maxmin_eq_mixedMinmax_of_twoPlayers (hI : AtMostTwoPlayers I) (u : I → (∀ j, S j) → ℝ)
    (i : I) : maxmin u i = mixedMinmax u i :=
  (maxmin_eq_corrMinmax u i).trans (corrMinmax_eq_mixedMinmax_of_twoPlayers hI u i)

omit [∀ i, DecidableEq (S i)] in
/-- The maxmin depends only on the player's own payoff function. -/
theorem maxmin_congr {u u' : I → (∀ j, S j) → ℝ} {i : I} (h : u i = u' i) :
    maxmin u i = maxmin u' i := by
  have : worstPayoff u i = worstPayoff u' i := by funext α; simp only [worstPayoff, h]
  simp only [maxmin, this]

/-- **Security level ≤ equilibrium payoff**: in any mixed Nash equilibrium each player gets at
least her maxmin value. -/
theorem maxmin_le_of_isMixedNash {u : I → (∀ j, S j) → ℝ} {σ : ∀ i, S i → ℝ}
    (h : IsMixedNash u σ) (i : I) : maxmin u i ≤ mixedPayoff u σ i :=
  (maxmin_le_mixedMinmax u i).trans (mixedMinmax_le_of_isMixedNash h i)

/-- **With three players maxmin can be strictly below the mixed minmax** (witness:
`punishGame`, where `m₂ = w₂ = 0 < v₂`). -/
theorem exists_maxmin_lt_mixedMinmax :
    ∃ u : Fin 3 → (Fin 3 → Fin 4) → ℝ, maxmin u 2 < mixedMinmax u 2 :=
  ⟨punishGame, by
    rw [maxmin_eq_corrMinmax, punishGame_corrMinmax]; exact punishGame_mixedMinmax_pos⟩

end Econ
