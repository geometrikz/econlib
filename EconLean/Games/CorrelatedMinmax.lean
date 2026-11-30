/-
# Correlated minmax values

Fudenberg–Tirole (1991), cf. §5.1.1 (minmax values and correlated punishments);
Fudenberg–Maskin (1986). If the other players can correlate their punishment through a device
that player `i` does not observe (for example private signals shared among the punishers),
the stage-game lower bound on what player `i` can be held to is

  `wᵢ = min_{μ ∈ Δ(S)} max_{sᵢ} E_μ uᵢ(sᵢ, s₋ᵢ)`,

the **correlated minmax** (`corrMinmax`; `μ`'s own coordinate is irrelevant because `corrDev`
overwrites it, so minimizing over `Δ(S)` is the same as over `Δ(S₋ᵢ)`; the best pure reply is
also a best mixed reply, by linearity). A *public* device does not help the punishers: player `i`
would best-respond to each realization. In `punishGame` below she would then earn `1`. That
such punishments are achievable in a repeated game is not formalized.

* `exists_corrMinmax_attained`: the minimum is attained.
* `corrMinmax_le_mixedMinmax`: `wᵢ ≤ vᵢ`, since independent mixtures are special correlated
  distributions.
* With at most two players the two coincide (`corrMinmax_eq_mixedMinmax_of_twoPlayers`): with at
  most one opponent there is nothing to correlate.
* Witness (`punishGame`, three players): the correlated minmax of player `2` is `0`
  while her mixed minmax is strictly positive (`punishGame_corrMinmax`,
  `punishGame_mixedMinmax_pos`; by hand it is `√5 − 2`, not formalized), so
  `exists_corrMinmax_lt_mixedMinmax`: in this three-player game correlation strictly lowers the
  minmax. Actions `1`–`3` of players `0` and `1` are payoff-identical (merging gives a 2×2×4
  game); extending to more players with dummies is not formalized.
-/
module

public import EconLean.Games.MixedMinmax
public import EconLean.Games.RationalizableThreePlayer

@[expose] public section

namespace Econ

open Function Finset

variable {I : Type*} [Fintype I] [DecidableEq I] {S : I → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]

/-- Player `i`'s best payoff from a pure strategy against a correlated distribution `μ` of the
others' play. -/
noncomputable def bestCorrDev (u : I → (∀ j, S j) → ℝ) (μ : (∀ j, S j) → ℝ) (i : I) : ℝ :=
  univ.sup' univ_nonempty fun t : S i => corrDev u μ i t

/-- Player `i`'s **correlated minmax value** `min_{μ} max_{sᵢ} E_μ uᵢ(sᵢ, s₋ᵢ)` (an `sInf`,
attained by `exists_corrMinmax_attained`). -/
noncomputable def corrMinmax (u : I → (∀ j, S j) → ℝ) (i : I) : ℝ :=
  sInf ((fun μ => bestCorrDev u μ i) '' lotteries (∀ j, S j))

omit [∀ i, Nonempty (S i)] [∀ i, DecidableEq (S i)] in
/-- `corrDev` is continuous (linear) in the distribution. -/
theorem continuous_corrDev (u : I → (∀ j, S j) → ℝ) (i : I) (t : S i) :
    Continuous fun μ : (∀ j, S j) → ℝ => corrDev u μ i t := by
  unfold corrDev; fun_prop

omit [∀ i, DecidableEq (S i)] in
/-- `bestCorrDev` is continuous in the distribution. -/
theorem continuous_bestCorrDev (u : I → (∀ j, S j) → ℝ) (i : I) :
    Continuous fun μ : (∀ j, S j) → ℝ => bestCorrDev u μ i :=
  Continuous.finset_sup'_apply _ fun t _ => continuous_corrDev u i t

omit [∀ i, DecidableEq (S i)] in
/-- **The correlated minmax is attained**, and bounds `bestCorrDev` below on all lotteries. -/
theorem exists_corrMinmax_attained (u : I → (∀ j, S j) → ℝ) (i : I) :
    ∃ μ ∈ lotteries (∀ j, S j), bestCorrDev u μ i = corrMinmax u i ∧
      ∀ ν ∈ lotteries (∀ j, S j), corrMinmax u i ≤ bestCorrDev u ν i := by
  classical
  have hne : (lotteries (∀ j, S j)).Nonempty :=
    ⟨_, degenerate_mem (fun j => Classical.arbitrary (S j))⟩
  obtain ⟨μ, hμ, hmin⟩ := (isCompact_lotteries (∀ j, S j)).exists_isMinOn hne
    (continuous_bestCorrDev u i).continuousOn
  have hleast : IsLeast ((fun μ => bestCorrDev u μ i) '' lotteries (∀ j, S j))
      (bestCorrDev u μ i) :=
    ⟨⟨μ, hμ, rfl⟩, by rintro _ ⟨ν, hν, rfl⟩; exact hmin hν⟩
  have heq : corrMinmax u i = bestCorrDev u μ i := hleast.csInf_eq
  exact ⟨μ, hμ, heq.symm, fun ν hν => heq ▸ hmin hν⟩

/-- Against the product distribution of a mixed profile, correlated and independent deviation
payoffs agree. -/
theorem bestCorrDev_profileProb (u : I → (∀ j, S j) → ℝ) {σ : ∀ i, S i → ℝ}
    (hσ : IsMixedProfile σ) (i : I) : bestCorrDev u (profileProb σ) i = bestPureDev u σ i := by
  simp only [bestCorrDev, bestPureDev, corrDev, pureDev_eq_sum_update u (hσ i)]

/-- **Correlation can only lower the minmax**: `wᵢ ≤ vᵢ`. -/
theorem corrMinmax_le_mixedMinmax (u : I → (∀ j, S j) → ℝ) (i : I) :
    corrMinmax u i ≤ mixedMinmax u i := by
  obtain ⟨σ, hσ, hval, -⟩ := exists_mixedMinmax_attained u i
  obtain ⟨-, -, -, hle⟩ := exists_corrMinmax_attained u i
  rw [← hval, ← bestCorrDev_profileProb u hσ]
  exact hle _ ⟨profileProb_nonneg hσ, sum_profileProb hσ⟩

/-- **With at most two players, correlation does not help** (with at most one opponent, the
relevant marginal is the whole distribution; replacing a distribution by the product of its
marginals leaves every deviation payoff unchanged). -/
theorem corrMinmax_eq_mixedMinmax_of_twoPlayers (hI : AtMostTwoPlayers I)
    (u : I → (∀ j, S j) → ℝ) (i : I) : corrMinmax u i = mixedMinmax u i := by
  refine le_antisymm (corrMinmax_le_mixedMinmax u i) ?_
  obtain ⟨μ, hμ, hval, -⟩ := exists_corrMinmax_attained u i
  set σ : ∀ j, S j → ℝ := fun j => margOf μ j
  have hσ : IsMixedProfile σ := fun j => margOf_mem hμ j
  have hP : profileProb σ ∈ lotteries (∀ j, S j) :=
    ⟨profileProb_nonneg hσ, sum_profileProb hσ⟩
  have heq : bestCorrDev u μ i = bestPureDev u σ i := by
    rw [← bestCorrDev_profileProb u hσ]
    simp only [bestCorrDev, corrDev]
    congr 1
    funext t
    exact sum_eq_of_twoPlayers hI hμ hP
      (fun j _ => funext fun y => (margOf_profileProb hσ j y).symm) t (u i)
  rw [← hval, heq]
  exact mixedMinmax_le_bestPureDev u hσ i

/-! ### Witness: correlated punishment with two punishers -/

/-- Player `2`'s payoff in `punishGame` from action `x` when players `0` and `1` play `a`, `b`.
Writing `z = isZero`: action `0` pays `z(a)(1 − z(b))`, action `1` pays `(1 − z(a)) z(b)`,
action `2` pays `z(a) z(b) − (1 − z(a))(1 − z(b))`, and action `3` the negative of that. -/
def punishV (x a b : Fin 4) : ℝ :=
  if x = 0 then isZero a * (1 - isZero b)
  else if x = 1 then (1 - isZero a) * isZero b
  else if x = 2 then isZero a * isZero b - (1 - isZero a) * (1 - isZero b)
  else (1 - isZero a) * (1 - isZero b) - isZero a * isZero b

/-- Three players; players `0` and `1` are punishers with zero payoffs, player `2` gets
`punishV`. -/
def punishGame (i : Fin 3) (s : Fin 3 → Fin 4) : ℝ :=
  if i = 2 then punishV (s 2) (s 0) (s 1) else 0

/-- Punishing with "both play `0` or both play `1` (any non-zero action works), `½` each" holds
player `2` to `0` (player `2`'s own coordinate in the lottery is irrelevant). -/
theorem punishGame_corrMinmax_le : corrMinmax punishGame 2 ≤ 0 := by
  obtain ⟨-, -, -, hle⟩ := exists_corrMinmax_attained punishGame 2
  refine (hle _ (halfHalf_mem (fun _ => 0) (fun j => if j = 2 then 0 else 1))).trans
    (sup'_le _ _ fun t _ => ?_)
  simp only [corrDev, sum_halfHalf_mul]
  fin_cases t <;> simp [punishGame, punishV, isZero] <;> norm_num

/-- **Player `2`'s correlated minmax in `punishGame` is exactly `0`**: action `0` never pays a
negative amount. -/
theorem punishGame_corrMinmax : corrMinmax punishGame 2 = 0 := by
  refine le_antisymm punishGame_corrMinmax_le ?_
  obtain ⟨μ, hμ, hval, -⟩ := exists_corrMinmax_attained punishGame 2
  rw [← hval]
  refine le_trans ?_ (le_sup' (fun t : Fin 4 => corrDev punishGame μ 2 t) (mem_univ 0))
  refine Finset.sum_nonneg fun s _ => mul_nonneg (hμ.1 s) ?_
  simp only [punishGame, punishV, update_self, ↓reduceIte, isZero]
  split_ifs <;> norm_num

/-- Against independent punishers, player `2` always has an action earning a positive amount. -/
theorem punishGame_bestPureDev_pos {σ : Fin 3 → Fin 4 → ℝ} (hσ : IsMixedProfile σ) :
    0 < bestPureDev punishGame σ 2 := by
  have hdev : ∀ x, pureDev punishGame σ 2 x = ∑ s : Fin 3 → Fin 4,
      profileProb σ s * punishV x (s 0) (s 1) := fun x => by
    rw [pureDev_eq_sum_update punishGame (hσ 2) x]
    simp [punishGame]
  have E : ∀ f g : Fin 4 → ℝ, ∑ s : Fin 3 → Fin 4, profileProb σ s * (f (s 0) * g (s 1)) =
      (∑ x, σ 0 x * f x) * ∑ y, σ 1 y * g y := fun f g =>
    sum_profileProb_mul_two σ (hσ 2).2 f g
  set p := σ 0 0
  set q := σ 1 0
  have e1 : ∑ x, σ 0 x * isZero x = p := sum_isZero
  have e2 : ∑ x, σ 1 x * isZero x = q := sum_isZero
  have e3 : ∑ x, σ 0 x * (1 - isZero x) = 1 - p := sum_one_sub_isZero (hσ 0)
  have e4 : ∑ x, σ 1 x * (1 - isZero x) = 1 - q := sum_one_sub_isZero (hσ 1)
  have Ezn := E isZero (fun b => 1 - isZero b)
  have Enz := E (fun b => 1 - isZero b) isZero
  have Ezz := E isZero isZero
  have Enn := E (fun b => 1 - isZero b) (fun b => 1 - isZero b)
  rw [e1, e4] at Ezn; rw [e3, e2] at Enz; rw [e1, e2] at Ezz; rw [e3, e4] at Enn
  have v0 : pureDev punishGame σ 2 0 = p * (1 - q) := by
    rw [hdev, ← Ezn]; simp [punishV]
  have v1 : pureDev punishGame σ 2 1 = (1 - p) * q := by
    rw [hdev, ← Enz]; simp [punishV]
  have v2 : pureDev punishGame σ 2 2 = p * q - (1 - p) * (1 - q) := by
    have h : ∀ s : Fin 3 → Fin 4, profileProb σ s * punishV 2 (s 0) (s 1) =
        profileProb σ s * (isZero (s 0) * isZero (s 1)) -
          profileProb σ s * ((1 - isZero (s 0)) * (1 - isZero (s 1))) := fun s => by
      simp only [punishV, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
        ↓reduceIte]
      ring
    rw [hdev, Finset.sum_congr rfl fun s _ => h s, Finset.sum_sub_distrib, Ezz, Enn]
  have v3 : pureDev punishGame σ 2 3 = (1 - p) * (1 - q) - p * q := by
    have h : ∀ s : Fin 3 → Fin 4, profileProb σ s * punishV 3 (s 0) (s 1) =
        profileProb σ s * ((1 - isZero (s 0)) * (1 - isZero (s 1))) -
          profileProb σ s * (isZero (s 0) * isZero (s 1)) := fun s => by
      simp only [punishV, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
        show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte]
      ring
    rw [hdev, Finset.sum_congr rfl fun s _ => h s, Finset.sum_sub_distrib, Ezz, Enn]
  have le : ∀ x, pureDev punishGame σ 2 x ≤ bestPureDev punishGame σ 2 := fun x =>
    le_sup' (fun t : Fin 4 => pureDev punishGame σ 2 t) (mem_univ x)
  have l0 := le 0; have l1 := le 1; have l2 := le 2
  rw [v0] at l0; rw [v1] at l1; rw [v2] at l2
  have hp0 : 0 ≤ p := (hσ 0).1 0
  have hq0 : 0 ≤ q := (hσ 1).1 0
  have hp1 : p ≤ 1 := by
    have := Finset.single_le_sum (fun x _ => (hσ 0).1 x) (mem_univ (0 : Fin 4))
    rw [(hσ 0).2] at this; exact this
  have hq1 : q ≤ 1 := by
    have := Finset.single_le_sum (fun x _ => (hσ 1).1 x) (mem_univ (0 : Fin 4))
    rw [(hσ 1).2] at this; exact this
  -- If all four payoffs were `≤ 0`: `p(1-q) = (1-p)q = 0` and `pq = (1-p)(1-q)`, impossible.
  by_contra hneg
  push Not at hneg
  have l3 := le 3
  rw [v3] at l3
  have a1 : p * (1 - q) = 0 := le_antisymm (by linarith) (mul_nonneg hp0 (by linarith))
  have a2 : (1 - p) * q = 0 := le_antisymm (by linarith) (mul_nonneg (by linarith) hq0)
  have a3 : p * q = (1 - p) * (1 - q) := by linarith
  rcases mul_eq_zero.1 a1 with h | h
  · rcases mul_eq_zero.1 a2 with h' | h' <;> nlinarith
  · rcases mul_eq_zero.1 a2 with h' | h' <;> nlinarith

/-- Player `2`'s mixed minmax in `punishGame` is strictly positive. -/
theorem punishGame_mixedMinmax_pos : 0 < mixedMinmax punishGame 2 := by
  obtain ⟨σ, hσ, hval, -⟩ := exists_mixedMinmax_attained punishGame 2
  rw [← hval]
  exact punishGame_bestPureDev_pos hσ

/-- **Correlated punishments can be strictly harsher** (witness: `punishGame`, three
players). -/
theorem exists_corrMinmax_lt_mixedMinmax :
    ∃ u : Fin 3 → (Fin 3 → Fin 4) → ℝ, corrMinmax u 2 < mixedMinmax u 2 :=
  ⟨punishGame, punishGame_corrMinmax ▸ punishGame_mixedMinmax_pos⟩

end Econ
