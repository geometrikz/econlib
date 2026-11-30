/-
# The one-shot deviation principle for repeated games

Mailath–Samuelson (2006), Prop. 2.2.1; the discounted repeated-game case of Fudenberg–Tirole
(1991), Thm. 4.2; Blackwell (1965).
Setting of `Games/Repeated.lean`: perfect monitoring of pure action profiles, common discount
factor `δ ∈ [0, 1)`, bounded stage payoffs.

A **one-shot deviation** by player `i` after history `h` changes her action at `h` only and then
returns to her strategy. The principle says that it suffices to rule these out:

* `discPayoff_recursion`: the continuation value satisfies the Bellman recursion
  `Vᵢ(h) = (1 − δ) uᵢ(σ(h)) + δ Vᵢ(σ(h) :: h)`.
* `isRepeatedSPE_iff_oneShot` (**one-shot deviation principle**): with bounded stage payoffs a
  pure strategy profile is a subgame perfect equilibrium iff after every history no player
  gains by deviating in the current period only:
  `(1 − δ) uᵢ(sᵢ, σ₋ᵢ(h)) + δ Vᵢ((sᵢ, σ₋ᵢ(h)) :: h) ≤ Vᵢ(h)`.

The "if" direction is the substantive one: a profitable deviation that changes play in
infinitely many periods is ruled out because discounting with bounded payoffs makes the far
future negligible (the verification theorem `discPayoff_le_of_bellman`).
-/
module

public import EconLean.Games.Repeated

@[expose] public section

namespace Econ

open Function Filter Topology

variable {I : Type*} [DecidableEq I] {S : I → Type*}

omit [DecidableEq I] in
/-- Play after `t + 1` periods from `h` is play after `t` periods from the history after one
period. -/
lemma histFrom_succ_eq (σ : RepeatedProfile S) (h : List (∀ j, S j)) (t : ℕ) :
    histFrom σ h (t + 1) = histFrom σ (pathFrom σ h 0 :: h) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show pathFrom σ h (t + 1) :: histFrom σ h (t + 1) =
      pathFrom σ (pathFrom σ h 0 :: h) t :: histFrom σ (pathFrom σ h 0 :: h) t
    unfold pathFrom
    rw [ih]
    rfl

omit [DecidableEq I] in
/-- **Bellman recursion** for the continuation value of a profile. -/
theorem discPayoff_recursion {u : I → (∀ j, S j) → ℝ} {δ M : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ i b, |u i b| ≤ M) (σ : RepeatedProfile S) (h : List (∀ j, S j)) (i : I) :
    discPayoff u δ σ h i = (1 - δ) * u i (pathFrom σ h 0) +
      δ * discPayoff u δ σ (pathFrom σ h 0 :: h) i := by
  have hs := summable_disc hδ0 hδ1 fun t => hM i (pathFrom σ h t)
  have hshift : ∀ t, pathFrom σ h (t + 1) = pathFrom σ (pathFrom σ h 0 :: h) t := fun t => by
    unfold pathFrom
    rw [histFrom_succ_eq]
    rfl
  have hterm : ∀ t, δ ^ (t + 1) * u i (pathFrom σ h (t + 1)) =
      δ * (δ ^ t * u i (pathFrom σ (pathFrom σ h 0 :: h) t)) := fun t => by
    rw [hshift]; ring
  rw [discPayoff, discPayoff, hs.tsum_eq_zero_add, tsum_congr hterm, tsum_mul_left, pow_zero,
    one_mul]
  ring

/-- The **one-shot deviation** of player `i` at history `h` to action `s`. -/
noncomputable def oneShot (σ : RepeatedProfile S) (i : I) (h : List (∀ j, S j)) (s : S i) :
    List (∀ j, S j) → S i := by
  classical exact fun h' => if h' = h then s else σ i h'

/-- The payoff of the one-shot deviation: deviate to `s` at `h`, then follow `σ`. -/
theorem discPayoff_oneShot {u : I → (∀ j, S j) → ℝ} {δ M : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ i b, |u i b| ≤ M) (σ : RepeatedProfile S) (h : List (∀ j, S j)) (i : I) (s : S i) :
    discPayoff u δ (update σ i (oneShot σ i h s)) h i =
      (1 - δ) * u i (update (fun j => σ j h) i s) +
        δ * discPayoff u δ σ (update (fun j => σ j h) i s :: h) i := by
  classical
  set σ' := update σ i (oneShot σ i h s)
  have hx : pathFrom σ' h 0 = update (fun j => σ j h) i s := by
    funext j
    show σ' j h = _
    by_cases hj : j = i
    · subst hj; simp [σ', oneShot]
    · simp [σ', update_of_ne hj]
  -- after the deviation period the history is longer than `h`, so `σ'` plays like `σ`
  have hagree : ∀ t, histFrom σ' (pathFrom σ' h 0 :: h) t =
      histFrom σ (pathFrom σ' h 0 :: h) t ∧
        h.length < (histFrom σ (pathFrom σ' h 0 :: h) t).length := by
    intro t
    induction t with
    | zero => exact ⟨rfl, by simp [histFrom]⟩
    | succ t ih =>
      have hpath : pathFrom σ' (pathFrom σ' h 0 :: h) t =
          pathFrom σ (pathFrom σ' h 0 :: h) t := by
        funext j
        simp only [pathFrom, ih.1]
        by_cases hj : j = i
        · subst hj
          have hne : histFrom σ (pathFrom σ' h 0 :: h) t ≠ h :=
            fun he => by have := ih.2; rw [he] at this; exact lt_irrefl _ this
          simp [σ', oneShot, hne]
        · simp [σ', update_of_ne hj]
      refine ⟨by rw [histFrom_succ, histFrom_succ, hpath, ih.1], ?_⟩
      rw [histFrom_succ]; simp only [List.length_cons]; omega
  have hpathEq : ∀ t, pathFrom σ' (pathFrom σ' h 0 :: h) t =
      pathFrom σ (pathFrom σ' h 0 :: h) t := by
    intro t
    funext j
    simp only [pathFrom, (hagree t).1]
    by_cases hj : j = i
    · subst hj
      have hne : histFrom σ (pathFrom σ' h 0 :: h) t ≠ h :=
        fun he => by have := (hagree t).2; rw [he] at this; exact lt_irrefl _ this
      simp [σ', oneShot, hne]
    · simp [σ', update_of_ne hj]
  have hcont : discPayoff u δ σ' (pathFrom σ' h 0 :: h) i =
      discPayoff u δ σ (pathFrom σ' h 0 :: h) i := by
    simp only [discPayoff, hpathEq]
  rw [discPayoff_recursion hδ0 hδ1 hM σ' h i, hcont, hx]

/-- **One-shot deviation principle** (Mailath–Samuelson Prop. 2.2.1; the repeated-game case of
Fudenberg–Tirole Thm. 4.2): with bounded stage payoffs and
`δ ∈ [0, 1)`, a pure strategy profile is a subgame perfect equilibrium iff after every history
no player gains from deviating in the current period only and then following her strategy
(the left side of the condition is the payoff of that deviation, `discPayoff_oneShot`). -/
theorem isRepeatedSPE_iff_oneShot {u : I → (∀ j, S j) → ℝ} {δ M : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ i b, |u i b| ≤ M) (σ : RepeatedProfile S) :
    IsRepeatedSPE u δ σ ↔ ∀ (h : List (∀ j, S j)) (i : I) (s : S i),
      (1 - δ) * u i (update (fun j => σ j h) i s) +
        δ * discPayoff u δ σ (update (fun j => σ j h) i s :: h) i ≤ discPayoff u δ σ h i := by
  classical
  constructor
  · rintro ⟨-, -, hspe⟩ h i s
    rw [← discPayoff_oneShot hδ0 hδ1 hM σ h i s]
    exact hspe h i (oneShot σ i h s)
  · intro hos
    refine ⟨hδ0, hδ1, fun h i τ => ?_⟩
    set σ' := update σ i τ
    set H := histFrom σ' h
    let W : ℕ → ℝ := fun t => discPayoff u δ σ (H t) i
    have hpath : ∀ t, pathFrom σ' h t = update (fun j => σ j (H t)) i (τ (H t)) := by
      intro t; funext j
      by_cases hj : j = i
      · subst hj; simp [pathFrom, σ', H]
      · simp [pathFrom, σ', H, update_of_ne hj]
    have hWb : ∀ t, |W t| ≤ M := by
      intro t
      simp only [W, discPayoff]
      have hs := summable_disc hδ0 hδ1 fun t' => hM i (pathFrom σ (H t) t')
      have hg := (summable_geometric_of_lt_one hδ0 hδ1).mul_right M
      have hg' := (summable_geometric_of_lt_one hδ0 hδ1).mul_right (-M)
      have hup : ∑' t', δ ^ t' * u i (pathFrom σ (H t) t') ≤ ∑' t' : ℕ, δ ^ t' * M :=
        hs.tsum_le_tsum (fun t' => mul_le_mul_of_nonneg_left (abs_le.1 (hM i _)).2
          (pow_nonneg hδ0 _)) hg
      have hlo : ∑' t' : ℕ, δ ^ t' * (-M) ≤ ∑' t', δ ^ t' * u i (pathFrom σ (H t) t') :=
        hg'.tsum_le_tsum (fun t' => mul_le_mul_of_nonneg_left (abs_le.1 (hM i _)).1
          (pow_nonneg hδ0 _)) hs
      have h1 := mul_le_mul_of_nonneg_left hup (by linarith : (0 : ℝ) ≤ 1 - δ)
      have h2 := mul_le_mul_of_nonneg_left hlo (by linarith : (0 : ℝ) ≤ 1 - δ)
      rw [disc_const hδ0 hδ1] at h1 h2
      exact abs_le.2 ⟨h2, h1⟩
    have hstep : ∀ t, (1 - δ) * u i (pathFrom σ' h t) + δ * W (t + 1) ≤ W t := by
      intro t
      have hnext : H (t + 1) = pathFrom σ' h t :: H t := histFrom_succ _ _ _
      simp only [W, hnext, hpath t]
      exact hos (H t) i (τ (H t))
    have := discPayoff_le_of_bellman hδ0 hδ1 (summable_disc hδ0 hδ1 fun t => hM i _) hWb hstep
    exact this

/-! ### Witness -/

/-- In the repeated prisoners' dilemma at `δ = 1/2`, grim trigger passes the one-shot test
(it is subgame perfect, `Games/Repeated`), so confessing once after any history does not pay. -/
example : ∀ (h : List (Bool → Bool)) (i : Bool) (s : Bool),
    (1 - 1 / 2) * pdPayoff i (update (fun j => grimTrigger (fun _ => false) (fun _ => true) j h)
      i s) + 1 / 2 * discPayoff pdPayoff (1 / 2) (grimTrigger (fun _ => false) (fun _ => true))
        (update (fun j => grimTrigger (fun _ => false) (fun _ => true) j h) i s :: h) i ≤
      discPayoff pdPayoff (1 / 2) (grimTrigger (fun _ => false) (fun _ => true)) h i := by
  have hM : ∀ i b, |pdPayoff i b| ≤ 10 := fun i b => by
    simp only [pdPayoff]; split <;> norm_num
  have hNash : IsNash pdPayoff (fun _ : Bool => true) := by
    intro i t; cases i <;> cases t <;> simp [pdPayoff, update] <;> norm_num
  have hspe : IsRepeatedSPE pdPayoff (1 / 2) (grimTrigger (fun _ => false) (fun _ => true)) :=
    grimTrigger_isSPE (by norm_num) (by norm_num) hM hNash fun i s => by
      cases i <;> cases s <;> simp [pdPayoff, update] <;> norm_num
  exact (isRepeatedSPE_iff_oneShot (by norm_num) (by norm_num) hM _).1 hspe

/-- The substantive direction in action: grim trigger in the repeated prisoners' dilemma at
`δ = 1/2` passes the one-shot test after every history, hence it is subgame perfect. -/
example : IsRepeatedSPE pdPayoff (1 / 2) (grimTrigger (fun _ => false) (fun _ => true)) := by
  have hM : ∀ i b, |pdPayoff i b| ≤ 10 := fun i b => by
    simp only [pdPayoff]; split <;> norm_num
  refine (isRepeatedSPE_iff_oneShot (by norm_num) (by norm_num) hM _).2 fun h i s => ?_
  rw [discPayoff_grimTrigger (by norm_num) (by norm_num),
    discPayoff_grimTrigger (by norm_num) (by norm_num), isClean_cons]
  by_cases hc : IsClean (fun _ : Bool => false) h
  · have hσ : (fun j => grimTrigger (fun _ : Bool => false) (fun _ => true) j h) =
        fun _ => false := funext fun j => grimTrigger_apply_clean hc j
    rw [hσ]
    cases i <;> cases s <;> simp [hc, pdPayoff, update] <;> norm_num
  · have hσ : (fun j => grimTrigger (fun _ : Bool => false) (fun _ => true) j h) =
        fun _ => true := funext fun j => grimTrigger_apply_dirty hc j
    rw [hσ]
    cases i <;> cases s <;> simp [hc, pdPayoff, update] <;> norm_num

end Econ
