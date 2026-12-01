/-
# Sequential best-response dynamics under ordinal complements

Topkis (1979); Milgrom–Shannon (1994); Milgrom–Roberts (1990), Thm. 8; Vives (1999),
*Oligopoly Pricing*, §2.5. The results of `Games/SequentialBR.lean` need only that the
extremal best responses are monotone, which holds under **ordinal** strategic complements
(single crossing, `HasOrdinalComplements`, as in `Games/OrdinalSupermodular.lean`), a
condition preserved by strictly increasing transformations of payoffs. Every main result there
is restated here under `HasOrdinalComplements`, with the suffix `_ord`; the cardinal versions
follow through `hasOrdinalComplements_of_strategic`.

Witness: `scGame`, a symmetric two-player game on `{0 < 1 < 2}` with ordinal but not cardinal
complements, no ties in own payoffs and two equilibria `(1,1)`, `(2,2)`; alternating sequential
updating from `(0,0)` passes through `(1,0)` and settles at the least equilibrium `(1,1)`
(`scGame_seqLeastBR`). (With two actions per player, ordinal-but-not-cardinal complements force
a dominant action or ties, as in `kinkGame`, so three actions are needed for a strategic
example.)

Scope as in `Games/SequentialBR.lean`: least and greatest selections only, finite chains (on a
chain the quasisupermodularity part of the Milgrom–Shannon condition holds automatically), pure
strategies. Milgrom–Roberts Thm. 8 covers general adaptive dynamics; this is a special case.
-/
module

public import EconLean.Games.SequentialBR
public import EconLean.Games.OrdinalSupermodular

@[expose] public section

namespace Econ

open Function Finset

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, LinearOrder (S i)]
  [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]

section LeastOrd

variable {u : I → (∀ j, S j) → ℝ} {σ : ℕ → I} {x₀ : ∀ j, S j}

/-- The path stays below its least best responses. -/
theorem seqLeastBR_le_leastBR_ord (hu : HasOrdinalComplements u)
    (hx₀ : ∀ i, x₀ i ≤ leastBR u i x₀) (n : ℕ) :
    ∀ i, seqLeastBR u σ x₀ n i ≤ leastBR u i (seqLeastBR u σ x₀ n) := by
  induction n with
  | zero => exact hx₀
  | succ n ih =>
    set x := seqLeastBR u σ x₀ n
    have hstep : x ≤ seqLeastBR u σ x₀ (n + 1) := fun j => by
      show x j ≤ update x (σ n) (leastBR u (σ n) x) j
      by_cases hj : j = σ n
      · rw [hj, update_self]; exact ih (σ n)
      · simp [update_of_ne hj]
    intro i
    show update x (σ n) (leastBR u (σ n) x) i ≤ _
    by_cases hi : i = σ n
    · rw [hi, update_self]; exact leastBR_mono_ord hu (σ n) hstep
    · rw [update_of_ne hi]; exact (ih i).trans (leastBR_mono_ord hu i hstep)

/-- The path **rises**. -/
theorem seqLeastBR_monotone_ord (hu : HasOrdinalComplements u)
    (hx₀ : ∀ i, x₀ i ≤ leastBR u i x₀) : Monotone (seqLeastBR u σ x₀) := by
  refine monotone_nat_of_le_succ fun n j => ?_
  show _ ≤ update (seqLeastBR u σ x₀ n) (σ n) (leastBR u (σ n) (seqLeastBR u σ x₀ n)) j
  by_cases hj : j = σ n
  · rw [hj, update_self]; exact seqLeastBR_le_leastBR_ord hu hx₀ n (σ n)
  · simp [update_of_ne hj]

/-- The path stays **below every equilibrium** above its starting point. -/
theorem seqLeastBR_le_nash_ord (hu : HasOrdinalComplements u) {s : ∀ j, S j}
    (hs : IsNash u s) (hx₀s : x₀ ≤ s) (n : ℕ) : seqLeastBR u σ x₀ n ≤ s := by
  induction n with
  | zero => exact hx₀s
  | succ n ih =>
    intro j
    show update (seqLeastBR u σ x₀ n) (σ n) (leastBR u (σ n) (seqLeastBR u σ x₀ n)) j ≤ s j
    by_cases hj : j = σ n
    · rw [hj, update_self]
      exact (leastBR_mono_ord hu (σ n) ih).trans
        (leastBR_le ((isNash_iff_bestResponse u s).1 hs (σ n)))
    · rw [update_of_ne hj]; exact ih j

/-- **Convergence to the least equilibrium above `x₀`**: with a fair schedule, the sequential
least-best-response path is eventually constant at a pure equilibrium `s ≥ x₀` that lies below
every pure equilibrium above `x₀`. -/
theorem seqLeastBR_eventually_least_nash_ord [Fintype I] (hu : HasOrdinalComplements u)
    (hσ : Fair σ) (hx₀ : ∀ i, x₀ i ≤ leastBR u i x₀) :
    ∃ s N, IsNash u s ∧ x₀ ≤ s ∧ (∀ s', IsNash u s' → x₀ ≤ s' → s ≤ s') ∧
      ∀ n, N ≤ n → seqLeastBR u σ x₀ n = s := by
  have hmono := seqLeastBR_monotone_ord (σ := σ) hu hx₀
  -- a monotone sequence in a finite partial order is eventually constant
  obtain ⟨N, hN⟩ : ∃ N, ∀ n, N ≤ n → seqLeastBR u σ x₀ n = seqLeastBR u σ x₀ N := by
    by_contra hcon
    push Not at hcon
    have hlt : ∀ N, ∃ n, N < n ∧ seqLeastBR u σ x₀ N < seqLeastBR u σ x₀ n := fun N => by
      obtain ⟨n, hn, hne⟩ := hcon N
      have hle := hmono hn
      exact ⟨n, lt_of_le_of_ne hn (fun h => hne (h ▸ rfl)), lt_of_le_of_ne hle (Ne.symm hne)⟩
    choose f hf using hlt
    let g : ℕ → ℕ := fun k => f^[k] 0
    have hg : StrictMono (fun k => seqLeastBR u σ x₀ (g k)) := strictMono_nat_of_lt_succ
      fun k => by simp only [g, iterate_succ_apply']; exact (hf _).2
    exact not_injective_infinite_finite _ hg.injective
  set s := seqLeastBR u σ x₀ N
  have hnash : IsNash u s := (isNash_iff_bestResponse u s).2 fun i => by
    obtain ⟨n, hn, hσn⟩ := hσ i N
    have h1 := hN (n + 1) (by omega)
    have h0 := hN n hn
    have : leastBR u i s = s i := by
      have := congrFun h1 i
      simp only [seqLeastBR, h0] at this
      rwa [hσn, update_self] at this
    rw [← this]; exact leastBR_isBR u i s
  refine ⟨s, N, hnash, ?_, fun s' hs' hxs' => seqLeastBR_le_nash_ord hu hs' hxs' N, hN⟩
  exact hmono (Nat.zero_le N)

/-- From the **bottom** profile, fair sequential least-best-response dynamics reach the
**least pure equilibrium** in finitely many steps. -/
theorem seqLeastBR_bot_eventually_least_nash_ord [Fintype I] (hu : HasOrdinalComplements u)
    (hσ : Fair σ) :
    ∃ s N, IsNash u s ∧ (∀ s', IsNash u s' → s ≤ s') ∧
      ∀ n, N ≤ n → seqLeastBR u σ (fun i => (univ : Finset (S i)).min' univ_nonempty) n = s := by
  obtain ⟨s, N, hs, -, hmin, hN⟩ := seqLeastBR_eventually_least_nash_ord (σ := σ)
    (x₀ := fun i => (univ : Finset (S i)).min' univ_nonempty) hu hσ
    fun i => min'_le _ _ (mem_univ _)
  exact ⟨s, N, hs, fun s' hs' => hmin s' hs' fun i => min'_le _ _ (mem_univ _), hN⟩

end LeastOrd

section GreatestOrd

variable {u : I → (∀ j, S j) → ℝ} {σ : ℕ → I} {x₀ : ∀ j, S j}

/-- Dually, started above its greatest best responses, the path stays above them. -/
theorem greatestBR_le_seqGreatestBR_ord (hu : HasOrdinalComplements u)
    (hx₀ : ∀ i, greatestBR u i x₀ ≤ x₀ i) (n : ℕ) :
    ∀ i, greatestBR u i (seqGreatestBR u σ x₀ n) ≤ seqGreatestBR u σ x₀ n i := by
  induction n with
  | zero => exact hx₀
  | succ n ih =>
    set x := seqGreatestBR u σ x₀ n
    have hstep : seqGreatestBR u σ x₀ (n + 1) ≤ x := fun j => by
      show update x (σ n) (greatestBR u (σ n) x) j ≤ x j
      by_cases hj : j = σ n
      · rw [hj, update_self]; exact ih (σ n)
      · simp [update_of_ne hj]
    intro i
    show _ ≤ update x (σ n) (greatestBR u (σ n) x) i
    by_cases hi : i = σ n
    · rw [hi, update_self]; exact greatestBR_mono_ord hu (σ n) hstep
    · rw [update_of_ne hi]; exact (greatestBR_mono_ord hu i hstep).trans (ih i)

/-- The path **falls**. -/
theorem seqGreatestBR_antitone_ord (hu : HasOrdinalComplements u)
    (hx₀ : ∀ i, greatestBR u i x₀ ≤ x₀ i) : Antitone (seqGreatestBR u σ x₀) := by
  refine antitone_nat_of_succ_le fun n j => ?_
  show update (seqGreatestBR u σ x₀ n) (σ n) (greatestBR u (σ n) (seqGreatestBR u σ x₀ n)) j ≤ _
  by_cases hj : j = σ n
  · rw [hj, update_self]; exact greatestBR_le_seqGreatestBR_ord hu hx₀ n (σ n)
  · simp [update_of_ne hj]

/-- The path stays **above every equilibrium** below its starting point. -/
theorem nash_le_seqGreatestBR_ord (hu : HasOrdinalComplements u) {s : ∀ j, S j}
    (hs : IsNash u s) (hsx₀ : s ≤ x₀) (n : ℕ) : s ≤ seqGreatestBR u σ x₀ n := by
  induction n with
  | zero => exact hsx₀
  | succ n ih =>
    intro j
    show s j ≤ update (seqGreatestBR u σ x₀ n) (σ n) (greatestBR u (σ n) (seqGreatestBR u σ x₀ n)) j
    by_cases hj : j = σ n
    · rw [hj, update_self]
      exact (le_greatestBR ((isNash_iff_bestResponse u s).1 hs (σ n))).trans
        (greatestBR_mono_ord hu (σ n) ih)
    · rw [update_of_ne hj]; exact ih j

/-- **Convergence to the greatest equilibrium below `x₀`**: with a fair schedule, the
sequential greatest-best-response path is eventually constant at a pure equilibrium `s ≤ x₀`
that lies above every pure equilibrium below `x₀`. -/
theorem seqGreatestBR_eventually_greatest_nash_ord [Fintype I] (hu : HasOrdinalComplements u)
    (hσ : Fair σ) (hx₀ : ∀ i, greatestBR u i x₀ ≤ x₀ i) :
    ∃ s N, IsNash u s ∧ s ≤ x₀ ∧ (∀ s', IsNash u s' → s' ≤ x₀ → s' ≤ s) ∧
      ∀ n, N ≤ n → seqGreatestBR u σ x₀ n = s := by
  have hanti := seqGreatestBR_antitone_ord (σ := σ) hu hx₀
  obtain ⟨N, hN⟩ : ∃ N, ∀ n, N ≤ n → seqGreatestBR u σ x₀ n = seqGreatestBR u σ x₀ N := by
    by_contra hcon
    push Not at hcon
    have hlt : ∀ N, ∃ n, N < n ∧ seqGreatestBR u σ x₀ n < seqGreatestBR u σ x₀ N := fun N => by
      obtain ⟨n, hn, hne⟩ := hcon N
      have hle := hanti hn
      exact ⟨n, lt_of_le_of_ne hn (fun h => hne (h ▸ rfl)), lt_of_le_of_ne hle hne⟩
    choose f hf using hlt
    let g : ℕ → ℕ := fun k => f^[k] 0
    have hg : StrictAnti (fun k => seqGreatestBR u σ x₀ (g k)) := strictAnti_nat_of_succ_lt
      fun k => by simp only [g, iterate_succ_apply']; exact (hf _).2
    exact not_injective_infinite_finite _ hg.injective
  set s := seqGreatestBR u σ x₀ N
  have hnash : IsNash u s := (isNash_iff_bestResponse u s).2 fun i => by
    obtain ⟨n, hn, hσn⟩ := hσ i N
    have h1 := hN (n + 1) (by omega)
    have h0 := hN n hn
    have : greatestBR u i s = s i := by
      have := congrFun h1 i
      simp only [seqGreatestBR, h0] at this
      rwa [hσn, update_self] at this
    rw [← this]; exact greatestBR_isBR u i s
  refine ⟨s, N, hnash, ?_, fun s' hs' hs'x => nash_le_seqGreatestBR_ord hu hs' hs'x N, hN⟩
  exact hanti (Nat.zero_le N)

/-- From the **top** profile, fair sequential greatest-best-response dynamics reach the
**greatest pure equilibrium** in finitely many steps. -/
theorem seqGreatestBR_top_eventually_greatest_nash_ord [Fintype I] (hu : HasOrdinalComplements u)
    (hσ : Fair σ) :
    ∃ s N, IsNash u s ∧ (∀ s', IsNash u s' → s' ≤ s) ∧
      ∀ n, N ≤ n → seqGreatestBR u σ (fun i => (univ : Finset (S i)).max' univ_nonempty) n = s := by
  obtain ⟨s, N, hs, -, hmax, hN⟩ := seqGreatestBR_eventually_greatest_nash_ord (σ := σ)
    (x₀ := fun i => (univ : Finset (S i)).max' univ_nonempty) hu hσ
    fun i => le_max' _ _ (mem_univ _)
  exact ⟨s, N, hs, fun s' hs' => hmax s' hs' fun i => le_max' _ _ (mem_univ _), hN⟩

end GreatestOrd

/-! ### Witness -/

/-- Payoff table of `scGame` (row: own strategy, column: the other's strategy). The best reply
to `0` or `1` is `1` and to `2` is `2`. -/
def scTable : Fin 3 → Fin 3 → ℕ := ![![0, 0, 0], ![2, 2, 1], ![1, 1, 2]]

/-- A symmetric two-player game on `{0 < 1 < 2}` with **ordinal but not cardinal**
complements, two pure equilibria `(1,1)` and `(2,2)`, and no ties in own payoffs. -/
def scGame (i : Bool) (s : Bool → Fin 3) : ℝ := scTable (s i) (s (!i))

theorem scGame_update_self (i : Bool) (s : Bool → Fin 3) (t : Fin 3) :
    scGame i (update s i t) = scTable t (s (!i)) := by
  simp [scGame]

theorem scGame_ordinal : HasOrdinalComplements (S := fun _ : Bool => Fin 3) scGame := by
  have key : ∀ x x' o o' : Fin 3, x ≤ x' → o ≤ o' →
      (scTable x o ≤ scTable x' o → scTable x o' ≤ scTable x' o') ∧
        (scTable x o < scTable x' o → scTable x o' < scTable x' o') := by decide
  intro i x x' hx s s' hs
  simp only [scGame_update_self]
  have := key x x' (s (!i)) (s' (!i)) hx (hs _)
  exact ⟨fun h => by exact_mod_cast this.1 (by exact_mod_cast h),
    fun h => by exact_mod_cast this.2 (by exact_mod_cast h)⟩

theorem scGame_not_strategic :
    ¬ HasStrategicComplements (S := fun _ : Bool => Fin 3) scGame := by
  intro h
  have := h true (fun _ => 1) (fun _ => 2) (fun _ => by simp) 0 1 (by decide)
  simp only [scGame_update_self] at this
  norm_num [scTable] at this

theorem scGame_isNash_one : IsNash (S := fun _ : Bool => Fin 3) scGame (fun _ => 1) := by
  intro i t
  rw [scGame_update_self]
  have : ∀ t : Fin 3, scTable t 1 ≤ scTable 1 1 := by decide
  simpa [scGame] using (show (scTable t 1 : ℝ) ≤ scTable 1 1 by exact_mod_cast this t)

theorem scGame_isNash_two : IsNash (S := fun _ : Bool => Fin 3) scGame (fun _ => 2) := by
  intro i t
  rw [scGame_update_self]
  have : ∀ t : Fin 3, scTable t 2 ≤ scTable 2 2 := by decide
  simpa [scGame] using (show (scTable t 2 : ℝ) ≤ scTable 2 2 by exact_mod_cast this t)

/-- No equilibrium has a player at `0`, since `1` beats `0` against anything. -/
theorem scGame_one_le_of_isNash {s : Bool → Fin 3}
    (hs : IsNash (S := fun _ : Bool => Fin 3) scGame s) (i : Bool) : 1 ≤ s i := by
  by_contra h
  have h0 : s i = 0 := by omega
  have := hs i 1
  rw [scGame_update_self] at this
  have hlt : ∀ o : Fin 3, scTable 0 o < scTable 1 o := by decide
  have : (scTable 1 (s (!i)) : ℝ) ≤ scTable 0 (s (!i)) := by
    simpa [scGame, h0] using this
  exact absurd (by exact_mod_cast this) (not_le.2 (hlt (s (!i))))

/-- **Witness**: `scGame` has ordinal but not cardinal complements and two pure equilibria, and
alternating sequential least-best-response updating from the bottom `(0,0)` is eventually
constant at the least equilibrium `(1,1)`. -/
theorem scGame_seqLeastBR :
    HasOrdinalComplements (S := fun _ : Bool => Fin 3) scGame ∧
    ¬ HasStrategicComplements (S := fun _ : Bool => Fin 3) scGame ∧
    IsNash (S := fun _ : Bool => Fin 3) scGame (fun _ => 1) ∧
    IsNash (S := fun _ : Bool => Fin 3) scGame (fun _ => 2) ∧
    ∃ N, ∀ n, N ≤ n → seqLeastBR (S := fun _ : Bool => Fin 3) scGame alternate
      (fun _ => (univ : Finset (Fin 3)).min' univ_nonempty) n = fun _ => 1 := by
  refine ⟨scGame_ordinal, scGame_not_strategic, scGame_isNash_one, scGame_isNash_two, ?_⟩
  obtain ⟨s, N, hs, hmin, hN⟩ :=
    seqLeastBR_bot_eventually_least_nash_ord scGame_ordinal fair_alternate
  have hs1 : s = fun _ => 1 := by
    funext i
    exact le_antisymm (hmin _ scGame_isNash_one i) (scGame_one_le_of_isNash hs i)
  exact ⟨N, hs1 ▸ hN⟩

end Econ
