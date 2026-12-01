/-
# Sequential best-response dynamics in supermodular games

Topkis (1979), §3; Vives (1990); Vives (1999), *Oligopoly Pricing*, §2.5; Milgrom–Roberts
(1990), Thm. 8: in a game with strategic complements, the **least** (or **greatest**)
best-response selection started below (above) the best responses moves monotonically. Here
players revise **one at a time** (asynchronous, or Gauss–Seidel, updating) according to a schedule
`σ : ℕ → I`; at step `n` player `σ n` switches to her least best response to the current profile
and everyone else keeps her strategy. Setting of `Games/Supermodular.lean`: finitely many
players, finite chains of strategies, increasing differences.

Main results:
* `seqLeastBR_monotone`: started from a profile `x₀` lying below its least best responses (for
  instance the bottom profile), the path rises. `seqLeastBR_le_nash`: from any `x₀`, the path
  stays below every pure equilibrium above `x₀`.
* `seqLeastBR_eventually_least_nash`: if every player is scheduled infinitely often (`Fair`),
  the path is eventually constant at an equilibrium `s ≥ x₀` lying below every equilibrium
  above `x₀`; from the bottom profile, this is the **least equilibrium**
  (`seqLeastBR_bot_eventually_least_nash`).
* The dual statements for the greatest best response, started above the best responses (for
  instance from the top profile): `seqGreatestBR_eventually_greatest_nash` and
  `seqGreatestBR_top_eventually_greatest_nash`.
* `fair_roundRobin`: round-robin updating `n ↦ n mod k` among `k` players is fair (Topkis 1979,
  §3); `Fair.comp_equiv` transports it to any finite set of players.
* Witnesses with two players on `{false < true}`. In the coordination game `coordGame`,
  simultaneous best responses from `(false, true)` cycle (`coordGame_simultaneous_cycle`),
  while sequential alternating updating reaches `(true, true)` after one step
  (`coordGame_seqLeastBR`). In the constant game `constGame` every profile is an equilibrium,
  and sequential *greatest*-best-response updating from the bottom ends at the top, not at the
  least equilibrium (`constGame_seqGreatestBR`): the selection matters.

Scope: only the least and greatest best-response selections are covered; with ties an
arbitrary selection need not move monotonically or converge. Nothing is claimed for starting
points that are not below (or above) their best responses (for bounds from any start see
`Games/AdaptiveLearning.lean`). Finitely many players (needed only for convergence), finite
chains of strategies, pure strategies, cardinal increasing differences (the ordinal version
with single crossing is in `Games/SequentialBROrdinal.lean`).
-/
module

public import EconLean.Games.Supermodular
public import EconLean.Games.AdaptiveLearning

@[expose] public section

namespace Econ

open Function Finset

/-- A schedule is **fair** if every player is scheduled infinitely often. -/
def Fair {I : Type*} (σ : ℕ → I) : Prop := ∀ i N, ∃ n, N ≤ n ∧ σ n = i

/-- **Round-robin** updating among `k` players: at step `n` player `n mod k` revises. -/
def roundRobin (k : ℕ) [NeZero k] (n : ℕ) : Fin k := ⟨n % k, Nat.mod_lt _ (NeZero.pos k)⟩

/-- Round-robin updating is fair. -/
theorem fair_roundRobin (k : ℕ) [NeZero k] : Fair (roundRobin k) := by
  intro i N
  refine ⟨k * N + i.val, ?_, ?_⟩
  · have : 1 ≤ k := NeZero.pos k
    nlinarith
  · ext
    simp [roundRobin, Nat.mod_eq_of_lt i.isLt]

/-- Relabelling players along an equivalence preserves fairness; with `e : Fin (card I) ≃ I`
this gives a fair round-robin schedule on any finite set of players. -/
theorem Fair.comp_equiv {J I : Type*} {σ : ℕ → J} (hσ : Fair σ) (e : J ≃ I) : Fair (e ∘ σ) := by
  intro i N
  obtain ⟨n, hn, h⟩ := hσ (e.symm i) N
  exact ⟨n, hn, by simp [h]⟩

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, LinearOrder (S i)]
  [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]

/-- **Sequential least-best-response dynamics**: at step `n`, player `σ n` switches to her
least best response to the current profile. -/
noncomputable def seqLeastBR (u : I → (∀ j, S j) → ℝ) (σ : ℕ → I) (x₀ : ∀ j, S j) :
    ℕ → ∀ j, S j
  | 0 => x₀
  | n + 1 => update (seqLeastBR u σ x₀ n) (σ n) (leastBR u (σ n) (seqLeastBR u σ x₀ n))

/-- **Sequential greatest-best-response dynamics**. -/
noncomputable def seqGreatestBR (u : I → (∀ j, S j) → ℝ) (σ : ℕ → I) (x₀ : ∀ j, S j) :
    ℕ → ∀ j, S j
  | 0 => x₀
  | n + 1 => update (seqGreatestBR u σ x₀ n) (σ n) (greatestBR u (σ n) (seqGreatestBR u σ x₀ n))

section Least

variable {u : I → (∀ j, S j) → ℝ} {σ : ℕ → I} {x₀ : ∀ j, S j}

/-- The path stays below its least best responses. -/
theorem seqLeastBR_le_leastBR (hu : HasStrategicComplements u)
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
    · rw [hi, update_self]; exact leastBR_mono hu (σ n) hstep
    · rw [update_of_ne hi]; exact (ih i).trans (leastBR_mono hu i hstep)

/-- The path **rises**. -/
theorem seqLeastBR_monotone (hu : HasStrategicComplements u)
    (hx₀ : ∀ i, x₀ i ≤ leastBR u i x₀) : Monotone (seqLeastBR u σ x₀) := by
  refine monotone_nat_of_le_succ fun n j => ?_
  show _ ≤ update (seqLeastBR u σ x₀ n) (σ n) (leastBR u (σ n) (seqLeastBR u σ x₀ n)) j
  by_cases hj : j = σ n
  · rw [hj, update_self]; exact seqLeastBR_le_leastBR hu hx₀ n (σ n)
  · simp [update_of_ne hj]

/-- The path stays **below every equilibrium** above its starting point. -/
theorem seqLeastBR_le_nash (hu : HasStrategicComplements u) {s : ∀ j, S j}
    (hs : IsNash u s) (hx₀s : x₀ ≤ s) (n : ℕ) : seqLeastBR u σ x₀ n ≤ s := by
  induction n with
  | zero => exact hx₀s
  | succ n ih =>
    intro j
    show update (seqLeastBR u σ x₀ n) (σ n) (leastBR u (σ n) (seqLeastBR u σ x₀ n)) j ≤ s j
    by_cases hj : j = σ n
    · rw [hj, update_self]
      exact (leastBR_mono hu (σ n) ih).trans
        (leastBR_le ((isNash_iff_bestResponse u s).1 hs (σ n)))
    · rw [update_of_ne hj]; exact ih j

/-- **Convergence to the least equilibrium above `x₀`**: with a fair schedule, the sequential
least-best-response path is eventually constant at a pure equilibrium `s ≥ x₀` that lies below
every pure equilibrium above `x₀`. -/
theorem seqLeastBR_eventually_least_nash [Fintype I] (hu : HasStrategicComplements u)
    (hσ : Fair σ) (hx₀ : ∀ i, x₀ i ≤ leastBR u i x₀) :
    ∃ s N, IsNash u s ∧ x₀ ≤ s ∧ (∀ s', IsNash u s' → x₀ ≤ s' → s ≤ s') ∧
      ∀ n, N ≤ n → seqLeastBR u σ x₀ n = s := by
  have hmono := seqLeastBR_monotone (σ := σ) hu hx₀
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
  refine ⟨s, N, hnash, ?_, fun s' hs' hxs' => seqLeastBR_le_nash hu hs' hxs' N, hN⟩
  exact hmono (Nat.zero_le N)

/-- From the **bottom** profile, fair sequential least-best-response dynamics reach the
**least pure equilibrium** in finitely many steps. -/
theorem seqLeastBR_bot_eventually_least_nash [Fintype I] (hu : HasStrategicComplements u)
    (hσ : Fair σ) :
    ∃ s N, IsNash u s ∧ (∀ s', IsNash u s' → s ≤ s') ∧
      ∀ n, N ≤ n → seqLeastBR u σ (fun i => (univ : Finset (S i)).min' univ_nonempty) n = s := by
  obtain ⟨s, N, hs, -, hmin, hN⟩ := seqLeastBR_eventually_least_nash (σ := σ)
    (x₀ := fun i => (univ : Finset (S i)).min' univ_nonempty) hu hσ
    fun i => min'_le _ _ (mem_univ _)
  exact ⟨s, N, hs, fun s' hs' => hmin s' hs' fun i => min'_le _ _ (mem_univ _), hN⟩

end Least

section Greatest

variable {u : I → (∀ j, S j) → ℝ} {σ : ℕ → I} {x₀ : ∀ j, S j}

/-- Dually, started above its greatest best responses, the path stays above them. -/
theorem greatestBR_le_seqGreatestBR (hu : HasStrategicComplements u)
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
    · rw [hi, update_self]; exact greatestBR_mono hu (σ n) hstep
    · rw [update_of_ne hi]; exact (greatestBR_mono hu i hstep).trans (ih i)

/-- The path **falls**. -/
theorem seqGreatestBR_antitone (hu : HasStrategicComplements u)
    (hx₀ : ∀ i, greatestBR u i x₀ ≤ x₀ i) : Antitone (seqGreatestBR u σ x₀) := by
  refine antitone_nat_of_succ_le fun n j => ?_
  show update (seqGreatestBR u σ x₀ n) (σ n) (greatestBR u (σ n) (seqGreatestBR u σ x₀ n)) j ≤ _
  by_cases hj : j = σ n
  · rw [hj, update_self]; exact greatestBR_le_seqGreatestBR hu hx₀ n (σ n)
  · simp [update_of_ne hj]

/-- The path stays **above every equilibrium** below its starting point. -/
theorem nash_le_seqGreatestBR (hu : HasStrategicComplements u) {s : ∀ j, S j}
    (hs : IsNash u s) (hsx₀ : s ≤ x₀) (n : ℕ) : s ≤ seqGreatestBR u σ x₀ n := by
  induction n with
  | zero => exact hsx₀
  | succ n ih =>
    intro j
    show s j ≤ update (seqGreatestBR u σ x₀ n) (σ n) (greatestBR u (σ n) (seqGreatestBR u σ x₀ n)) j
    by_cases hj : j = σ n
    · rw [hj, update_self]
      exact (le_greatestBR ((isNash_iff_bestResponse u s).1 hs (σ n))).trans
        (greatestBR_mono hu (σ n) ih)
    · rw [update_of_ne hj]; exact ih j

/-- **Convergence to the greatest equilibrium below `x₀`**: with a fair schedule, the
sequential greatest-best-response path is eventually constant at a pure equilibrium `s ≤ x₀`
that lies above every pure equilibrium below `x₀`. -/
theorem seqGreatestBR_eventually_greatest_nash [Fintype I] (hu : HasStrategicComplements u)
    (hσ : Fair σ) (hx₀ : ∀ i, greatestBR u i x₀ ≤ x₀ i) :
    ∃ s N, IsNash u s ∧ s ≤ x₀ ∧ (∀ s', IsNash u s' → s' ≤ x₀ → s' ≤ s) ∧
      ∀ n, N ≤ n → seqGreatestBR u σ x₀ n = s := by
  have hanti := seqGreatestBR_antitone (σ := σ) hu hx₀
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
  refine ⟨s, N, hnash, ?_, fun s' hs' hs'x => nash_le_seqGreatestBR hu hs' hs'x N, hN⟩
  exact hanti (Nat.zero_le N)

/-- From the **top** profile, fair sequential greatest-best-response dynamics reach the
**greatest pure equilibrium** in finitely many steps. -/
theorem seqGreatestBR_top_eventually_greatest_nash [Fintype I] (hu : HasStrategicComplements u)
    (hσ : Fair σ) :
    ∃ s N, IsNash u s ∧ (∀ s', IsNash u s' → s' ≤ s) ∧
      ∀ n, N ≤ n → seqGreatestBR u σ (fun i => (univ : Finset (S i)).max' univ_nonempty) n = s := by
  obtain ⟨s, N, hs, -, hmax, hN⟩ := seqGreatestBR_eventually_greatest_nash (σ := σ)
    (x₀ := fun i => (univ : Finset (S i)).max' univ_nonempty) hu hσ
    fun i => le_max' _ _ (mem_univ _)
  exact ⟨s, N, hs, fun s' hs' => hmax s' hs' fun i => le_max' _ _ (mem_univ _), hN⟩

end Greatest

/-! ### Witnesses -/

/-- In the coordination game the least best response is to match the opponent. -/
theorem coordGame_leastBR (s : Bool → Bool) (i : Bool) :
    leastBR (S := fun _ : Bool => Bool) coordGame i s = s (!i) := by
  have hbr := leastBR_isBR (S := fun _ : Bool => Bool) coordGame i s
  have hle := leastBR_le (S := fun _ : Bool => Bool) (u := coordGame) (i := i) (s := s)
    (t := s (!i)) (by
      intro t; cases i <;> cases t <;> cases h0 : s false <;> cases h1 : s true <;>
        simp [coordGame, update, h0, h1])
  generalize leastBR (S := fun _ : Bool => Bool) coordGame i s = b at hbr hle
  have := hbr (s (!i))
  cases i <;> cases b <;> cases h0 : s false <;> cases h1 : s true <;>
    simp_all [coordGame, update] <;> norm_num at this

/-- **Simultaneous** best responses in the coordination game cycle between `(false, true)` and
`(true, false)`. -/
theorem coordGame_simultaneous_cycle :
    (fun i => leastBR (S := fun _ : Bool => Bool) coordGame i id) = (fun b => !b) ∧
      (fun i => leastBR (S := fun _ : Bool => Bool) coordGame i (fun b => !b)) = id := by
  constructor <;> funext i <;> rw [coordGame_leastBR] <;> cases i <;> rfl

/-- Alternating schedule: player `false` revises at even steps, player `true` at odd steps. -/
def alternate (n : ℕ) : Bool := decide (n % 2 = 1)

theorem fair_alternate : Fair alternate := by
  intro i N
  cases i
  · exact ⟨2 * N, by omega, by simp [alternate]⟩
  · exact ⟨2 * N + 1, by omega, by simp [alternate, Nat.add_mod]⟩

/-- **Sequential** updating from the same start `(false, true)` reaches the equilibrium
`(true, true)` after one step and stays there. -/
theorem coordGame_seqLeastBR (n : ℕ) (hn : 1 ≤ n) :
    seqLeastBR (S := fun _ : Bool => Bool) coordGame alternate id n = fun _ => true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · funext j
      simp only [seqLeastBR, coordGame_leastBR]
      cases j <;> simp [alternate, update]
    · rw [seqLeastBR, ih hpos, coordGame_leastBR]
      funext j
      by_cases hj : j = alternate n
      · subst hj; simp
      · simp [update_of_ne hj]

/-- The constant game: every player always gets `0`. -/
def constGame (_ : Bool) (_ : Bool → Bool) : ℝ := 0

theorem constGame_complements : HasStrategicComplements (S := fun _ : Bool => Bool) constGame := by
  intro _ _ _ _ _ _ _; simp [constGame]

theorem constGame_isNash (s : Bool → Bool) : IsNash (S := fun _ : Bool => Bool) constGame s := by
  intro _ _; simp [constGame]

/-- In the constant game the greatest best response is always `true`. -/
theorem constGame_greatestBR (s : Bool → Bool) (i : Bool) :
    greatestBR (S := fun _ : Bool => Bool) constGame i s = true := by
  have := le_greatestBR (S := fun _ : Bool => Bool) (u := constGame) (i := i) (s := s)
    (t := true) (fun _ => by simp [constGame])
  revert this
  cases greatestBR (S := fun _ : Bool => Bool) constGame i s <;> simp

/-- **The selection matters**: in the constant game every profile is an equilibrium, so the
least equilibrium is the bottom `(false, false)`, yet sequential greatest-best-response
updating started there ends at the top `(true, true)`. -/
theorem constGame_seqGreatestBR (n : ℕ) (hn : 2 ≤ n) :
    (∀ s, IsNash (S := fun _ : Bool => Bool) constGame s) ∧
      seqGreatestBR (S := fun _ : Bool => Bool) constGame alternate (fun _ => false) n =
        fun _ => true := by
  refine ⟨constGame_isNash, ?_⟩
  induction n with
  | zero => omega
  | succ n ih =>
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
    · funext j
      simp only [seqGreatestBR, constGame_greatestBR]
      cases j <;> simp [alternate, update]
    · rw [seqGreatestBR, ih hn2, constGame_greatestBR]
      funext j
      by_cases hj : j = alternate n
      · subst hj; simp
      · simp [update_of_ne hj]

end Econ
