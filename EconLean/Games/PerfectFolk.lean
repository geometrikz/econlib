/-
# The perfect folk theorem with mutual minmax punishments (Fudenberg–Maskin)

Fudenberg and Maskin (1986), Thm. 1 (two players); Fudenberg–Tirole (1991), Ch. 5.
Setting of `Games/Repeated.lean`: perfect monitoring of pure action profiles, common discount
factor `δ ∈ [0, 1)`.

The **Fudenberg–Maskin profile** `fmProfile a m L` is an automaton. In the cooperative state play
`a`; after any departure from `a` play the **mutual punishment profile** `m` for `L` periods; any
departure from `m` during the punishment restarts it; after `L` clean punishment periods return to
`a`. The state reached after a history is `fmState`, and `fmValue n` is a player's value of
following the profile from state `n` (`0` = cooperation, `n ≥ 1` = `n` punishment periods left).

* `fmProfile_isSPE`: the profile is a **subgame perfect equilibrium** whenever `m` holds each
  player `i` to at most `v i` (`uᵢ(sᵢ, m₋ᵢ) ≤ vᵢ`), punishment is worse than cooperation, the
  one-shot gain from leaving `a` is outweighed by the punishment, and `vᵢ` does not exceed the
  value of starting the punishment. Deviations to all repeated-game strategies are checked after
  every history.
* `perfect_folk_mutualMinmax`: with finitely many players and bounded payoffs, if a mutual
  punishment profile holds every player strictly below `uᵢ(a)`, then for all `δ` close to `1`
  some punishment length `L` makes the profile a subgame perfect equilibrium with outcome `a`
  in every period.
* `perfect_folk_twoPlayer`: **two-player perfect folk theorem** (the pure-action, pure-minmax
  special case of Fudenberg–Maskin 1986, Thm. 1): in a finite two-player game every pure
  profile that gives both players strictly more than their pure minmax values is the outcome
  of a subgame perfect equilibrium for all `δ` close to `1`. With two players the profile in
  which each player minmaxes the other holds both down at once.

Not formalized: mixed minmax strategies (unobservable mixing needs the Fudenberg–Maskin
indifference construction); Fudenberg–Maskin's Thm. 2 for more than two players without a
mutual punishment profile (full dimensionality and player-specific punishments; with a mutual
punishment profile, `perfect_folk_mutualMinmax` covers any finite number of players); and
payoffs that are not stage payoffs of a pure profile.
-/
module

public import EconLean.Games.MinmaxFolk

@[expose] public section

namespace Econ

open Function Filter Topology Finset

variable {I : Type*} [DecidableEq I] {S : I → Type*}

section FM

open Classical

/-- The automaton state after a history (most recent first): `0` is cooperation, `n ≥ 1` means
`n` punishment periods remain. -/
noncomputable def fmState (a m : ∀ j, S j) (L : ℕ) : List (∀ j, S j) → ℕ
  | [] => 0
  | b :: h => if fmState a m L h = 0 then (if b = a then 0 else L)
      else (if b = m then fmState a m L h - 1 else L)

/-- **Fudenberg–Maskin profile**: play `a` in the cooperative state and `m` while punishing. -/
noncomputable def fmProfile (a m : ∀ j, S j) (L : ℕ) : RepeatedProfile S :=
  fun j h => if fmState a m L h = 0 then a j else m j

/-- Player `i`'s value of following the profile from a state with `n` punishment periods left. -/
noncomputable def fmValue (u : I → (∀ j, S j) → ℝ) (δ : ℝ) (a m : ∀ j, S j) (i : I) (n : ℕ) :
    ℝ :=
  (1 - δ ^ n) * u i m + δ ^ n * u i a

variable {a m : ∀ j, S j} {L : ℕ}

omit [DecidableEq I] in
lemma fmState_le (h : List (∀ j, S j)) : fmState a m L h ≤ L := by
  induction h with
  | nil => simp [fmState]
  | cons b h ih =>
    simp only [fmState]
    split_ifs <;> omega

omit [DecidableEq I] in
lemma fmValue_succ (u : I → (∀ j, S j) → ℝ) (δ : ℝ) (i : I) (n : ℕ) :
    fmValue u δ a m i (n + 1) = (1 - δ) * u i m + δ * fmValue u δ a m i n := by
  simp only [fmValue, pow_succ]; ring

omit [DecidableEq I] in
lemma fmProfile_eq (h : List (∀ j, S j)) :
    (fun j => fmProfile a m L j h) = if fmState a m L h = 0 then a else m := by
  funext j; simp only [fmProfile]; split_ifs <;> rfl

omit [DecidableEq I] in
/-- From a history in state `0`, nobody deviates and `a` is played forever. -/
lemma fmProfile_path_nil (t : ℕ) : pathFrom (fmProfile a m L) [] t = a ∧
    fmState a m L (histFrom (fmProfile a m L) [] t) = 0 := by
  induction t with
  | zero =>
    refine ⟨?_, rfl⟩
    show (fun j => fmProfile a m L j []) = a
    rw [fmProfile_eq]; simp [fmState]
  | succ t ih =>
    have h0 : fmState a m L (histFrom (fmProfile a m L) [] (t + 1)) = 0 := by
      rw [histFrom_succ, fmState, ih.2, ih.1]; simp
    refine ⟨?_, h0⟩
    show (fun j => fmProfile a m L j _) = a
    rw [fmProfile_eq, h0]; rfl

omit [DecidableEq I] in
/-- The value of following the profile from any history is `fmValue` of its state. -/
lemma discPayoff_fmProfile {u : I → (∀ j, S j) → ℝ} {δ M : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ i b, |u i b| ≤ M) (h : List (∀ j, S j)) (i : I) :
    discPayoff u δ (fmProfile a m L) h i = fmValue u δ a m i (fmState a m L h) := by
  set H := histFrom (fmProfile a m L) h
  have hp : ∀ t, pathFrom (fmProfile a m L) h t = if fmState a m L (H t) = 0 then a else m :=
    fun t => fmProfile_eq _
  let W : ℕ → ℝ := fun t => fmValue u δ a m i (fmState a m L (H t))
  have hstep : ∀ t, (1 - δ) * u i (pathFrom (fmProfile a m L) h t) + δ * W (t + 1) = W t := by
    intro t
    have hnext : H (t + 1) = pathFrom (fmProfile a m L) h t :: H t := histFrom_succ _ _ _
    simp only [W, hnext, hp t]
    rcases Nat.eq_zero_or_eq_succ_pred (fmState a m L (H t)) with h0 | hk
    · simp only [fmState, h0, ↓reduceIte, fmValue, pow_zero]; ring
    · have hne : fmState a m L (H t) ≠ 0 := by omega
      simp only [fmState, hne, ↓reduceIte]
      rw [hk, fmValue_succ]; simp
  have hWb : ∀ t, |W t| ≤ |u i m| + |u i a| := by
    intro t
    have hx0 : 0 ≤ δ ^ fmState a m L (H t) := pow_nonneg hδ0 _
    have hx1 : δ ^ fmState a m L (H t) ≤ 1 := pow_le_one₀ hδ0 hδ1.le
    simp only [W, fmValue]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hx0]
    nlinarith [abs_nonneg (u i m), abs_nonneg (u i a)]
  have hsum := summable_disc hδ0 hδ1 fun t => hM i (pathFrom (fmProfile a m L) h t)
  have hle := discPayoff_le_of_bellman hδ0 hδ1 hsum hWb fun t => (hstep t).le
  have hge := discPayoff_le_of_bellman (g := fun t => -u i (pathFrom (fmProfile a m L) h t))
    (W := fun t => -W t) hδ0 hδ1 (by simpa [mul_neg] using hsum.neg)
    (fun t => by simpa using hWb t) fun t => by linarith [hstep t]
  simp only [mul_neg, tsum_neg] at hge
  have : W 0 = fmValue u δ a m i (fmState a m L h) := rfl
  unfold discPayoff
  linarith

/-- **The Fudenberg–Maskin profile is subgame perfect.** Suppose the punishment profile `m`
holds each player `i` to at most `v i`, punishment is worse than cooperation
(`uᵢ(m) ≤ uᵢ(a)`), deviating from `a` once and then being punished for `L` periods does not pay,
and `vᵢ` is at most the value of starting the punishment. Then after every history no player
gains by switching to any repeated-game strategy. Stage payoffs are bounded. -/
theorem fmProfile_isSPE {u : I → (∀ j, S j) → ℝ} {δ M : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hM : ∀ i b, |u i b| ≤ M) {v : I → ℝ} (hpun : ∀ i (s : S i), u i (update m i s) ≤ v i)
    (hma : ∀ i, u i m ≤ u i a)
    (hcoop : ∀ i (s : S i), (1 - δ) * u i (update a i s) + δ * fmValue u δ a m i L ≤ u i a)
    (hpunish : ∀ i, v i ≤ fmValue u δ a m i L) :
    IsRepeatedSPE u δ (fmProfile a m L) := by
  refine ⟨hδ0, hδ1, fun h i τ => ?_⟩
  rw [discPayoff_fmProfile hδ0 hδ1 hM]
  set σ' := update (fmProfile a m L) i τ
  set H := histFrom σ' h
  let W : ℕ → ℝ := fun t => fmValue u δ a m i (fmState a m L (H t))
  have hpath : ∀ t, pathFrom σ' h t =
      update (if fmState a m L (H t) = 0 then a else m) i (τ (H t)) := by
    intro t
    rw [← fmProfile_eq]
    funext j
    by_cases hj : j = i
    · subst hj; simp [pathFrom, σ', H]
    · simp only [pathFrom, σ', H, update_of_ne hj]
  -- the value is decreasing in the remaining punishment length
  have hmono : ∀ n, n ≤ L → fmValue u δ a m i L ≤ fmValue u δ a m i n := by
    intro n hn
    have := pow_le_pow_of_le_one hδ0 hδ1.le hn
    simp only [fmValue]; nlinarith [hma i]
  have hWb : ∀ t, |W t| ≤ |u i m| + |u i a| := by
    intro t
    have hx0 : 0 ≤ δ ^ fmState a m L (H t) := pow_nonneg hδ0 _
    have hx1 : δ ^ fmState a m L (H t) ≤ 1 := pow_le_one₀ hδ0 hδ1.le
    simp only [W, fmValue]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hx0]
    nlinarith [abs_nonneg (u i m), abs_nonneg (u i a)]
  have hstep : ∀ t, (1 - δ) * u i (pathFrom σ' h t) + δ * W (t + 1) ≤ W t := by
    intro t
    have hnext : H (t + 1) = pathFrom σ' h t :: H t := histFrom_succ _ _ _
    simp only [W, hnext]
    rcases Nat.eq_zero_or_eq_succ_pred (fmState a m L (H t)) with h0 | hk
    · rw [hpath t]
      simp only [fmState, h0, ↓reduceIte]
      by_cases hp : update a i (τ (H t)) = a
      · simp only [hp, ↓reduceIte, fmValue, pow_zero]; ring_nf; rfl
      · simp only [hp, ↓reduceIte]
        have := hcoop i (τ (H t))
        simp only [fmValue, pow_zero] at this ⊢; linarith
    · have hne : fmState a m L (H t) ≠ 0 := by omega
      rw [hpath t]
      simp only [fmState, hne, ↓reduceIte]
      by_cases hp : update m i (τ (H t)) = m
      · simp only [hp, ↓reduceIte]
        rw [hk, fmValue_succ]; simp
      · simp only [hp, ↓reduceIte]
        have h1 := hpun i (τ (H t))
        have h2 := hmono _ (fmState_le (a := a) (m := m) (H t))
        have h3 := hpunish i
        nlinarith
  have := discPayoff_le_of_bellman hδ0 hδ1 (summable_disc hδ0 hδ1 fun t => hM i _) hWb hstep
  exact this

/-- **Perfect folk theorem with a mutual punishment profile** (Fudenberg–Maskin 1986): with
finitely many players and bounded payoffs, if the profile `m` holds every player `i` to at most
`v i < uᵢ(a)`, then for all `δ` close to `1` there is a punishment length `L` for which the
Fudenberg–Maskin profile is a subgame perfect equilibrium playing `a` in every period. -/
theorem perfect_folk_mutualMinmax [Finite I] {u : I → (∀ j, S j) → ℝ} {M : ℝ}
    (hM : ∀ i b, |u i b| ≤ M) {v : I → ℝ} (hpun : ∀ i (s : S i), u i (update m i s) ≤ v i)
    (hgain : ∀ i, v i < u i a) :
    ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∃ L : ℕ, IsRepeatedSPE u δ (fmProfile a m L) ∧
      ∀ t, pathFrom (fmProfile a m L) [] t = a := by
  have hmv : ∀ i, u i m ≤ v i := fun i => by simpa using hpun i (m i)
  set g : I → ℝ := fun i => u i a - u i m
  have hg : ∀ i, 0 < g i := fun i => by simp only [g]; linarith [hmv i, hgain i]
  set ρ : I → ℝ := fun i => (v i - u i m) / g i
  have hρ1 : ∀ i, ρ i < 1 := fun i => (div_lt_one (hg i)).2 (by simp only [g]; linarith [hgain i])
  -- a common bound `c0 < 1` on the `ρ i`
  obtain ⟨c0, hc00, hc01, hρc⟩ : ∃ c0 : ℝ, 0 ≤ c0 ∧ c0 < 1 ∧ ∀ i, ρ i ≤ c0 := by
    have := Fintype.ofFinite I
    set s := insert (0 : ℝ) (univ.image ρ)
    refine ⟨s.max' (insert_nonempty _ _), le_max' s 0 (mem_insert_self _ _), ?_,
      fun i => le_max' s (ρ i) (mem_insert_of_mem (mem_image_of_mem ρ (mem_univ i)))⟩
    obtain hmem := max'_mem s (insert_nonempty _ _)
    rcases mem_insert.1 hmem with h | h
    · rw [h]; norm_num
    · obtain ⟨j, -, hj⟩ := mem_image.1 h; rw [← hj]; exact hρ1 j
  set c := (c0 + 1) / 2
  have hc0c : c0 < c := by simp only [c]; linarith
  have hc1 : c < 1 := by simp only [c]; linarith
  have hcpos : 0 < c := by simp only [c]; linarith
  have hev : ∀ i, ∀ᶠ δ in 𝓝[<] (1 : ℝ), (1 - δ) * (M - u i a) ≤ δ * g i * (1 - c) := by
    intro i
    have hMa : u i a ≤ M := (abs_le.1 (hM i a)).2
    have hk : 0 < g i * (1 - c) := mul_pos (hg i) (by linarith)
    have hden : 0 < M - u i a + g i * (1 - c) := by linarith
    have ht1 : (M - u i a) / (M - u i a + g i * (1 - c)) < 1 := (div_lt_one hden).2 (by linarith)
    filter_upwards [Ioo_mem_nhdsLT ht1] with δ hδ
    have := (div_lt_iff₀ hden).1 hδ.1
    nlinarith
  have hall := ((eventually_all.2 hev).and (Ioo_mem_nhdsLT (show c0 / c < 1 from
    (div_lt_one hcpos).2 hc0c))).and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos))
  filter_upwards [hall] with δ hδ
  obtain ⟨⟨hδi, hδc, -⟩, hδ0, hδ1⟩ := hδ
  have hδ0' := hδ0.le
  -- the punishment length: the least `L` with `δ ^ L ≤ c`
  classical
  have hex : ∃ n, δ ^ n ≤ c := (exists_pow_lt_of_lt_one hcpos hδ1).imp fun _ h => h.le
  set L := Nat.find hex
  have hL : δ ^ L ≤ c := Nat.find_spec hex
  have hL0 : L ≠ 0 := fun h0 => by
    have := hL; rw [h0, pow_zero] at this; linarith
  have hL' : c < δ ^ (L - 1) := by
    have := Nat.find_min hex (show L - 1 < L by omega); push Not at this; exact this
  have hxL : δ ^ L = δ * δ ^ (L - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hδc' : c0 < δ * c := by have := (div_lt_iff₀ hcpos).1 hδc; linarith
  have hlow : c0 ≤ δ ^ L := by rw [hxL]; nlinarith
  refine ⟨L, fmProfile_isSPE hδ0' hδ1 hM hpun (fun i => (hmv i).trans (hgain i).le)
    (fun i s => ?_) (fun i => ?_), fun t => (fmProfile_path_nil t).1⟩
  · have hdev : u i (update a i s) ≤ M := (abs_le.1 (hM i _)).2
    have hi := hδi i
    have h3 : 0 ≤ δ * g i * (c - δ ^ L) :=
      mul_nonneg (mul_nonneg hδ0' (hg i).le) (sub_nonneg.2 hL)
    simp only [fmValue]
    simp only [g] at hi h3
    nlinarith
  · have hρ : ρ i * g i = v i - u i m := div_mul_cancel₀ _ (hg i).ne'
    have hle : ρ i * g i ≤ δ ^ L * g i :=
      mul_le_mul_of_nonneg_right ((hρc i).trans hlow) (hg i).le
    simp only [fmValue]
    simp only [g] at hρ hle
    nlinarith

end FM

/-- **Two-player perfect folk theorem** (the pure-action, pure-minmax special case of
Fudenberg–Maskin 1986, Thm. 1): in a finite two-player stage game, every pure profile that
gives both players strictly more than their pure-strategy minmax values is the outcome of a
subgame perfect equilibrium of the repeated game for all `δ` close enough to `1`. -/
theorem perfect_folk_twoPlayer {S : Bool → Type*} [∀ j, Fintype (S j)] [∀ j, Nonempty (S j)]
    {u : Bool → (∀ j, S j) → ℝ} {a : ∀ j, S j} (hgain : ∀ i, pureMinmax u i < u i a) :
    ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∃ σ : RepeatedProfile S, IsRepeatedSPE u δ σ ∧
      ∀ t, pathFrom σ [] t = a := by
  classical
  have hp : ∀ i, ∃ b ∈ (univ : Finset (∀ j, S j)), bestDevPayoff u i b = pureMinmax u i :=
    fun i => by
      obtain ⟨b, hb, h⟩ := exists_mem_eq_inf' (univ_nonempty (α := ∀ j, S j)) (bestDevPayoff u i)
      exact ⟨b, hb, h.symm⟩
  choose p _ hp using hp
  -- mutual minmax: each player plays her part of the profile minmaxing the other
  let m : ∀ j, S j := fun j => p (!j) j
  have hupd : ∀ i (s : S i), update m i s = update (p i) i s := by
    intro i s; funext k
    by_cases hk : k = i
    · subst hk; simp
    · have : k = !i := by cases k <;> cases i <;> simp_all
      subst this
      simp only [update_of_ne hk, m, Bool.not_not]
  obtain ⟨M, hM⟩ : ∃ M, ∀ i b, |u i b| ≤ M :=
    ⟨∑ ib : Bool × (∀ j, S j), |u ib.1 ib.2|, fun i b =>
      single_le_sum (f := fun ib : Bool × (∀ j, S j) => |u ib.1 ib.2|) (fun _ _ => abs_nonneg _)
        (mem_univ (i, b))⟩
  have hpun : ∀ i (s : S i), u i (update m i s) ≤ pureMinmax u i := fun i s => by
    rw [hupd, ← hp i]; exact le_sup' (fun s : S i => u i (update (p i) i s)) (mem_univ s)
  filter_upwards [perfect_folk_mutualMinmax (a := a) hM hpun hgain] with δ ⟨L, hL⟩
  exact ⟨fmProfile a m L, hL⟩

/-! ### Witness -/

/-- In the repeated prisoners' dilemma, mutual silence is supported in a subgame perfect
equilibrium by one period of mutual confession after any departure, at `δ = 1/2`. -/
example : IsRepeatedSPE pdPayoff (1 / 2)
    (fmProfile (fun _ => false) (fun _ => true) 1) := by
  refine fmProfile_isSPE (M := 10) (v := fun _ => -5) (by norm_num) (by norm_num)
    (fun i b => ?_) (fun i s => ?_) (fun i => ?_) (fun i s => ?_) (fun i => ?_)
  · simp only [pdPayoff]; split <;> norm_num
  · cases i <;> cases s <;> simp [pdPayoff, update] <;> norm_num
  · cases i <;> simp [pdPayoff]
  · cases i <;> cases s <;> simp [pdPayoff, update, fmValue] <;> norm_num
  · cases i <;> simp [pdPayoff, fmValue] <;> norm_num

end Econ
