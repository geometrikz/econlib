/-
# Mixed-strategy minmax values

Fudenberg–Tirole (1991), §5.1.1 (the minmax value and individual rationality); Fudenberg–Maskin
(1986). Player `i`'s **mixed minmax value** is

  `vᵢ = min_{σ₋ᵢ} max_{sᵢ} uᵢ(sᵢ, σ₋ᵢ)`,

the lowest payoff the others can hold `i` to by mixing independently, when `i` best-responds.
Here the minimum ranges over full mixed profiles `σ`, whose own coordinate `σ i` does not affect
`max_{sᵢ} uᵢ(sᵢ, σ₋ᵢ)` (`bestPureDev`).

* `exists_mixedMinmax_attained`: the minimum is attained (mixed profiles form a compact set and
  `bestPureDev` is continuous), and `mixedMinmax_le_bestPureDev`: against any mixed profile of
  the others, `i`'s best reply earns at least `vᵢ` (this is minmax, not maxmin: `i` replies
  knowing the others' mixtures).
* `mixedMinmax_le_pureMinmax`: the mixed minmax is weakly below the pure one (`pureMinmax`,
  `Games/MinmaxFolk`), because pure profiles are mixed profiles.
* `mixedMinmax_le_of_isMixedNash` (individual rationality): in every mixed Nash equilibrium of
  the stage game each player gets at least her mixed minmax value.
* `isGreatest_bestPureDev`: the best pure reply is also the best mixed reply, so the definition
  agrees with Fudenberg–Tirole's `max_{αᵢ}`.
* Witnesses: in matching pennies the matcher's pure minmax is `1` but her mixed minmax is `0`
  (`pennies_pureMinmax`, `pennies_mixedMinmax`), so the inequality can be strict. Matching
  pennies is zero-sum, so this does not enlarge any folk-theorem set; `pennyStag` (the matcher's
  pennies payoffs, and a player `false` who wants both to play `true`) has a pure profile that is
  strictly individually rational for the mixed minmax but not for the pure one
  (`exists_strictlyIR_mixed_not_pure`).

Not formalized: the Nash folk theorem with mixed minmax punishments (in this library repeated-game
strategies are pure, so punishers cannot randomize; for the perfect folk theorem the
punishers' randomizations must also be observable or made incentive compatible, as in
Fudenberg–Maskin). Maxmin values and the two-player equality maxmin = minmax are in
`Games/Maxmin`. The correlated minmax, which can be lower with three or more players, is in
`Games/CorrelatedMinmax`.
-/
module

public import EconLean.Games.MinmaxFolk
public import EconLean.Games.Mixed
public import Mathlib.Topology.Order.Lattice

@[expose] public section

namespace Econ

open Function Finset

variable {I : Type*} [Fintype I] [DecidableEq I] {S : I → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]

/-- Player `i`'s best payoff from a pure strategy against the others' mixtures in `σ`. -/
noncomputable def bestPureDev (u : I → (∀ j, S j) → ℝ) (σ : ∀ i, S i → ℝ) (i : I) : ℝ :=
  univ.sup' univ_nonempty fun t : S i => pureDev u σ i t

/-- Player `i`'s **mixed minmax value** `min_{σ₋ᵢ} max_{sᵢ} uᵢ(sᵢ, σ₋ᵢ)` (an `sInf`, attained by
`exists_mixedMinmax_attained`). The minimum is over independent mixtures of the others (not the
correlated minmax); `σ i` is minimized over too but does not affect `bestPureDev`. -/
noncomputable def mixedMinmax (u : I → (∀ j, S j) → ℝ) (i : I) : ℝ :=
  sInf ((fun σ => bestPureDev u σ i) '' {σ | IsMixedProfile σ})

omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)] in
/-- Mixed profiles form a compact set. -/
theorem isCompact_setOf_isMixedProfile : IsCompact {σ : ∀ i, S i → ℝ | IsMixedProfile σ} := by
  have : {σ : ∀ i, S i → ℝ | IsMixedProfile σ} = Set.pi Set.univ fun i => lotteries (S i) := by
    ext σ; simp [IsMixedProfile, Set.mem_pi]
  rw [this]
  exact isCompact_univ_pi fun i => isCompact_lotteries (S i)

omit [Fintype I] [DecidableEq I] [∀ i, Nonempty (S i)] in
/-- A pure profile is a mixed profile. -/
theorem pureProfile_isMixed (s : ∀ i, S i) : IsMixedProfile (pureProfile s) :=
  fun i => degenerate_mem (s i)

/-- `bestPureDev` is continuous in the mixed profile. -/
theorem continuous_bestPureDev (u : I → (∀ j, S j) → ℝ) (i : I) :
    Continuous fun σ : ∀ i, S i → ℝ => bestPureDev u σ i :=
  Continuous.finset_sup'_apply _ fun t _ => continuous_pureDev u i t

/-- **The mixed minmax is attained**, and it is a lower bound for `bestPureDev` over all mixed
profiles. -/
theorem exists_mixedMinmax_attained (u : I → (∀ j, S j) → ℝ) (i : I) :
    ∃ σ, IsMixedProfile σ ∧ bestPureDev u σ i = mixedMinmax u i ∧
      ∀ τ, IsMixedProfile τ → mixedMinmax u i ≤ bestPureDev u τ i := by
  have hne : {σ : ∀ i, S i → ℝ | IsMixedProfile σ}.Nonempty :=
    ⟨pureProfile fun i => Classical.arbitrary (S i),
      pureProfile_isMixed fun i => Classical.arbitrary (S i)⟩
  obtain ⟨σ, hσ, hmin⟩ := isCompact_setOf_isMixedProfile.exists_isMinOn hne
    (continuous_bestPureDev u i).continuousOn
  have hleast : IsLeast ((fun σ => bestPureDev u σ i) '' {σ | IsMixedProfile σ})
      (bestPureDev u σ i) :=
    ⟨⟨σ, hσ, rfl⟩, by rintro _ ⟨τ, hτ, rfl⟩; exact hmin hτ⟩
  have heq : mixedMinmax u i = bestPureDev u σ i := hleast.csInf_eq
  exact ⟨σ, hσ, heq.symm, fun τ hτ => heq ▸ hmin hτ⟩

/-- **The minmax bounds every best reply**: against any mixed profile of the others, `i`'s best
reply (chosen knowing that profile) earns at least `vᵢ`. -/
theorem mixedMinmax_le_bestPureDev (u : I → (∀ j, S j) → ℝ) {σ : ∀ i, S i → ℝ}
    (hσ : IsMixedProfile σ) (i : I) : mixedMinmax u i ≤ bestPureDev u σ i := by
  obtain ⟨_, _, _, h⟩ := exists_mixedMinmax_attained u i
  exact h σ hσ

/-- **The best pure reply is a best mixed reply**: `bestPureDev u σ i` is the largest payoff `i`
can get by any lottery `τ` against the others' mixtures in `σ`. -/
theorem isGreatest_bestPureDev (u : I → (∀ j, S j) → ℝ) (σ : ∀ i, S i → ℝ) (i : I) :
    IsGreatest ((fun τ => mixedPayoff u (update σ i τ) i) '' lotteries (S i))
      (bestPureDev u σ i) := by
  obtain ⟨t, -, ht⟩ := exists_mem_eq_sup' (univ_nonempty (α := S i))
    fun t : S i => pureDev u σ i t
  refine ⟨⟨degenerate t, degenerate_mem t, ?_⟩, ?_⟩
  · rw [bestPureDev, ht]; rfl
  · rintro _ ⟨τ, hτ, rfl⟩
    simp only
    rw [mixedPayoff_update]
    calc ∑ x, τ x * mixedPayoff u (update σ i (degenerate x)) i
        ≤ ∑ x, τ x * bestPureDev u σ i := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (le_sup' (fun t : S i => pureDev u σ i t) (mem_univ x))
            (hτ.1 x)
      _ = bestPureDev u σ i := by rw [← Finset.sum_mul, hτ.2, one_mul]

/-- The mixed minmax depends only on the player's own payoff function. -/
theorem mixedMinmax_congr {u u' : I → (∀ j, S j) → ℝ} {i : I} (h : u i = u' i) :
    mixedMinmax u i = mixedMinmax u' i := by
  have : ∀ σ, bestPureDev u σ i = bestPureDev u' σ i := fun σ => by
    simp only [bestPureDev, pureDev, mixedPayoff, h]
  simp only [mixedMinmax, this]

omit [∀ i, DecidableEq (S i)] in
/-- The pure minmax depends only on the player's own payoff function. -/
theorem pureMinmax_congr {u u' : I → (∀ j, S j) → ℝ} {i : I} (h : u i = u' i) :
    pureMinmax u i = pureMinmax u' i := by
  have : bestDevPayoff u i = bestDevPayoff u' i := by funext b; simp only [bestDevPayoff, h]
  rw [pureMinmax, pureMinmax, this]

/-- Against a pure profile, the best pure reply is the pure best-deviation payoff. -/
theorem bestPureDev_pureProfile (u : I → (∀ j, S j) → ℝ) (b : ∀ j, S j) (i : I) :
    bestPureDev u (pureProfile b) i = bestDevPayoff u i b := by
  simp only [bestPureDev, bestDevPayoff, pureDev, update_pureProfile, mixedPayoff_pureProfile]

/-- **The mixed minmax is at most the pure minmax.** -/
theorem mixedMinmax_le_pureMinmax (u : I → (∀ j, S j) → ℝ) (i : I) :
    mixedMinmax u i ≤ pureMinmax u i := by
  obtain ⟨b, -, hb⟩ := exists_mem_eq_inf' (univ_nonempty (α := ∀ j, S j)) (bestDevPayoff u i)
  rw [pureMinmax, hb, ← bestPureDev_pureProfile]
  exact mixedMinmax_le_bestPureDev u (pureProfile_isMixed b) i

/-- **Individual rationality**: in a mixed Nash equilibrium of the stage game, every player gets
at least her mixed minmax value. -/
theorem mixedMinmax_le_of_isMixedNash {u : I → (∀ j, S j) → ℝ} {σ : ∀ i, S i → ℝ}
    (h : IsMixedNash u σ) (i : I) : mixedMinmax u i ≤ mixedPayoff u σ i := by
  refine (mixedMinmax_le_bestPureDev u h.1 i).trans (sup'_le _ _ fun t _ => ?_)
  exact (isMixedNash_iff_pure h.1).1 h i t

/-! ### Witness: matching pennies -/

/-- In matching pennies, the matcher's pure deviation payoffs sum to zero against any mixture of
the mismatcher. -/
theorem pennies_pureDev_sum {σ : Bool → Bool → ℝ} (hσ : IsMixedProfile σ) :
    pureDev penniesPayoff σ true true + pureDev penniesPayoff σ true false = 0 := by
  rw [pureDev_eq_sum_update _ (hσ true), pureDev_eq_sum_update _ (hσ true), ← sum_add_distrib]
  refine sum_eq_zero fun s _ => ?_
  rw [← mul_add]
  cases h : s false <;> simp [penniesPayoff, update, h]

/-- **The matcher's mixed minmax in matching pennies is `0`.** -/
theorem pennies_mixedMinmax : mixedMinmax penniesPayoff true = 0 := by
  have hu : IsMixedProfile (S := fun _ : Bool => Bool) fun _ _ => (1 / 2 : ℝ) :=
    fun _ => ⟨fun _ => by norm_num, by simp⟩
  obtain ⟨σ, hσ, hval, hmin⟩ := exists_mixedMinmax_attained (S := fun _ : Bool => Bool)
    penniesPayoff true
  refine le_antisymm ((hmin _ hu).trans ?_) ?_
  · -- against the uniform mixture both pure strategies earn `0`
    have h0 : ∀ t, pureDev penniesPayoff (fun _ _ => (1 / 2 : ℝ)) true t = 0 := by
      intro t
      rw [pureDev_eq_sum_update _ (hu true), sum_bool_arrow_bool]
      cases t <;> simp [penniesPayoff, profileProb, update]
    exact sup'_le _ _ fun t _ => (h0 t).le
  · rw [← hval]
    have hs := pennies_pureDev_sum hσ
    have h1 : pureDev penniesPayoff σ true true ≤ bestPureDev penniesPayoff σ true :=
      le_sup' (fun t : Bool => pureDev penniesPayoff σ true t) (mem_univ true)
    have h2 : pureDev penniesPayoff σ true false ≤ bestPureDev penniesPayoff σ true :=
      le_sup' (fun t : Bool => pureDev penniesPayoff σ true t) (mem_univ false)
    linarith

/-- **The matcher's pure minmax in matching pennies is `1`**: against any pure action she can
match. -/
theorem pennies_pureMinmax : pureMinmax penniesPayoff true = 1 := by
  have hb : ∀ b : Bool → Bool, bestDevPayoff penniesPayoff true b = 1 := by
    intro b
    refine le_antisymm (sup'_le _ _ fun s _ => ?_) ?_
    · unfold penniesPayoff; split_ifs <;> norm_num
    · refine le_trans ?_ (le_sup' (fun s : Bool => penniesPayoff true (update b true s))
        (mem_univ (b false)))
      simp [penniesPayoff, update]
  simp only [pureMinmax, hb]
  exact inf'_const _ _

/-- `pennyStag`: player `true` has the matcher's matching-pennies payoffs; player `false` gets `1`
if both play `true` and `0` otherwise. -/
def pennyStag (i : Bool) (s : Bool → Bool) : ℝ :=
  if i then penniesPayoff true s else if s = fun _ => true then 1 else 0

/-- **A profile that is strictly individually rational only for the mixed minmax**: in
`pennyStag`, both playing `true` gives `(1, 1)`, above both mixed minmax values, while the
matcher's pure minmax is also `1`. So mixed punishments enlarge the set of target payoffs. -/
theorem exists_strictlyIR_mixed_not_pure :
    ∃ (u : Bool → (Bool → Bool) → ℝ) (a : Bool → Bool),
      (∀ i, mixedMinmax u i < u i a) ∧ ¬ ∀ i, pureMinmax u i < u i a := by
  refine ⟨pennyStag, fun _ => true, fun i => ?_, fun h => ?_⟩
  · cases i
    · -- player `false`: player `true` playing `false` holds her to `0`
      have hpm : pureMinmax pennyStag false ≤ 0 := by
        refine (inf'_le _ (mem_univ fun _ => false)).trans (sup'_le _ _ fun x _ => ?_)
        have : update (fun _ : Bool => false) false x ≠ fun _ => true := fun he => by
          have := congrFun he true; simp [update] at this
        simp [pennyStag, this]
      have := mixedMinmax_le_pureMinmax (S := fun _ : Bool => Bool) pennyStag false
      simp only [pennyStag, Bool.false_eq_true, ↓reduceIte]
      linarith
    · rw [mixedMinmax_congr (u' := penniesPayoff) (by funext s; simp [pennyStag]),
        pennies_mixedMinmax]
      simp [pennyStag, penniesPayoff]
  · have := h true
    rw [pureMinmax_congr (u' := penniesPayoff) (by funext s; simp [pennyStag]),
      pennies_pureMinmax] at this
    simp [pennyStag, penniesPayoff] at this

/-- **The mixed minmax can be strictly below the pure minmax** (witness: the matcher in matching
pennies). -/
theorem exists_mixedMinmax_lt_pureMinmax :
    ∃ (u : Bool → (Bool → Bool) → ℝ) (i : Bool), mixedMinmax u i < pureMinmax u i :=
  ⟨penniesPayoff, true, by rw [pennies_mixedMinmax, pennies_pureMinmax]; norm_num⟩

end Econ
