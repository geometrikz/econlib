/-
# Rationalizability in two-player games (MWG §8.C)

MWG §8.C (the two-player equivalence of rationalizability and iterated mixed dominance);
Pearce (1984); Bernheim (1984); Fudenberg–Tirole (1991), §2.3. In a game with (at most) two
players, every belief about "the others" is a belief about one opponent, so correlated and
independent beliefs coincide. With `Games/Pearce` this gives the pure-strategy version of MWG's
two-player equivalence: a strategy is rationalizable iff it survives iterated deletion of
strategies strictly dominated by mixed strategies.

* `margOf` (the marginal of a lottery over profiles on one coordinate), `margOf_mem`,
  `sum_mul_eval_eq` (expectations of functions of one coordinate use only the marginal),
  `margOf_profileProb` (the marginals of a product distribution are its factors).
* `IsCorrBRSet.isBRSet_of_twoPlayers`, `rationalizable_iff_corr_of_twoPlayers`: with at most two
  players, correlated and independent best-response sets coincide.
* `rationalizable_iff_isdMixed_of_twoPlayers` (MWG §8.C, two players, pure strategies): from some
  round on, rationalizable iff surviving; `rationalizable_iff_forall_isdMixed_of_twoPlayers`:
  rationalizable iff surviving every round.
* Witness (`pearceGame`): the two-player version of the `pearceU` example (player `false`
  chooses `A`, `B` or `C`; player `true`, who is indifferent, picks the state). `C` is not
  rationalizable (`pearceGame_C_not_rationalizable`, through the main theorem: it does not
  survive one round of mixed dominance), while `A` is (`pearceGame_A_rationalizable`).

"At most two players" is the hypothesis `AtMostTwoPlayers I`: any two players other than `i` are
equal. Mixed dominators are restricted to surviving strategies (`StrictlyDominatedMixed`), which
gives the same surviving sets as unrestricted dominators in finite games (standard; not
formalized). For three or more
players, independent rationalizability can be strictly smaller (`Games/RationalizableThreePlayer`).
-/
module

public import EconLean.Games.Pearce
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Econ

open Finset Function

variable {I : Type*} [Fintype I] [DecidableEq I] {S : I → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- **At most two players**: any two opponents of a player are equal (true for one player or
none as well). -/
def AtMostTwoPlayers (I : Type*) : Prop := ∀ i j k : I, j ≠ i → k ≠ i → j = k

theorem atMostTwoPlayers_bool : AtMostTwoPlayers Bool := by
  intro i j k hj hk
  cases i <;> cases j <;> cases k <;> simp_all

/-- The marginal on coordinate `j` of a lottery `μ` over profiles. -/
def margOf (μ : (∀ k, S k) → ℝ) (j : I) (y : S j) : ℝ :=
  ∑ s, if s j = y then μ s else 0

/-- Expectations of a function of the `j`-th coordinate only use the `j`-th marginal. -/
theorem sum_mul_eval_eq (μ : (∀ k, S k) → ℝ) (j : I) (h : S j → ℝ) :
    ∑ s, μ s * h (s j) = ∑ y, margOf μ j y * h y := by
  simp only [margOf, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem margOf_mem {μ : (∀ k, S k) → ℝ} (hμ : μ ∈ lotteries (∀ k, S k)) (j : I) :
    margOf μ j ∈ lotteries (S j) := by
  refine ⟨fun y => Finset.sum_nonneg fun s _ => ?_, ?_⟩
  · split_ifs
    · exact hμ.1 s
    · exact le_rfl
  · have := sum_mul_eval_eq μ j (fun _ => 1)
    simp only [mul_one] at this
    rw [← this, hμ.2]

theorem exists_of_margOf_pos {μ : (∀ k, S k) → ℝ} {j : I} {y : S j}
    (h : 0 < margOf μ j y) : ∃ s, s j = y ∧ 0 < μ s := by
  by_contra hne
  push Not at hne
  have : margOf μ j y ≤ 0 := Finset.sum_nonpos fun s _ => by
    split_ifs with hs
    · exact hne s hs
    · exact le_rfl
  linarith

/-- The marginals of a product distribution are its factors. -/
theorem margOf_profileProb {σ : ∀ i, S i → ℝ} (hσ : IsMixedProfile σ) (j : I) (y : S j) :
    margOf (profileProb σ) j y = σ j y := by
  simp only [margOf, profileProb_slice σ j y]
  rw [← Finset.mul_sum, sum_profileProb (fun k => ?_), mul_one]
  by_cases hk : k = j
  · subst hk; simpa using degenerate_mem y
  · simpa [update_of_ne hk] using hσ k

/-- With at most two players, any function `g` of the profile `update s i t` depends on `s` only
through the opponent's coordinate, so it has the same expectation under any two beliefs with
the same opponent marginals. -/
theorem sum_eq_of_twoPlayers (hI : AtMostTwoPlayers I) {i : I} {μ ν : (∀ k, S k) → ℝ}
    (hμ : μ ∈ lotteries (∀ k, S k)) (hν : ν ∈ lotteries (∀ k, S k))
    (hm : ∀ j, j ≠ i → margOf μ j = margOf ν j) (t : S i) (g : (∀ k, S k) → ℝ) :
    ∑ s, μ s * g (update s i t) = ∑ s, ν s * g (update s i t) := by
  obtain ⟨s0, -⟩ := exists_pos_of_lottery hμ
  by_cases hj : ∃ j, j ≠ i
  · obtain ⟨j, hji⟩ := hj
    have key : ∀ s, update s i t = update (update s0 j (s j)) i t := fun s => by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · have hkj : k = j := hI i k j hk hji
        subst hkj
        simp [update_of_ne hk]
    have e : ∀ ρ : (∀ k, S k) → ℝ, ∑ s, ρ s * g (update s i t) =
        ∑ s, ρ s * (fun y => g (update (update s0 j y) i t)) (s j) := fun ρ =>
      Finset.sum_congr rfl fun s _ => by rw [key s]
    rw [e μ, e ν, sum_mul_eval_eq μ j (fun y => g (update (update s0 j y) i t)),
      sum_mul_eval_eq ν j (fun y => g (update (update s0 j y) i t)), hm j hji]
  · push Not at hj
    have key : ∀ s, update s i t = update s0 i t := fun s => by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · exact absurd (hj k) hk
    have e : ∀ ρ : (∀ k, S k) → ℝ, ∑ s, ρ s * g (update s i t) =
        ∑ s, ρ s * g (update s0 i t) := fun ρ => Finset.sum_congr rfl fun s _ => by rw [key s]
    rw [e μ, e ν, ← Finset.sum_mul, ← Finset.sum_mul, hμ.2, hν.2]

/-- **With at most two players, correlated best-response sets are independent ones.** -/
theorem IsCorrBRSet.isBRSet_of_twoPlayers (hI : AtMostTwoPlayers I) {u : I → (∀ j, S j) → ℝ}
    {R : ∀ j, Set (S j)} (hR : IsCorrBRSet u R) : IsBRSet u R := by
  intro i t ht
  obtain ⟨μ, hμ, hsupp, hbr⟩ := hR i t ht
  set σ : ∀ k, S k → ℝ := fun k => margOf μ k
  have hσ : IsMixedProfile σ := fun k => margOf_mem hμ k
  have hP : profileProb σ ∈ lotteries (∀ k, S k) :=
    ⟨profileProb_nonneg hσ, sum_profileProb hσ⟩
  have hdev : ∀ t', pureDev u σ i t' = corrDev u μ i t' := fun t' => by
    rw [pureDev_eq_sum_update u (hσ i)]
    exact sum_eq_of_twoPlayers hI hP hμ (fun j _ => funext (margOf_profileProb hσ j)) t' (u i)
  refine ⟨σ, hσ, fun j hj x hx => ?_, fun t' => by rw [hdev, hdev]; exact hbr t'⟩
  obtain ⟨s, rfl, hs⟩ := exists_of_margOf_pos hx
  exact hsupp s hs j hj

/-- With at most two players, rationalizability does not depend on whether beliefs may be
correlated. -/
theorem rationalizable_iff_corr_of_twoPlayers (hI : AtMostTwoPlayers I) {u : I → (∀ j, S j) → ℝ}
    {i : I} {t : S i} : Rationalizable u i t ↔ CorrRationalizable u i t :=
  ⟨Rationalizable.corrRationalizable, fun ⟨R, hR, ht⟩ => ⟨R, hR.isBRSet_of_twoPlayers hI, ht⟩⟩

/-- **Rationalizability = iterated mixed dominance with two players** (MWG §8.C, pure-strategy
version): in a finite game with at most two players, from some round `N` on, a
strategy is rationalizable iff it survives `N` rounds of iterated deletion of strategies
strictly dominated by mixed strategies. -/
theorem rationalizable_iff_isdMixed_of_twoPlayers [∀ i, Nonempty (S i)] (hI : AtMostTwoPlayers I)
    (u : I → (∀ j, S j) → ℝ) :
    ∃ N, ∀ n, N ≤ n → ∀ i (t : S i), Rationalizable u i t ↔ t ∈ isdMixed u n i := by
  obtain ⟨N, hN⟩ := corrRationalizable_iff_isdMixed u
  exact ⟨N, fun n hn i t => (rationalizable_iff_corr_of_twoPlayers hI).trans (hN n hn i t)⟩

/-- With at most two players, rationalizable iff surviving every round of iterated mixed
dominance. -/
theorem rationalizable_iff_forall_isdMixed_of_twoPlayers [∀ i, Nonempty (S i)]
    (hI : AtMostTwoPlayers I) (u : I → (∀ j, S j) → ℝ) (i : I) (t : S i) :
    Rationalizable u i t ↔ ∀ n, t ∈ isdMixed u n i :=
  (rationalizable_iff_corr_of_twoPlayers hI).trans (corrRationalizable_iff_forall u i t)

/-! ### Witness -/

/-- The two-player version of `pearceU`: player `false` gets `pearceU x c`, where the state `c`
is whether player `true` plays `0`; player `true` always gets `0`. -/
noncomputable def pearceGame (i : Bool) (s : Bool → Fin 3) : ℝ :=
  if i then 0 else pearceU (s false) (decide (s true = 0))

/-- `C` (strategy `2`) is not rationalizable: by the two-player equivalence it suffices that
`½A + ½B` deletes it in the first round. -/
theorem pearceGame_C_not_rationalizable :
    ¬ Rationalizable (S := fun _ : Bool => Fin 3) pearceGame false 2 := by
  rw [rationalizable_iff_forall_isdMixed_of_twoPlayers atMostTwoPlayers_bool]
  intro h
  refine (h 1).2 ⟨![1/2, 1/2, 0], ⟨fun x => by fin_cases x <;> norm_num, by
    simp [Fin.sum_univ_succ]; norm_num⟩, fun x _ => trivial, fun s _ => ?_⟩
  simp only [pearceGame, Bool.false_eq_true, ↓reduceIte, update_self,
    update_of_ne (show true ≠ false by decide)]
  generalize s true = y
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  by_cases hy : y = 0 <;> simp [hy, pearceU] <;> norm_num

/-- `A` (strategy `0`) is rationalizable: it is played in a pure Nash equilibrium. -/
theorem pearceGame_A_rationalizable :
    Rationalizable (S := fun _ : Bool => Fin 3) pearceGame false 0 := by
  set s : Bool → Fin 3 := fun b => if b then 1 else 0
  have hs : IsNash (S := fun _ : Bool => Fin 3) pearceGame s := by
    intro i t
    cases i
    · simp only [pearceGame, s, Bool.false_eq_true, ↓reduceIte, update_self,
        update_of_ne (show true ≠ false by decide)]
      fin_cases t <;> simp [pearceU]
    · simp [pearceGame]
  exact rationalizable_of_isMixedNash ((isMixedNash_pureProfile_iff _ s).2 hs)
    (i := false) (by simp [pureProfile, degenerate, s])

end Econ
