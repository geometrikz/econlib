/-
# Pearce's lemma and correlated rationalizability

Pearce (1984), *Rationalizable Strategic Behavior and the Problem of Perfection*,
Econometrica (the never-best-response lemma and the equivalence with iterated dominance);
Brandenburger and Dekel (1987) (correlated beliefs); Fudenberg–Tirole (1991), §2.1–2.3;
Osborne–Rubinstein (1994), Lemma 60.1 and Prop. 61.2.

* `pearce_lemma` (matrix form, via the minimax theorem `exists_saddle`): a choice is a best
  response to some belief iff it is not strictly dominated by a mixed strategy; relativized to a
  set `D` of alternatives and a set `K` of states. At the level of games only the "best response
  ⇒ undominated" direction is stated separately (`not_strictlyDominatedMixed_of_corrBR`); the
  converse is applied inside the proof of `corrRationalizable_iff_isdMixed`.
* `CorrRationalizable` (best-response sets with **correlated** beliefs: a belief of `i` is any
  lottery over profiles whose other coordinates lie in the set) and
  `Rationalizable.corrRationalizable`: MWG's independent-belief rationalizable strategies are
  correlated-rationalizable.
* `IsCorrBRSet.subset_isdMixed`: correlated-rationalizable strategies survive iterated deletion
  of strategies strictly dominated by mixed strategies.
* `isdMixed_nonempty`, `exists_isdMixed_stable`: the surviving sets never become empty and
  stabilize after finitely many rounds.
* Witness (`pearceU`): the textbook game where `C` (payoff `1` in both states) is never a best
  response although no pure strategy dominates it; `½A + ½B` does.
* `corrRationalizable_iff_isdMixed` (**Pearce 1984**): in a finite game, from some round `N` on,
  a strategy is correlated-rationalizable iff it survives `N` rounds of iterated deletion of
  strategies strictly dominated by mixed strategies; equivalently (`corrRationalizable_iff_forall`)
  iff it survives every round.

With independent beliefs the equivalence can fail with three players
(`Games/RationalizableThreePlayer`); in games with at most two players the two notions coincide
(`Games/RationalizableTwoPlayer`).
-/
module

public import EconLean.Games.ZeroSum
public import EconLean.Games.Rationalizability
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Econ

open Finset Function

section Matrix

variable {T Ω : Type*} [Fintype T] [Fintype Ω] [DecidableEq T]

/-- Extend a function on a finset (as a subtype) by zero. -/
noncomputable def extendZero (D : Finset T) (f : D → ℝ) : T → ℝ :=
  fun x => if h : x ∈ D then f ⟨x, h⟩ else 0

lemma sum_extendZero_mul (D : Finset T) (f : D → ℝ) (g : T → ℝ) :
    ∑ x, extendZero D f x * g x = ∑ x : D, f x * g x := by
  classical
  rw [← Finset.sum_subset (subset_univ D) (fun x _ hx => by simp [extendZero, hx])]
  rw [← Finset.sum_coe_sort D]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [extendZero, x.2]

lemma extendZero_mem (D : Finset T) {f : D → ℝ} (hf : f ∈ lotteries D) :
    extendZero D f ∈ lotteries T := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold extendZero; split_ifs
    · exact hf.1 _
    · exact le_rfl
  · have := sum_extendZero_mul D f (fun _ => 1)
    simp only [mul_one] at this
    rw [this, hf.2]

omit [Fintype T] in
lemma extendZero_supp (D : Finset T) (f : D → ℝ) {x : T} (hx : 0 < extendZero D f x) :
    x ∈ D := by
  unfold extendZero at hx
  split_ifs at hx with h
  · exact h
  · exact absurd hx (lt_irrefl 0)

lemma matrixPayoff_degen_col {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : m → n → ℝ) (x : m → ℝ) (c : n) :
    matrixPayoff A x (degenerate c) = ∑ i, x i * A i c := by
  simp [matrixPayoff, degenerate]

lemma matrixPayoff_degen_row {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : m → n → ℝ) (y : n → ℝ) (r : m) :
    matrixPayoff A (degenerate r) y = ∑ j, A r j * y j := by
  simp [matrixPayoff, degenerate]


lemma exists_pos_of_lottery {X : Type*} [Fintype X] {μ : X → ℝ} (hμ : μ ∈ lotteries X) :
    ∃ c, 0 < μ c := by
  by_contra h
  push Not at h
  have : ∑ c, μ c ≤ 0 := Finset.sum_nonpos fun c _ => h c
  linarith [hμ.2]

/-- **Pearce's lemma** (Pearce 1984; Osborne–Rubinstein Lemma 60.1; matrix form). A choice `t`
with payoffs `U x c` in state `c` is a best response, among the alternatives `D`, to some belief `μ`
concentrated on the states `K` iff no lottery over `D` strictly beats `t` in every state of `K`.
The proof applies the minimax theorem to the matrix game `U x c − U t c` on `D × K`. -/
theorem pearce_lemma [DecidableEq Ω] (U : T → Ω → ℝ) (t : T) (D : Finset T) (K : Finset Ω)
    (hK : K.Nonempty) :
    (∃ μ ∈ lotteries Ω, (∀ c, 0 < μ c → c ∈ K) ∧
        ∀ x ∈ D, ∑ c, μ c * U x c ≤ ∑ c, μ c * U t c) ↔
      ¬ ∃ τ ∈ lotteries T, (∀ x, 0 < τ x → x ∈ D) ∧
        ∀ c ∈ K, U t c < ∑ x, τ x * U x c := by
  constructor
  · rintro ⟨μ, hμ, hμK, hbr⟩ ⟨τ, hτ, hτD, hdom⟩
    obtain ⟨c0, hc0⟩ := exists_pos_of_lottery hμ
    have h1 : ∑ c, μ c * U t c < ∑ c, μ c * ∑ x, τ x * U x c := by
      refine Finset.sum_lt_sum (fun c _ => ?_) ⟨c0, mem_univ _, ?_⟩
      · rcases (hμ.1 c).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul, zero_mul]
        · exact (mul_lt_mul_of_pos_left (hdom c (hμK c h0)) h0).le
      · exact mul_lt_mul_of_pos_left (hdom c0 (hμK c0 hc0)) hc0
    have h2 : ∑ c, μ c * ∑ x, τ x * U x c = ∑ x, τ x * ∑ c, μ c * U x c := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h3 : ∑ x, τ x * ∑ c, μ c * U x c ≤ ∑ x, τ x * ∑ c, μ c * U t c := by
      refine Finset.sum_le_sum fun x _ => ?_
      rcases (hτ.1 x).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hbr x (hτD x h0)) h0.le
    rw [← Finset.sum_mul, hτ.2, one_mul] at h3
    linarith
  · intro hnd
    obtain ⟨c0, hc0⟩ := hK
    rcases D.eq_empty_or_nonempty with hD | hD
    · refine ⟨degenerate c0, degenerate_mem c0, fun c hc => ?_, fun x hx => by simp [hD] at hx⟩
      unfold degenerate at hc
      split_ifs at hc with h
      · exact h ▸ hc0
      · exact absurd hc (lt_irrefl 0)
    have : Nonempty D := hD.to_subtype
    have : Nonempty K := ⟨⟨c0, hc0⟩⟩
    set A : D → K → ℝ := fun x c => U x c - U t c
    obtain ⟨xs, ys, hxs, hys, hsad⟩ := exists_saddle A
    by_cases hv : 0 < matrixPayoff A xs ys
    · refine absurd ⟨extendZero D xs, extendZero_mem D hxs, fun x hx => extendZero_supp D xs hx,
        fun c hc => ?_⟩ hnd
      have := (hsad xs hxs (degenerate ⟨c, hc⟩) (degenerate_mem _)).2
      rw [matrixPayoff_degen_col] at this
      have hsum : ∑ x, extendZero D xs x * U x c = ∑ x : D, xs x * U x c :=
        sum_extendZero_mul D xs (fun x => U x c)
      have hxs1 : ∑ x : D, xs x * U t c = U t c := by rw [← Finset.sum_mul, hxs.2, one_mul]
      have : ∑ x : D, xs x * A x ⟨c, hc⟩ = ∑ x : D, xs x * U x c - ∑ x : D, xs x * U t c := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by simp only [A]; ring
      linarith
    · push Not at hv
      refine ⟨extendZero K ys, extendZero_mem K hys, fun c hc => extendZero_supp K ys hc,
        fun x hx => ?_⟩
      have := (hsad (degenerate ⟨x, hx⟩) (degenerate_mem _) ys hys).1
      rw [matrixPayoff_degen_row] at this
      rw [sum_extendZero_mul K ys (U x), sum_extendZero_mul K ys (U t)]
      have : ∑ c : K, A ⟨x, hx⟩ c * ys c =
          ∑ c : K, ys c * U x c - ∑ c : K, ys c * U t c := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by simp only [A]; ring
      linarith

/-- Payoffs `A = (3, 0)`, `B = (0, 3)`, `C = (1, 1)` in states `false`, `true`. -/
noncomputable def pearceU : Fin 3 → Bool → ℝ :=
  ![fun c => if c then 0 else 3, fun c => if c then 3 else 0, fun _ => 1]

/-- `C` is a best response to no belief (the support condition `c ∈ univ` is kept to match
the form of `pearce_lemma`)... -/
theorem pearceU_never_best :
    ¬ ∃ μ ∈ lotteries Bool, (∀ c, 0 < μ c → c ∈ (univ : Finset Bool)) ∧
      ∀ x ∈ (univ : Finset (Fin 3)), ∑ c, μ c * pearceU x c ≤ ∑ c, μ c * pearceU 2 c := by
  rw [pearce_lemma pearceU 2 univ univ univ_nonempty, not_not]
  refine ⟨![1/2, 1/2, 0], ⟨fun x => by fin_cases x <;> norm_num, by
    simp [Fin.sum_univ_succ]; norm_num⟩, fun x _ => mem_univ x, fun c _ => ?_⟩
  cases c <;> simp [Fin.sum_univ_succ, pearceU] <;> norm_num

/-- ... it is strictly dominated by the mixed strategy `½A + ½B`... -/
theorem pearceU_mixed_dominated (c : Bool) :
    pearceU 2 c < 1 / 2 * pearceU 0 c + 1 / 2 * pearceU 1 c := by
  cases c <;> norm_num [pearceU]

/-- ... yet no pure strategy (including `C` itself) strictly dominates it. -/
theorem pearceU_not_pure_dominated : ∀ x : Fin 3, ∃ c, pearceU x c ≤ pearceU 2 c := by
  intro x
  fin_cases x
  · exact ⟨true, by simp [pearceU]⟩
  · exact ⟨false, by simp [pearceU]⟩
  · exact ⟨true, le_rfl⟩

end Matrix

section Game

variable {I : Type*} [Fintype I] [DecidableEq I] {S : I → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- Expected payoff of `i` from `t` against a correlated belief `μ` over profiles (the `i`-th
coordinate of a profile is ignored). -/
def corrDev (u : I → (∀ j, S j) → ℝ) (μ : (∀ j, S j) → ℝ) (i : I) (t : S i) : ℝ :=
  ∑ s, μ s * u i (update s i t)

/-- A **best-response set with correlated beliefs**: each `t ∈ R i` is a best response to some
lottery over profiles whose coordinates other than `i` lie in `R`. -/
def IsCorrBRSet (u : I → (∀ j, S j) → ℝ) (R : ∀ j, Set (S j)) : Prop :=
  ∀ i, ∀ t ∈ R i, ∃ μ ∈ lotteries (∀ j, S j), (∀ s, 0 < μ s → ∀ j, j ≠ i → s j ∈ R j) ∧
    ∀ t', corrDev u μ i t' ≤ corrDev u μ i t

/-- **Correlated rationalizability** (Pearce 1984; Brandenburger–Dekel 1987). -/
def CorrRationalizable (u : I → (∀ j, S j) → ℝ) (i : I) (t : S i) : Prop :=
  ∃ R, IsCorrBRSet u R ∧ t ∈ R i

/-- Independent beliefs are a special case of correlated ones. -/
theorem IsBRSet.isCorrBRSet {u : I → (∀ j, S j) → ℝ} {R : ∀ j, Set (S j)} (hR : IsBRSet u R) :
    IsCorrBRSet u R := by
  intro i t ht
  obtain ⟨σ, hσ, hsupp, hbr⟩ := hR i t ht
  refine ⟨profileProb σ, ⟨profileProb_nonneg hσ, sum_profileProb hσ⟩,
    fun s hs j hj => hsupp j hj _ (mem_of_profileProb_pos hs hσ j), fun t' => ?_⟩
  have h := hbr t'
  rw [pureDev_eq_sum_update u (hσ i), pureDev_eq_sum_update u (hσ i)] at h
  exact h

theorem Rationalizable.corrRationalizable {u : I → (∀ j, S j) → ℝ} {i : I} {t : S i}
    (h : Rationalizable u i t) : CorrRationalizable u i t :=
  let ⟨R, hR, ht⟩ := h
  ⟨R, hR.isCorrBRSet, ht⟩

omit [∀ i, DecidableEq (S i)] in
/-- Averaging a strict dominance over a belief concentrated on surviving profiles. -/
lemma corrDev_lt_of_dominated {u : I → (∀ j, S j) → ℝ} {R : ∀ j, Set (S j)} {i : I}
    {t : S i} {μ : (∀ j, S j) → ℝ} (hμ : μ ∈ lotteries (∀ j, S j))
    (hsupp : ∀ s, 0 < μ s → ∀ j, j ≠ i → s j ∈ R j) (ht : t ∈ R i)
    {τ : S i → ℝ} (hτ : τ ∈ lotteries (S i))
    (hdom : ∀ s : ∀ j, S j, (∀ j, s j ∈ R j) → u i (update s i t) < ∑ x, τ x * u i (update s i x)) :
    corrDev u μ i t < ∑ x, τ x * corrDev u μ i x := by
  have key : ∀ s, 0 < μ s → u i (update s i t) < ∑ x, τ x * u i (update s i x) := by
    intro s hs
    have := hdom (update s i t) fun j => by
      by_cases hj : j = i
      · subst hj; simpa using ht
      · rw [update_of_ne hj]; exact hsupp s hs j hj
    simpa using this
  obtain ⟨s0, hs0⟩ := exists_pos_of_lottery hμ
  have h1 : corrDev u μ i t < ∑ s, μ s * ∑ x, τ x * u i (update s i x) := by
    refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s0, mem_univ _, ?_⟩
    · rcases (hμ.1 s).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul]
      · exact (mul_lt_mul_of_pos_left (key s h0) h0).le
    · exact mul_lt_mul_of_pos_left (key s0 hs0) hs0
  have h2 : ∑ s, μ s * ∑ x, τ x * u i (update s i x) = ∑ x, τ x * corrDev u μ i x := by
    simp only [corrDev, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  linarith

omit [∀ i, DecidableEq (S i)] in
/-- A best response (over all of `S i`) to a belief concentrated on `R` is not strictly
dominated by a mixed strategy relative to `R`. -/
lemma not_strictlyDominatedMixed_of_corrBR {u : I → (∀ j, S j) → ℝ} {R : ∀ j, Set (S j)}
    {i : I} {b : S i} {μ : (∀ j, S j) → ℝ} (hμ : μ ∈ lotteries (∀ j, S j))
    (hsupp : ∀ s, 0 < μ s → ∀ j, j ≠ i → s j ∈ R j) (hb : b ∈ R i)
    (hbr : ∀ t', corrDev u μ i t' ≤ corrDev u μ i b) : ¬ StrictlyDominatedMixed u R i b := by
  rintro ⟨τ, hτ, -, hdom⟩
  have h := corrDev_lt_of_dominated hμ hsupp hb hτ hdom
  have hle : ∑ x, τ x * corrDev u μ i x ≤ ∑ x, τ x * corrDev u μ i b :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hbr x) (hτ.1 x)
  rw [← Finset.sum_mul, hτ.2, one_mul] at hle
  linarith

omit [∀ i, DecidableEq (S i)] in
/-- **Correlated-rationalizable strategies survive iterated mixed dominance.** -/
theorem IsCorrBRSet.subset_isdMixed {u : I → (∀ j, S j) → ℝ} {R : ∀ j, Set (S j)}
    (hR : IsCorrBRSet u R) : ∀ n i, R i ⊆ isdMixed u n i := by
  intro n
  induction n with
  | zero => intro i t _; trivial
  | succ n ih =>
    intro i t ht
    obtain ⟨μ, hμ, hsupp, hbr⟩ := hR i t ht
    exact ⟨ih i ht, not_strictlyDominatedMixed_of_corrBR hμ
      (fun s hs j hj => ih j (hsupp s hs j hj)) (ih i ht) hbr⟩

omit [∀ i, DecidableEq (S i)] in
/-- A best response to a belief concentrated on profiles surviving `n` rounds survives `n + 1`
rounds. -/
lemma corrBR_mem_isdMixed {u : I → (∀ j, S j) → ℝ} {i : I} {b : S i} {μ : (∀ j, S j) → ℝ}
    (hμ : μ ∈ lotteries (∀ j, S j)) {n : ℕ}
    (hsupp : ∀ s, 0 < μ s → ∀ j, s j ∈ isdMixed u n j)
    (hbr : ∀ t', corrDev u μ i t' ≤ corrDev u μ i b) : b ∈ isdMixed u (n + 1) i := by
  have hanti : Antitone (isdMixed u) := antitone_nat_of_succ_le fun n i x hx => hx.1
  have anti : ∀ m ≤ n, ∀ j, isdMixed u n j ⊆ isdMixed u m j := fun m hm j => hanti hm j
  have key : ∀ m ≤ n, b ∈ isdMixed u (m + 1) i := by
    intro m
    induction m with
    | zero =>
      intro hm
      exact ⟨trivial, not_strictlyDominatedMixed_of_corrBR hμ (fun _ _ _ _ => trivial) trivial
        hbr⟩
    | succ m ih =>
      intro hm
      exact ⟨ih (by omega), not_strictlyDominatedMixed_of_corrBR hμ
        (fun s hs j _ => anti (m + 1) hm j (hsupp s hs j)) (ih (by omega)) hbr⟩
  exact key n le_rfl

omit [∀ i, DecidableEq (S i)] in
lemma exists_corrBR (u : I → (∀ j, S j) → ℝ) (μ : (∀ j, S j) → ℝ) (i : I) [Nonempty (S i)] :
    ∃ b, ∀ t', corrDev u μ i t' ≤ corrDev u μ i b := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image univ (corrDev u μ i) univ_nonempty
  exact ⟨b, fun t' => hb t' (mem_univ _)⟩

/-- The surviving sets never become empty. -/
theorem isdMixed_nonempty [∀ i, Nonempty (S i)] (u : I → (∀ j, S j) → ℝ) :
    ∀ n i, (isdMixed u n i).Nonempty := by
  intro n
  induction n with
  | zero => exact fun i => Set.univ_nonempty
  | succ n ih =>
    intro i
    choose s hs using ih
    obtain ⟨b, hb⟩ := exists_corrBR u (degenerate s) i
    refine ⟨b, corrBR_mem_isdMixed (degenerate_mem s) (fun s' hs' j => ?_) hb⟩
    unfold degenerate at hs'
    split_ifs at hs' with h
    · exact h ▸ hs j
    · exact absurd hs' (lt_irrefl 0)

omit [∀ i, DecidableEq (S i)] in
/-- Iterated mixed dominance stabilizes after finitely many rounds. -/
theorem exists_isdMixed_stable (u : I → (∀ j, S j) → ℝ) :
    ∃ N, ∀ n, N ≤ n → isdMixed u n = isdMixed u N := by
  have hanti : Antitone (isdMixed u) := antitone_nat_of_succ_le fun n i x hx => hx.1
  obtain ⟨m, n, he, hmn⟩ := by
    have := not_injective_infinite_finite (isdMixed u)
    simpa only [Injective, not_forall, exists_prop] using this
  wlog h : m < n generalizing m n
  · exact this n m he.symm (Ne.symm hmn) (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hmn))
  have hstep : isdMixed u (m + 1) = isdMixed u m :=
    le_antisymm (hanti (Nat.le_succ m)) (he ▸ hanti (show m + 1 ≤ n by omega))
  refine ⟨m, fun k hk => ?_⟩
  induction hk with
  | refl => rfl
  | step _ ih =>
    rename_i k _
    show (fun i => {t | t ∈ isdMixed u k i ∧ ¬ StrictlyDominatedMixed u (isdMixed u k) i t}) = _
    rw [ih]
    exact hstep

/-- **Pearce (1984)**: in a finite game, from some round `N` on, a strategy is
rationalizable with correlated beliefs iff it survives iterated deletion of strategies strictly
dominated by mixed strategies. -/
theorem corrRationalizable_iff_isdMixed [∀ i, Nonempty (S i)] (u : I → (∀ j, S j) → ℝ) :
    ∃ N, ∀ n, N ≤ n → ∀ i (t : S i), CorrRationalizable u i t ↔ t ∈ isdMixed u n i := by
  classical
  obtain ⟨N, hN⟩ := exists_isdMixed_stable u
  set R := isdMixed u N
  have hR : IsCorrBRSet u R := by
    intro i t ht
    have ht' : t ∈ isdMixed u (N + 1) i := by rw [hN (N + 1) (Nat.le_succ N)]; exact ht
    -- `t` is not dominated relative to `R`, so by Pearce's lemma it is a best response among
    -- `R i` to a belief on `R`
    set K : Finset (∀ j, S j) := univ.filter fun s => ∀ j, s j ∈ R j
    have hK : K.Nonempty := by
      choose s hs using isdMixed_nonempty u N
      exact ⟨s, mem_filter.2 ⟨mem_univ _, hs⟩⟩
    have hp := (pearce_lemma (fun x s => u i (update s i x)) t (R i).toFinset K hK).2
      (fun ⟨τ, hτ, hτD, hdom⟩ => ht'.2 ⟨τ, hτ, fun x hx => by simpa using hτD x hx,
        fun s hs => hdom s (mem_filter.2 ⟨mem_univ _, hs⟩)⟩)
    obtain ⟨μ, hμ, hμK, hbrD⟩ := hp
    have hsupp : ∀ s, 0 < μ s → ∀ j, s j ∈ R j := fun s hs => (mem_filter.1 (hμK s hs)).2
    obtain ⟨b, hb⟩ := exists_corrBR u μ i
    have hbR : b ∈ R i := by
      rw [← hN (N + 1) (Nat.le_succ N)]
      exact corrBR_mem_isdMixed hμ hsupp hb
    refine ⟨μ, hμ, fun s hs j _ => hsupp s hs j, fun t' => (hb t').trans ?_⟩
    exact hbrD b (Set.mem_toFinset.2 hbR)
  refine ⟨N, fun n hn i t => ⟨fun ⟨R', hR', ht⟩ => hR'.subset_isdMixed n i ht, fun ht => ?_⟩⟩
  rw [hN n hn] at ht
  exact ⟨R, hR, ht⟩

/-- Correlated rationalizability is survival of every round of iterated mixed dominance. -/
theorem corrRationalizable_iff_forall [∀ i, Nonempty (S i)] (u : I → (∀ j, S j) → ℝ) (i : I)
    (t : S i) : CorrRationalizable u i t ↔ ∀ n, t ∈ isdMixed u n i := by
  obtain ⟨N, hN⟩ := corrRationalizable_iff_isdMixed u
  exact ⟨fun ⟨R, hR, ht⟩ n => hR.subset_isdMixed n i ht,
    fun h => (hN N le_rfl i t).2 (h N)⟩

end Game

end Econ
