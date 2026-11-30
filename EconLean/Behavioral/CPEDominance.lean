/-
# CPE and first-order stochastic dominance for finite money lotteries

Reference. B. Kőszegi and M. Rabin (2007), "Reference-Dependent Risk
Attitudes", *AER* 97(4) (choice-acclimating personal equilibrium, CPE);
Y. Masatlioglu and C. Raymond (2016), "A Behavioral Analysis of Stochastic
Reference Dependence", *AER* 106(9), on the sharp `η(λ − 1) ≤ 1` threshold
for FOSD (cited descriptively; result numbers not checked).

This completes the dominance step left open in `CPEGeneral.lean`: there,
outcomes were raised state by state with fixed probabilities; here two
arbitrary finite money lotteries (on possibly different index types) are
compared by first-order stochastic dominance.

**Setting.** A lottery is a probability vector `p` on a finite type `ι` with
money outcomes `x : ι → ℝ`. Its survival function is
`survival x p t = P(X > t) = Σᵢ pᵢ 𝟙[t < xᵢ]`. The lottery `(y, q)`
first-order stochastically dominates `(x, p)` iff
`survival x p t ≤ survival y q t` for every `t` (equivalently, CDFs ordered
the other way). Write `k = η(λ − 1)`.

**Results.**
* `cpeU_eq_integral` (layer-cake form): if all outcomes lie in `[a, b]`,
  `U(F | F) = a + ∫ₐᵇ G(S(t)) dt` with `S = survival x p` and
  `G(s) = s − k s(1 − s)`. (Only `Σ p = 1` is used here, not `p ≥ 0`.)
* `cpeU_fosd` (**CPE weakly respects FOSD when `0 ≤ k ≤ 1`**): with `η ≥ 0`,
  `λ ≥ 1` and `η(λ − 1) ≤ 1`, a (weakly) dominating lottery has weakly higher
  CPE value; the two lotteries may live on different finite index types. The reason: `G` is increasing on `[0, 1]` exactly when `k ≤ 1`.
* `cpeU_fosd_iff`: with `η ≥ 0` and `λ ≥ 1`, CPE respects FOSD for all finite
  money lotteries (here: pairs on a common `Fin n`, which loses no generality
  since any two finite lotteries can be padded with zero-probability outcomes
  to a common `Fin n`) iff `η(λ − 1) ≤ 1`; the converse uses the two-outcome
  counterexample of `CPEGeneral.lean`.
-/
module

public import EconLean.Behavioral.CPEGeneral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace Econ

namespace ReferenceDependence

open Finset MeasureTheory

/-- `𝟙[t < c]`. -/
noncomputable def ind (c t : ℝ) : ℝ := if t < c then 1 else 0

/-- Survival function `P(X > t)` of the lottery with outcomes `x` and
probabilities `p`. -/
noncomputable def survival {ι : Type*} [Fintype ι] (x p : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, p i * ind (x i) t

/-- The integrand of the layer-cake form: `G(s) = s − k s(1 − s)`. -/
def layerG (k s : ℝ) : ℝ := s - k * s * (1 - s)

theorem ind_nonneg (c t : ℝ) : 0 ≤ ind c t := by unfold ind; split_ifs <;> norm_num

theorem ind_le_one (c t : ℝ) : ind c t ≤ 1 := by unfold ind; split_ifs <;> norm_num

theorem ind_antitone (c : ℝ) : Antitone (ind c) := fun t t' h => by
  unfold ind
  split_ifs with h1 h2 <;> first | exact absurd (lt_of_le_of_lt h h1) h2 | norm_num

theorem ind_mono_left {c c' : ℝ} (h : c ≤ c') (t : ℝ) : ind c t ≤ ind c' t := by
  unfold ind
  split_ifs with h1 h2 <;> first | exact absurd (lt_of_lt_of_le h1 h) h2 | norm_num

theorem ind_mul (c d t : ℝ) : ind c t * ind d t = ind (min c d) t := by
  unfold ind
  by_cases hc : t < c <;> by_cases hd : t < d <;> simp [hc, hd, lt_min_iff]

theorem integral_ind {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    ∫ t in a..b, ind c t = c - a := by
  have hI : ∀ u v : ℝ, IntervalIntegrable (ind c) volume u v :=
    fun u v => (ind_antitone c).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI a c) (hI c b)]
  have h1 : ∫ t in a..c, ind c t = ∫ _ in a..c, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ((Measure.ae_ne volume c).mono fun t htc hmem => ?_)
    rw [Set.uIoc_of_le hac] at hmem
    simp [ind, lt_of_le_of_ne hmem.2 htc]
  have h2 : ∫ t in c..b, ind c t = ∫ _ in c..b, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t hmem => ?_)
    rw [Set.uIoc_of_le hcb] at hmem
    simp [ind, not_lt.2 hmem.1.le]
  rw [h1, h2, intervalIntegral.integral_const, intervalIntegral.integral_zero, smul_eq_mul]
  ring

variable {ι : Type*} [Fintype ι]

theorem survival_nonneg {x p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (t : ℝ) : 0 ≤ survival x p t :=
  sum_nonneg fun i _ => mul_nonneg (hp0 i) (ind_nonneg _ _)

theorem survival_le_one {x p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) (t : ℝ) :
    survival x p t ≤ 1 := by
  calc survival x p t ≤ ∑ i, p i :=
        sum_le_sum fun i _ => by
          have := ind_le_one (x i) t
          nlinarith [hp0 i]
    _ = 1 := hp

theorem survival_antitone {x p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) : Antitone (survival x p) :=
  fun _ _ h => sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ind_antitone _ h) (hp0 i)

theorem layerG_mono {k s s' : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ 1) (hs : 0 ≤ s) (hss : s ≤ s') :
    layerG k s ≤ layerG k s' := by
  unfold layerG
  nlinarith [mul_nonneg hk0 (by linarith : 0 ≤ s + s'), mul_nonneg (sub_nonneg.2 hss)
    (by nlinarith : 0 ≤ 1 - k + k * (s + s'))]

/-- **Layer-cake form of the CPE value**: if all outcomes lie in `[a, b]`,
`U(F | F) = a + ∫ₐᵇ G(P(X > t)) dt` with `G(s) = s − k s(1 − s)`. -/
theorem cpeU_eq_integral (η lam : ℝ) {x p : ι → ℝ} (hp : ∑ i, p i = 1) {a b : ℝ}
    (hxa : ∀ i, a ≤ x i) (hxb : ∀ i, x i ≤ b) :
    cpeU η lam x p = a + ∫ t in a..b, layerG (η * (lam - 1)) (survival x p t) := by
  set k := η * (lam - 1)
  have hI : ∀ c : ℝ, IntervalIntegrable (ind c) volume a b :=
    fun c => (ind_antitone c).intervalIntegrable
  -- pointwise expansion as a double sum
  set T : ι → ι → ℝ → ℝ := fun i j t =>
    ind (x i) t - k * ind (x i) t + k * ind (min (x i) (x j)) t
  have hpt : ∀ t, layerG k (survival x p t) = ∑ i, ∑ j, p i * p j * T i j t := by
    intro t
    have hS : survival x p t = ∑ i, ∑ j, p i * p j * ind (x i) t :=
      (double_sum_left hp _).symm
    have hS2 : survival x p t * survival x p t =
        ∑ i, ∑ j, p i * p j * ind (min (x i) (x j)) t := by
      unfold survival
      rw [sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [← ind_mul]; ring
    have hexp : layerG k (survival x p t) =
        survival x p t - k * survival x p t + k * (survival x p t * survival x p t) := by
      unfold layerG; ring
    rw [hexp, hS2]
    conv_lhs => rw [hS]
    simp only [T, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hTint : ∀ i j, IntervalIntegrable (T i j) volume a b := fun i j =>
    ((hI _).sub ((hI _).const_mul k)).add ((hI _).const_mul k)
  have hTval : ∀ i j, ∫ t in a..b, T i j t =
      (x i - a) - k * (x i - a) + k * (min (x i) (x j) - a) := by
    intro i j
    simp only [T]
    rw [intervalIntegral.integral_add ((hI _).sub ((hI _).const_mul k)) ((hI _).const_mul k),
      intervalIntegral.integral_sub (hI _) ((hI _).const_mul k),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_ind (hxa i) (hxb i),
      integral_ind (le_min (hxa i) (hxa j)) ((min_le_left _ _).trans (hxb i))]
  have hint : ∫ t in a..b, layerG k (survival x p t) =
      ∑ i, ∑ j, p i * p j * ((x i - a) - k * (x i - a) + k * (min (x i) (x j) - a)) := by
    simp_rw [hpt]
    have hrow : ∀ i, IntervalIntegrable (fun t => ∑ j, p i * p j * T i j t) volume a b := by
      intro i
      have := IntervalIntegrable.sum (μ := volume) (a := a) (b := b) univ
        (f := fun j t => p i * p j * T i j t) fun j _ => (hTint i j).const_mul _
      convert this using 1
      funext t
      simp only [Finset.sum_apply]
    rw [intervalIntegral.integral_finsetSum (f := fun i t => ∑ j, p i * p j * T i j t)
      fun i _ => hrow i]
    refine sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (f := fun j t => p i * p j * T i j t)
      fun j _ => (hTint i j).const_mul _]
    exact sum_congr rfl fun j _ => by rw [intervalIntegral.integral_const_mul, hTval]
  -- symmetrize the `min` term
  have hmin : ∑ i, ∑ j, p i * p j * (x i - min (x i) (x j)) =
      1 / 2 * ∑ i, ∑ j, p i * p j * |x i - x j| := by
    set A := ∑ i, ∑ j, p i * p j * (x i - min (x i) (x j))
    have hA' : A = ∑ i, ∑ j, p i * p j * (x j - min (x j) (x i)) := by
      simp only [A]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have : A + A = ∑ i, ∑ j, p i * p j * |x i - x j| := by
      conv_lhs => rhs; rw [hA']
      simp only [A, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [← mul_add, min_comm (x j)]
      congr 1
      rcases le_total (x i) (x j) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    linarith
  have hsplit : ∀ i j, p i * p j * ((x i - a) - k * (x i - a) + k * (min (x i) (x j) - a)) =
      p i * p j * (x i - a) - k * (p i * p j * (x i - min (x i) (x j))) := fun i j => by ring
  rw [hint, cpeU_eq η lam x hp]
  simp only [hsplit, sum_sub_distrib, ← mul_sum, double_sum_left hp, hmin]
  have : ∑ i, p i * (x i - a) = ∑ i, p i * x i - a := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp, one_mul]
  rw [this]
  ring

/-- **CPE respects first-order stochastic dominance when `η(λ − 1) ≤ 1`**: if
`(y, q)` dominates `(x, p)` (`P(X > t) ≤ P(Y > t)` for all `t`), its CPE value
is weakly higher. The lotteries may live on different index types. -/
theorem cpeU_fosd {κ : Type*} [Fintype κ] {η lam : ℝ} (hη : 0 ≤ η) (hlam : 1 ≤ lam)
    (hk : η * (lam - 1) ≤ 1) {x p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    {y q : κ → ℝ} (hq0 : ∀ j, 0 ≤ q j) (hq : ∑ j, q j = 1)
    (hdom : ∀ t, survival x p t ≤ survival y q t) :
    cpeU η lam x p ≤ cpeU η lam y q := by
  set k := η * (lam - 1)
  have hk0 : 0 ≤ k := mul_nonneg hη (by linarith)
  set M := ∑ i, |x i| + ∑ j, |y j|
  have hMx : ∀ i, |x i| ≤ M := fun i =>
    (single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (mem_univ i)).trans
      (le_add_of_nonneg_right (sum_nonneg fun j _ => abs_nonneg _))
  have hMy : ∀ j, |y j| ≤ M := fun j =>
    (single_le_sum (f := fun j => |y j|) (fun j _ => abs_nonneg _) (mem_univ j)).trans
      (le_add_of_nonneg_left (sum_nonneg fun i _ => abs_nonneg _))
  rw [cpeU_eq_integral η lam hp (a := -M) (b := M) (fun i => neg_le_of_abs_le (hMx i))
      (fun i => le_of_abs_le (hMx i)),
    cpeU_eq_integral η lam hq (a := -M) (b := M) (fun j => neg_le_of_abs_le (hMy j))
      (fun j => le_of_abs_le (hMy j))]
  have hantiX : Antitone fun t => layerG k (survival x p t) := fun _ _ h =>
    layerG_mono hk0 hk (survival_nonneg hp0 _) (survival_antitone hp0 h)
  have hantiY : Antitone fun t => layerG k (survival y q t) := fun _ _ h =>
    layerG_mono hk0 hk (survival_nonneg hq0 _) (survival_antitone hq0 h)
  have hM : -M ≤ M := by
    have : 0 ≤ M := add_nonneg (sum_nonneg fun i _ => abs_nonneg _)
      (sum_nonneg fun j _ => abs_nonneg _)
    linarith
  have := intervalIntegral.integral_mono_on hM
    (hantiX.intervalIntegrable (μ := volume)) (hantiY.intervalIntegrable (μ := volume))
    fun t _ => layerG_mono hk0 hk (survival_nonneg hp0 t) (hdom t)
  linarith

/-- **CPE respects FOSD iff `η(λ − 1) ≤ 1`** (with `η ≥ 0`, `λ ≥ 1`), over
finite money lotteries on every `Fin n`. -/
theorem cpeU_fosd_iff {η lam : ℝ} (hη : 0 ≤ η) (hlam : 1 ≤ lam) :
    (∀ (n : ℕ) (x p y q : Fin n → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → (∀ t, survival x p t ≤ survival y q t) →
      cpeU η lam x p ≤ cpeU η lam y q) ↔ η * (lam - 1) ≤ 1 := by
  constructor
  · intro h
    refine (cpeU_mono_iff hη hlam).1 fun p hp0 hp x x' hxx => h 2 x p x' p hp0 hp hp0 hp ?_
    intro t
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ind_mono_left (hxx i) t) (hp0 i)
  · intro hk n x p y q hp0 hp hq0 hq hdom
    exact cpeU_fosd hη hlam hk hp0 hp hq0 hq hdom

end ReferenceDependence

end Econ
