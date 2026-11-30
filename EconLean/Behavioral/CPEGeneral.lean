/-
# Choice-acclimating personal equilibrium over general money lotteries

Reference. B. Kőszegi and M. Rabin (2007), "Reference-Dependent Risk
Attitudes", *AER* 97(4), the section on choice-acclimating personal
equilibrium (CPE) and its observation that CPE can choose dominated lotteries
when loss aversion is strong (cited descriptively; proposition numbers not
checked). The mean-minus-mean-absolute-difference form and the sharp
`η(λ − 1) ≤ 1` threshold are also developed in Masatlioglu and Raymond (2016),
*AER* 106(9). Extends the binary-lottery
file `CPERiskAttitudes.lean` to finite lotteries with any number of outcomes.

**Setting.** One dimension (money), linear consumption utility, KR's
piecewise-linear gain–loss function `μLin η λ`. A lottery is a probability
vector `p` on a finite index set `ι` together with money outcomes `x : ι → ℝ`;
its CPE value is `U(F | F)` from `ReferenceDependence.lean` (`cpeU`). Write
`k = η(λ − 1)`.

**Results.**
* `cpeU_eq`: `U(F | F) = Σ pᵢ xᵢ − (k/2) Σᵢ Σⱼ pᵢ pⱼ |xᵢ − xⱼ|`: the mean minus
  `k/2` times the mean absolute difference `E|X − X'|` of the lottery (`X`,
  `X'` independent draws; the Gini mean difference without the factor `1/2`
  some authors use).
* `cpeU_const`, `cpeU_le_mean` (risk aversion): a sure amount `c` is worth
  `c`, and with `k ≥ 0` the sure expected value is weakly preferred to the
  lottery.
* `cpeU_mono` (**CPE weakly respects dominance when `k ≤ 1`**): with
  `η ≥ 0`, `λ ≥ 1` (KR's standard domain; only `0 ≤ k ≤ 1` is used),
  raising outcomes state by state (`x ≤ x'`, same probabilities) weakly
  raises the CPE value. To get FOSD between arbitrary finite money lotteries
  one also needs (a) the quantile coupling that puts both lotteries on a
  common probability grid and (b) invariance of `cpeU` under splitting a state
  into copies with the same outcome; neither step is formalized here.
* `cpeU_mono_iff` (two outcomes): the outcome-monotonicity property for all
  probability vectors on `Fin 2` holds iff `k ≤ 1`.
* `cpeV_eq_cpeU`: the binary value `cpeV` of `CPERiskAttitudes.lean` is the
  special case `ι = Fin 2`, outcomes `(L, H)`.
-/
module

public import EconLean.Behavioral.CPERiskAttitudes

@[expose] public section

namespace Econ

namespace ReferenceDependence

open Finset

variable {ι : Type*} [Fintype ι]

/-- Money outcomes as one-dimensional bundles. -/
def moneyBundle (x : ι → ℝ) : ι → Unit → ℝ := fun i _ => x i

/-- CPE value of the money lottery with outcomes `x` and probabilities `p`. -/
noncomputable def cpeU (η lam : ℝ) (x p : ι → ℝ) : ℝ :=
  U (moneyBundle x) (μLin η lam) money p p

/-- A gain and the equal loss together: `μ(d) + μ(−d) = −η(λ − 1)|d|`. -/
theorem μLin_add_neg (η lam d : ℝ) :
    μLin η lam d + μLin η lam (-d) = -(η * (lam - 1)) * |d| := by
  unfold μLin
  rcases lt_trichotomy d 0 with h | h | h
  · rw [abs_of_neg h]; simp only [not_le.2 h, ite_false, show 0 ≤ -d by linarith, ite_true]; ring
  · subst h; simp
  · rw [abs_of_pos h]; simp only [h.le, ite_true, show ¬ 0 ≤ -d by linarith, ite_false]; ring

/-- `Σᵢ Σⱼ pᵢ pⱼ fᵢ = Σᵢ pᵢ fᵢ` for a probability vector. -/
theorem double_sum_left {p : ι → ℝ} (hp : ∑ i, p i = 1) (f : ι → ℝ) :
    ∑ i, ∑ j, p i * p j * f i = ∑ i, p i * f i :=
  sum_congr rfl fun i _ => by
    rw [← sum_mul, ← mul_sum, hp]; ring

/-- `Σᵢ Σⱼ pᵢ pⱼ fⱼ = Σⱼ pⱼ fⱼ` for a probability vector. -/
theorem double_sum_right {p : ι → ℝ} (hp : ∑ i, p i = 1) (f : ι → ℝ) :
    ∑ i, ∑ j, p i * p j * f j = ∑ j, p j * f j := by
  rw [sum_comm]
  exact (sum_congr rfl fun j _ => by rw [← sum_mul, ← sum_mul, hp]; ring)

/-- **CPE value of a general money lottery**: mean minus `η(λ − 1)/2` times
the mean absolute difference. -/
theorem cpeU_eq (η lam : ℝ) (x : ι → ℝ) {p : ι → ℝ} (hp : ∑ i, p i = 1) :
    cpeU η lam x p = ∑ i, p i * x i -
      η * (lam - 1) / 2 * ∑ i, ∑ j, p i * p j * |x i - x j| := by
  unfold cpeU U u consumptionUtility gainLoss
  simp only [Finset.univ_unique, Finset.sum_singleton, moneyBundle, money]
  have hsplit : ∀ i j, p i * p j * (x i + μLin η lam (x i - x j)) =
      p i * p j * x i + p i * p j * μLin η lam (x i - x j) := fun i j => by ring
  simp only [hsplit, sum_add_distrib, double_sum_left hp]
  set S := ∑ i, ∑ j, p i * p j * μLin η lam (x i - x j)
  have hS' : S = ∑ i, ∑ j, p i * p j * μLin η lam (-(x i - x j)) := by
    simp only [S]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [neg_sub, mul_comm (p j)]
  have h2 : S + S = -(η * (lam - 1)) * ∑ i, ∑ j, p i * p j * |x i - x j| := by
    conv_lhs => rhs; rw [hS']
    simp only [S, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [← mul_add, μLin_add_neg]; ring
  linarith

/-- A sure amount is worth itself. -/
theorem cpeU_const (η lam c : ℝ) {p : ι → ℝ} (hp : ∑ i, p i = 1) :
    cpeU η lam (fun _ => c) p = c := by
  rw [cpeU_eq η lam _ hp]
  simp [← sum_mul, hp]

/-- **Risk aversion**: with `η(λ − 1) ≥ 0` the CPE value never exceeds the mean
(the value of receiving the mean for sure). -/
theorem cpeU_le_mean {η lam : ℝ} (hk : 0 ≤ η * (lam - 1)) (x : ι → ℝ) {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) :
    cpeU η lam x p ≤ cpeU η lam (fun _ => ∑ i, p i * x i) p := by
  rw [cpeU_eq η lam x hp, cpeU_eq η lam _ hp]
  have hnn : 0 ≤ ∑ i, ∑ j, p i * p j * |x i - x j| :=
    sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hp0 i) (hp0 j)) (abs_nonneg _)
  simp only [sub_self, abs_zero, mul_zero, sum_const_zero, ← sum_mul, hp, one_mul]
  nlinarith

/-- **CPE respects dominance when `η(λ − 1) ≤ 1`**: raising outcomes state by
state weakly raises the CPE value. -/
theorem cpeU_mono {η lam : ℝ} (hη : 0 ≤ η) (hlam : 1 ≤ lam) (hk : η * (lam - 1) ≤ 1)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) {x x' : ι → ℝ}
    (hxx : x ≤ x') :
    cpeU η lam x p ≤ cpeU η lam x' p := by
  rw [cpeU_eq η lam x hp, cpeU_eq η lam x' hp]
  set d : ι → ℝ := fun i => x' i - x i
  have hd : ∀ i, 0 ≤ d i := fun i => sub_nonneg.2 (hxx i)
  have hk0 : 0 ≤ η * (lam - 1) := mul_nonneg hη (by linarith)
  have hterm : ∀ i j, |x' i - x' j| ≤ |x i - x j| + (d i + d j) := fun i j => by
    have hi := hd i; have hj := hd j
    simp only [d] at hi hj ⊢
    rw [abs_le]
    constructor
    · linarith [le_abs_self (x i - x j), neg_abs_le (x i - x j)]
    · linarith [le_abs_self (x i - x j), neg_abs_le (x i - x j)]
  have hA : ∑ i, ∑ j, p i * p j * |x' i - x' j| ≤
      ∑ i, ∑ j, p i * p j * |x i - x j| + 2 * ∑ i, p i * d i := by
    have hsum : ∑ i, ∑ j, p i * p j * (d i + d j) = 2 * ∑ i, p i * d i := by
      simp only [mul_add, sum_add_distrib, double_sum_left hp, double_sum_right hp]; ring
    rw [← hsum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun j _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hterm i j) (mul_nonneg (hp0 i) (hp0 j))
  have hmean : ∑ i, p i * x' i = ∑ i, p i * x i + ∑ i, p i * d i := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by simp only [d]; ring
  have hD : 0 ≤ ∑ i, p i * d i := sum_nonneg fun i _ => mul_nonneg (hp0 i) (hd i)
  have := mul_le_mul_of_nonneg_left hA (by linarith : 0 ≤ η * (lam - 1) / 2)
  have h1k : 0 ≤ (1 - η * (lam - 1)) * ∑ i, p i * d i := mul_nonneg (by linarith) hD
  nlinarith

/-- The binary lottery of `CPERiskAttitudes.lean` is the case `ι = Fin 2`. -/
theorem cpeV_eq_cpeU (η lam L H q : ℝ) : cpeV η lam L H q = cpeU η lam ![L, H] (lot q) := by
  unfold cpeV cpeU
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **Outcome monotonicity iff `η(λ − 1) ≤ 1`** (two outcomes): with `η ≥ 0`
and `λ ≥ 1`, CPE values are monotone in outcomes for every probability vector
on `Fin 2` iff `η(λ − 1) ≤ 1`. -/
theorem cpeU_mono_iff {η lam : ℝ} (hη : 0 ≤ η) (hlam : 1 ≤ lam) :
    (∀ p : Fin 2 → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      ∀ x x' : Fin 2 → ℝ, x ≤ x' → cpeU η lam x p ≤ cpeU η lam x' p) ↔
      η * (lam - 1) ≤ 1 := by
  constructor
  · intro h
    by_contra hk
    push Not at hk
    have hk0 : 0 < η * (lam - 1) := by linarith
    set q := (1 - 1 / (η * (lam - 1))) / 2 with hq
    have hinv : 1 / (η * (lam - 1)) < 1 := by rw [div_lt_one hk0]; exact hk
    have hinv0 : 0 < 1 / (η * (lam - 1)) := by positivity
    have hp0 : ∀ i, 0 ≤ lot q i := fun i => by
      fin_cases i <;> simp [lot] <;> linarith
    have hp1 : ∑ i, lot q i = 1 := by simp [lot, Fin.sum_univ_two]
    have hle := h (lot q) hp0 hp1 ![0, 0] ![0, 1] (fun i => by fin_cases i <;> simp)
    rw [← cpeV_eq_cpeU, ← cpeV_eq_cpeU] at hle
    have hz : cpeV η lam 0 0 q = cpeV η lam 0 1 0 := by
      rw [cpe_value le_rfl, cpe_value zero_le_one]; ring
    have := cpe_fosd_violation (η := η) (lam := lam) (L := 0) (H := 1) (p := q)
      zero_lt_one hk (by linarith) (by linarith)
    linarith
  · intro hk p hp0 hp x x' hxx
    exact cpeU_mono hη hlam hk hp0 hp hxx

end ReferenceDependence

end Econ
