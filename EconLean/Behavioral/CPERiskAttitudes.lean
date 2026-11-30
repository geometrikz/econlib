/-
# Risk attitudes under choice-acclimating personal equilibrium (Kőszegi–Rabin 2007)

Reference. B. Kőszegi and M. Rabin (2007), "Reference-Dependent Risk
Attitudes", *AER* 97(4): the section on choice-acclimating personal
equilibrium (CPE), its first-order risk aversion, and its result that CPE
respects first-order stochastic dominance iff `η(λ − 1) ≤ 1` (cited
descriptively; proposition numbers not checked).

**Setting.** One dimension (money), linear consumption utility `m(x) = x`, and
KR's piecewise-linear gain–loss function `μLin η λ` (slope `η` on gains, `ηλ`
on losses). Under CPE a lottery `F` is evaluated by `U(F | F)` from
`ReferenceDependence.lean`: the outcome is compared with every outcome the
agent expected. We consider binary lotteries `lot p` paying the high amount
`H` with probability `p` and the low amount `L ≤ H` otherwise
(`binBundle L H`), and write `k = η(λ − 1)` for the strength of loss aversion
in gain–loss utility.

**Results.**
* `cpe_value`: `U(F | F) = L + p(H − L) − k p(1 − p)(H − L)`: expected value
  minus a penalty proportional to `p(1 − p)`, the probability that the outcome
  is `L` while the reference draw is `H` (a pairwise loss).
* **First-order risk aversion** (`cpe_rejects_scaled`): if
  `g − ℓ < k(g + ℓ)/2`, the agent strictly prefers a sure `w` to the 50-50 bet
  `w − εℓ` / `w + εg` at *every* scale `ε > 0`; in particular she rejects
  arbitrarily small favorable bets (`g > ℓ`, which the condition permits
  whenever `η(λ − 1) > 2(g − ℓ)/(g + ℓ)`); without gain–loss utility (`η = 0`) every bet with
  `g > ℓ` is accepted (`cpe_accepts_of_eta_zero`). Contrast Rabin's calibration
  theorem (`RabinCalibration.lean`) for expected utility.
* **FOSD** (KR 2007, binary case): with `L < H`, CPE values of
  binary lotteries are monotone in the probability of the high outcome iff
  `k ≤ 1` (`cpe_fosd_iff`). If `k > 1`, the sure low outcome is strictly
  preferred to any lottery giving `H > L` with small probability
  `0 < p < 1 − 1/k` (a nonempty range when `k > 1`; `cpe_fosd_violation`), though the lottery first-order
  stochastically dominates it.
* Non-vacuity: `example_violation` (`η = 1`, `λ = 3`, `p = 1/4`).

Only binary lotteries over two fixed outcomes are covered; KR's general
statements over arbitrary lotteries are not formalized.
-/
module

public import EconLean.Behavioral.ReferenceDependence

@[expose] public section

namespace Econ

namespace ReferenceDependence

open Finset

/-- Money as the single dimension, valued linearly. -/
def money : Unit → ℝ → ℝ := fun _ x => x

/-- Two possible money outcomes: index `0` pays `L`, index `1` pays `H`. -/
def binBundle (L H : ℝ) : Fin 2 → Unit → ℝ := ![fun _ => L, fun _ => H]

/-- The binary lottery paying `H` with probability `p`. -/
def lot (p : ℝ) : Fin 2 → ℝ := ![1 - p, p]

/-- CPE value of the binary lottery `lot p`. -/
noncomputable def cpeV (η lam L H p : ℝ) : ℝ :=
  U (binBundle L H) (μLin η lam) money (lot p) (lot p)

/-- **CPE value of a binary lottery**: expected value minus
`η(λ − 1) p(1 − p)(H − L)`. -/
theorem cpe_value {η lam L H : ℝ} (hHL : L ≤ H) (p : ℝ) :
    cpeV η lam L H p = L + p * (H - L) - η * (lam - 1) * p * (1 - p) * (H - L) := by
  unfold cpeV U u consumptionUtility gainLoss
  simp only [Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton, binBundle, lot,
    money, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self]
  have h0 : μLin η lam 0 = 0 := by simp [μLin]
  have h1 : μLin η lam (H - L) = η * (H - L) := by simp [μLin, sub_nonneg.2 hHL]
  have h2 : μLin η lam (L - H) = η * lam * (L - H) := by
    rcases eq_or_lt_of_le hHL with h | h
    · subst h; simp [μLin]
    · simp [μLin, not_le.2 (sub_neg.2 h)]
  rw [h0, h1, h2]
  ring

/-- The sure outcome `L` (probability `0` on `H`) is worth `L`. -/
theorem cpe_sure {η lam L H : ℝ} (hHL : L ≤ H) : cpeV η lam L H 0 = L := by
  rw [cpe_value hHL]; ring

/-- **First-order risk aversion.** If `g − ℓ < η(λ − 1)(g + ℓ)/2`, a CPE agent
strictly prefers a sure `w` to the 50-50 bet `w − εℓ` / `w + εg` at every
scale `ε > 0`. -/
theorem cpe_rejects_scaled {η lam g ℓ : ℝ} (hg : 0 ≤ g) (hℓ : 0 ≤ ℓ)
    (h : g - ℓ < η * (lam - 1) * (g + ℓ) / 2) (w : ℝ) {ε : ℝ} (hε : 0 < ε) :
    cpeV η lam (w - ε * ℓ) (w + ε * g) (1 / 2) < cpeV η lam w w 0 := by
  rw [cpe_value (by nlinarith), cpe_sure le_rfl]
  have : ε * (g - ℓ) < ε * (η * (lam - 1) * (g + ℓ) / 2) := mul_lt_mul_of_pos_left h hε
  nlinarith

/-- Without gain–loss utility the agent is risk neutral: every 50-50 bet with
`g > ℓ` is strictly preferred to the sure `w`. -/
theorem cpe_accepts_of_eta_zero {lam g ℓ : ℝ} (hgℓ : ℓ < g) (hℓ : 0 ≤ ℓ) (w : ℝ) {ε : ℝ}
    (hε : 0 < ε) : cpeV 0 lam w w 0 < cpeV 0 lam (w - ε * ℓ) (w + ε * g) (1 / 2) := by
  rw [cpe_sure le_rfl, cpe_value (by nlinarith)]
  nlinarith

/-- **FOSD violation.** If `η(λ − 1) > 1`, the sure low outcome `L` is strictly
preferred to the lottery giving `H > L` with probability `p ∈ (0, 1 − 1/(η(λ−1)))`,
which first-order stochastically dominates it. -/
theorem cpe_fosd_violation {η lam L H p : ℝ} (hHL : L < H) (hk : 1 < η * (lam - 1))
    (hp0 : 0 < p) (hp : p < 1 - 1 / (η * (lam - 1))) :
    cpeV η lam L H p < cpeV η lam L H 0 := by
  rw [cpe_value hHL.le, cpe_value hHL.le]
  have hk0 : 0 < η * (lam - 1) := by linarith
  have : 1 < η * (lam - 1) * (1 - p) := by
    have h1 : 1 / (η * (lam - 1)) < 1 - p := by linarith
    rw [div_lt_iff₀ hk0] at h1
    linarith
  have hd : 0 < p * (H - L) := mul_pos hp0 (sub_pos.2 hHL)
  nlinarith

/-- **CPE respects FOSD on binary lotteries iff `η(λ − 1) ≤ 1`** (KR 2007,
binary case): with `η ≥ 0`, `λ ≥ 1` and `L < H`, the CPE value is
weakly increasing in the probability of the high outcome iff `η(λ − 1) ≤ 1`. -/
theorem cpe_fosd_iff {η lam L H : ℝ} (hη : 0 ≤ η) (hlam : 1 ≤ lam) (hHL : L < H) :
    (∀ p p', 0 ≤ p → p ≤ p' → p' ≤ 1 → cpeV η lam L H p ≤ cpeV η lam L H p') ↔
      η * (lam - 1) ≤ 1 := by
  constructor
  · intro h
    by_contra hk
    push Not at hk
    have hk0 : 0 < η * (lam - 1) := by linarith
    set p := (1 - 1 / (η * (lam - 1))) / 2 with hp
    have hinv : 1 / (η * (lam - 1)) < 1 := by rw [div_lt_one hk0]; exact hk
    have hinv0 : 0 < 1 / (η * (lam - 1)) := by positivity
    have := h 0 p le_rfl (by linarith) (by linarith)
    have := cpe_fosd_violation hHL hk (p := p) (by linarith) (by linarith)
    linarith
  · intro hk p p' hp hpp' hp'
    rw [cpe_value hHL.le, cpe_value hHL.le]
    have hk0 : 0 ≤ η * (lam - 1) := mul_nonneg hη (by linarith)
    have hd : 0 ≤ (p' - p) * (H - L) := mul_nonneg (by linarith) (by linarith)
    -- `V(p') − V(p) = (p' − p)(H − L)(1 − k(1 − p − p'))` and `k(1 − p − p') ≤ k ≤ 1`
    have hkk : η * (lam - 1) * (1 - p - p') ≤ 1 := by nlinarith
    have : 0 ≤ (p' - p) * (H - L) * (1 - η * (lam - 1) * (1 - p - p')) :=
      mul_nonneg hd (by linarith)
    nlinarith

/-- Non-vacuity: `η = 1`, `λ = 3` (`η(λ − 1) = 2`), `L = 0`, `H = 1`: a sure `0`
beats a 1/4 chance of `1`. -/
theorem example_violation : cpeV 1 3 0 1 (1 / 4) < cpeV 1 3 0 1 0 :=
  cpe_fosd_violation (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end ReferenceDependence

end Econ
