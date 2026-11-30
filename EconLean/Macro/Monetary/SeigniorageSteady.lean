/-
# Steady-state deficit finance on the seigniorage Laffer curve

Cagan (1956); Sargent and Wallace (1987), "Inflation and the Government
Budget Constraint"; Blanchard and Fischer, *Lectures on Macroeconomics*,
ch. 4; Romer, *Advanced Macroeconomics*, ch. 11 (seigniorage). Builds on
`Econ.Cagan`.

**Setting.** With Cagan money demand `m = e^{−α μ}` (in steady state
inflation equals money growth `μ`), steady-state seigniorage is
`s(μ) = μ e^{−αμ}` (`Econ.Cagan.seign`), maximized at `μ = 1/α` with peak
`1/(α e)`. A government needing real revenue `d > 0` must pick a money
growth rate with `s(μ) = d`.

**Results.**
* `seign_le_two_div`: `s(μ) ≤ 2/(α²μ)` for `μ > 0`, so revenue vanishes at
  high inflation; `seign_nonpos`: no revenue from `μ ≤ 0`; `seign_pos`:
  positive revenue from `μ > 0`.
* `two_steady_states`: if `0 < d < 1/(α e)`, there are exactly two money
  growth rates financing `d`: `0 < μL < 1/α < μH`.
* `no_steady_state`: if `d > 1/(α e)` the deficit cannot be financed;
  `unique_at_peak`: at `d = 1/(α e)`, only `μ = 1/α`.
* `low_side_mono`, `high_side_anti`: a larger deficit requires faster money
  growth on the good side of the curve but *slower* money growth on the
  wrong side.

**Deviations.** Steady states only (for dynamics in a linear-demand
discrete-time analogue see `Econ.LafferDynamics`);
continuous-time Cagan demand with unit scale.
-/
module

public import EconLean.Macro.Monetary.Cagan

@[expose] public section

noncomputable section

namespace Econ
namespace SeigniorageSteady

open Real Set Econ.Cagan

variable {α : ℝ}

theorem seign_nonpos {μ : ℝ} (hμ : μ ≤ 0) : seign α μ ≤ 0 := by
  unfold seign; exact mul_nonpos_of_nonpos_of_nonneg hμ (exp_pos _).le

theorem seign_le_two_div (hα : 0 < α) {μ : ℝ} (hμ : 0 < μ) : seign α μ ≤ 2 / (α ^ 2 * μ) := by
  have hx : 0 ≤ α * μ := by positivity
  have hq := quadratic_le_exp_of_nonneg hx
  unfold seign
  rw [show -α * μ = -(α * μ) by ring, exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (exp_pos _) (by positivity)]
  nlinarith [sq_nonneg (α * μ)]

theorem seign_pos {μ : ℝ} (hμ : 0 < μ) : 0 < seign α μ := by
  unfold seign; positivity

/-- **Two steady states** when the deficit is below the peak. -/
theorem two_steady_states (hα : 0 < α) {d : ℝ} (hd : 0 < d) (hdmax : d < 1 / (α * exp 1)) :
    ∃ μL μH, 0 < μL ∧ μL < 1 / α ∧ 1 / α < μH ∧ seign α μL = d ∧ seign α μH = d ∧
      ∀ μ, seign α μ = d → μ = μL ∨ μ = μH := by
  have hpk := seign_peak hα
  have h0 : seign α 0 = 0 := by simp [seign]
  have ha : 0 < 1 / α := by positivity
  -- low root
  obtain ⟨μL, hL, hLd⟩ := intermediate_value_Icc ha.le (continuous_seign α).continuousOn
    (show d ∈ Icc (seign α 0) (seign α (1 / α)) by rw [h0, hpk]; exact ⟨hd.le, hdmax.le⟩)
  -- high root
  set M := 1 / α + 2 / (α ^ 2 * d)
  have hM : 1 / α < M := by have : 0 < 2 / (α ^ 2 * d) := by positivity
                            linarith
  have hMd : seign α M < d := by
    have hMpos : 0 < M := ha.trans hM
    refine (seign_le_two_div hα hMpos).trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]
    have : 2 / (α ^ 2 * d) < M := by have := ha; linarith
    rw [div_lt_iff₀ (by positivity)] at this
    nlinarith [sq_nonneg α]
  obtain ⟨μH, hH, hHd⟩ := intermediate_value_Icc' hM.le (continuous_seign α).continuousOn
    (show d ∈ Icc (seign α M) (seign α (1 / α)) by rw [hpk]; exact ⟨hMd.le, hdmax.le⟩)
  have hL0 : 0 < μL := by
    rcases hL.1.lt_or_eq with h | h
    · exact h
    · rw [← h, h0] at hLd; linarith
  have hL1 : μL < 1 / α := by
    rcases hL.2.lt_or_eq with h | h
    · exact h
    · rw [h, hpk] at hLd; linarith
  have hH1 : 1 / α < μH := by
    rcases hH.1.lt_or_eq with h | h
    · exact h
    · rw [← h, hpk] at hHd; linarith
  refine ⟨μL, μH, hL0, hL1, hH1, hLd, hHd, fun μ hμ => ?_⟩
  rcases le_total μ (1 / α) with h | h
  · left
    exact (seign_strictMonoOn hα).injOn h hL.2 (hμ.trans hLd.symm)
  · right
    exact (seign_strictAntiOn hα).injOn h hH.1 (hμ.trans hHd.symm)

/-- **Deficits above the peak cannot be financed.** -/
theorem no_steady_state (hα : 0 < α) {d : ℝ} (hd : 1 / (α * exp 1) < d) (μ : ℝ) :
    seign α μ ≠ d := by
  have := seign_le hα μ; rw [seign_peak hα] at this; intro h; linarith

/-- At the peak only `μ = 1/α` works. -/
theorem unique_at_peak (hα : 0 < α) {μ : ℝ} (h : seign α μ = 1 / (α * exp 1)) : μ = 1 / α := by
  by_contra hne
  have := seign_lt hα hne; rw [seign_peak hα] at this; linarith

/-- **Good side of the Laffer curve**: more revenue needs faster money growth. -/
theorem low_side_mono (hα : 0 < α) {μ μ' : ℝ} (hμ : μ ≤ 1 / α) (hμ' : μ' ≤ 1 / α)
    (hlt : seign α μ < seign α μ') : μ < μ' :=
  ((seign_strictMonoOn hα).lt_iff_lt hμ hμ').1 hlt

/-- **Wrong side of the Laffer curve**: more revenue needs *slower* money growth. -/
theorem high_side_anti (hα : 0 < α) {μ μ' : ℝ} (hμ : 1 / α ≤ μ) (hμ' : 1 / α ≤ μ')
    (hlt : seign α μ < seign α μ') : μ' < μ :=
  ((seign_strictAntiOn hα).lt_iff_gt hμ hμ').1 hlt

end SeigniorageSteady
end Econ

end
