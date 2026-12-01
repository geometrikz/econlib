/-
# Frozen statements: nonlinear transition paths near a steady state

Headline statements of `Bridges/Equilibrium/TransitionPath.lean`, copied
verbatim after the context-isolated adversarial review (record in
`Audit/REVIEW-transition-path.md`). Each statement is closed by the library
theorem. The definition pins guarantee only that the frozen statements unfold
to the same terms as the library's; the hypothesis structures
`IsBallContraction`, `FeedbackHyp` and `NewtonHyp` are pinned field by field.
-/
module

public import EconLean.Bridges.Equilibrium.TransitionPath

@[expose] public section

namespace Econ.TransPath.Audit

open Metric Function Set Econ Econ.TransPath
open scoped BoundedContinuousFunction

section Engine

variable {E : Type*} [NormedAddCommGroup E]

/-- Pins `IsBallContraction`. -/
theorem frozen_tp_isBallContraction_iff (T : E → E) (ρ q : ℝ) :
    IsBallContraction T ρ q ↔ (0 ≤ q ∧ q < 1 ∧
      (∀ u ∈ closedBall (0 : E) ρ, ∀ v ∈ closedBall (0 : E) ρ, ‖T u - T v‖ ≤ q * ‖u - v‖) ∧
      ‖T 0‖ ≤ (1 - q) * ρ) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

variable {T : E → E} {ρ q : ℝ}

theorem frozen_tp_exists_fixedPoint [CompleteSpace E] (h : IsBallContraction T ρ q) :
    ∃ u ∈ closedBall (0 : E) ρ, T u = u :=
  IsBallContraction.exists_fixedPoint h

theorem frozen_tp_fixedPoint_unique (h : IsBallContraction T ρ q) {u v : E}
    (hu : u ∈ closedBall (0 : E) ρ) (hv : v ∈ closedBall (0 : E) ρ) (hTu : T u = u)
    (hTv : T v = v) : u = v :=
  IsBallContraction.fixedPoint_unique h hu hv hTu hTv

theorem frozen_tp_iterate_dist_le (h : IsBallContraction T ρ q) {u x : E}
    (hu : u ∈ closedBall (0 : E) ρ) (hTu : T u = u) (hx : x ∈ closedBall (0 : E) ρ)
    (n : ℕ) : ‖T^[n] x - u‖ ≤ q ^ n * ‖x - u‖ :=
  IsBallContraction.iterate_dist_le h hu hTu hx n

end Engine

section Feedback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem frozen_tp_isNLGE_iff (A : E →L[ℝ] E) (N : E → E) (b u : E) :
    IsNLGE A N b u ↔ u = b + A u + N u := Iff.rfl

theorem frozen_tp_feedback_eq (A : E →L[ℝ] E) (N : E → E) (b u : E) :
    feedback A N b u = b + A u + N u := rfl

/-- Pins `FeedbackHyp`. -/
theorem frozen_tp_feedbackHyp_iff (A : E →L[ℝ] E) (N : E → E) (b : E) (ρ κ : ℝ) :
    FeedbackHyp A N b ρ κ ↔ (0 ≤ κ ∧ ‖A‖ + κ < 1 ∧ N 0 = 0 ∧
      (∀ u ∈ closedBall (0 : E) ρ, ∀ v ∈ closedBall (0 : E) ρ, ‖N u - N v‖ ≤ κ * ‖u - v‖) ∧
      ‖b‖ ≤ (1 - ‖A‖ - κ) * ρ) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

variable {A : E →L[ℝ] E} {N : E → E} {b : E} {ρ κ : ℝ}

theorem frozen_tp_existsUnique_nlge [CompleteSpace E] (h : FeedbackHyp A N b ρ κ) :
    ∃! u, u ∈ closedBall (0 : E) ρ ∧ IsNLGE A N b u :=
  existsUnique_nlge h

theorem frozen_tp_feedback_iterate_le (h : FeedbackHyp A N b ρ κ) {u x : E}
    (hu : u ∈ closedBall (0 : E) ρ) (hGE : IsNLGE A N b u) (hx : x ∈ closedBall (0 : E) ρ)
    (n : ℕ) : ‖(feedback A N b)^[n] x - u‖ ≤ (‖A‖ + κ) ^ n * ‖x - u‖ :=
  feedback_iterate_le h hu hGE hx n

theorem frozen_tp_norm_nlge_le (h : FeedbackHyp A N b ρ κ) {u : E} (hu : u ∈ closedBall (0 : E) ρ)
    (hGE : IsNLGE A N b u) : ‖u‖ ≤ ‖b‖ / (1 - ‖A‖ - κ) :=
  norm_nlge_le h hu hGE

theorem frozen_tp_norm_sub_linear_le (h : FeedbackHyp A N b ρ κ) {u v : E}
    (hu : u ∈ closedBall (0 : E) ρ) (hGE : IsNLGE A N b u) (hlin : PEGE.IsGE A b v) :
    ‖u - v‖ ≤ κ * ‖b‖ / ((1 - ‖A‖) * (1 - ‖A‖ - κ)) :=
  norm_sub_linear_le h hu hGE hlin

theorem frozen_tp_norm_sub_linear_le_sq (h : FeedbackHyp A N b ρ κ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ u ∈ closedBall (0 : E) ρ, ‖N u‖ ≤ M * ‖u‖ ^ 2) {u v : E}
    (hu : u ∈ closedBall (0 : E) ρ) (hGE : IsNLGE A N b u) (hlin : PEGE.IsGE A b v) :
    ‖u - v‖ ≤ M * ‖b‖ ^ 2 / ((1 - ‖A‖) * (1 - ‖A‖ - κ) ^ 2) :=
  norm_sub_linear_le_sq h hM0 hM hu hGE hlin

end Feedback

section Newton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem frozen_tp_newton_eq (H : E → E) (L : E →L[ℝ] E) (b u : E) :
    newton H L b u = u - L (H u - b) := rfl

/-- Pins `NewtonHyp`. -/
theorem frozen_tp_newtonHyp_iff (H : E → E) (J L : E →L[ℝ] E) (b : E) (ρ κ : ℝ) :
    NewtonHyp H J L b ρ κ ↔ (0 ≤ κ ∧ H 0 = 0 ∧ (∀ v, L (J v) = v) ∧ (∀ v, J (L v) = v) ∧
      (∀ u ∈ closedBall (0 : E) ρ, ∀ v ∈ closedBall (0 : E) ρ,
        ‖(H u - J u) - (H v - J v)‖ ≤ κ * ‖u - v‖) ∧
      ‖L‖ * κ < 1 ∧ ‖L b‖ ≤ (1 - ‖L‖ * κ) * ρ) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

variable {H : E → E} {J L : E →L[ℝ] E} {b : E} {ρ κ : ℝ}

theorem frozen_tp_existsUnique_path [CompleteSpace E] (h : NewtonHyp H J L b ρ κ) :
    ∃! u, u ∈ closedBall (0 : E) ρ ∧ H u = b :=
  existsUnique_path h

theorem frozen_tp_newton_iterate_le (h : NewtonHyp H J L b ρ κ) {u x : E}
    (hu : u ∈ closedBall (0 : E) ρ) (hH : H u = b) (hx : x ∈ closedBall (0 : E) ρ) (n : ℕ) :
    ‖(newton H L b)^[n] x - u‖ ≤ (‖L‖ * κ) ^ n * ‖x - u‖ :=
  newton_iterate_le h hu hH hx n

theorem frozen_tp_norm_sub_first_order_le (h : NewtonHyp H J L b ρ κ) {u : E}
    (hu : u ∈ closedBall (0 : E) ρ) (hH : H u = b) :
    ‖u - L b‖ ≤ ‖L‖ * κ * ‖L b‖ / (1 - ‖L‖ * κ) :=
  norm_sub_first_order_le h hu hH

theorem frozen_tp_norm_sub_first_order_le_sq (h : NewtonHyp H J L b ρ κ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ u ∈ closedBall (0 : E) ρ, ‖H u - J u‖ ≤ M * ‖u‖ ^ 2) {u : E}
    (hu : u ∈ closedBall (0 : E) ρ) (hH : H u = b) :
    ‖u - L b‖ ≤ ‖L‖ * M * ‖L b‖ ^ 2 / (1 - ‖L‖ * κ) ^ 2 :=
  norm_sub_first_order_le_sq h hM0 hM hu hH

end Newton

section Example

theorem frozen_tp_exA_eq : exA = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (ℕ →ᵇ ℝ) := rfl
theorem frozen_tp_exN_eq (u : ℕ →ᵇ ℝ) : exN u = (1 / 8 : ℝ) • (u * u) := rfl
theorem frozen_tp_exH_eq (u : ℕ →ᵇ ℝ) : exH u = u - exA u - exN u := rfl
theorem frozen_tp_exJ_eq : exJ = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (ℕ →ᵇ ℝ) := rfl
theorem frozen_tp_exL_eq : exL = (2 : ℝ) • ContinuousLinearMap.id ℝ (ℕ →ᵇ ℝ) := rfl

theorem frozen_tp_example_existsUnique {b : ℕ →ᵇ ℝ} (hb : ‖b‖ ≤ 1 / 4) :
    ∃! u, u ∈ closedBall (0 : ℕ →ᵇ ℝ) 1 ∧ IsNLGE exA exN b u :=
  example_existsUnique hb

theorem frozen_tp_example_ne_linear {b u : ℕ →ᵇ ℝ} (hb : b ≠ 0) (hGE : IsNLGE exA exN b u) :
    ¬ PEGE.IsGE exA b u :=
  example_ne_linear hb hGE

theorem frozen_tp_example_clear_iff {b u : ℕ →ᵇ ℝ} : exH u = b ↔ IsNLGE exA exN b u :=
  example_clear_iff

theorem frozen_tp_example_newtonHyp {b : ℕ →ᵇ ℝ} (hb : ‖b‖ ≤ 1 / 4) :
    NewtonHyp exH exJ exL b 1 (1 / 4) :=
  example_newtonHyp hb

theorem frozen_tp_example_hyp {b : ℕ →ᵇ ℝ} (hb : ‖b‖ ≤ 1 / 4) :
    FeedbackHyp exA exN b 1 (1 / 4) :=
  example_hyp hb

theorem frozen_tp_example_N_quadratic (u : ℕ →ᵇ ℝ) : ‖exN u‖ ≤ 1 / 8 * ‖u‖ ^ 2 :=
  example_N_quadratic u

theorem frozen_tp_example_R_quadratic (u : ℕ →ᵇ ℝ) : ‖exH u - exJ u‖ ≤ 1 / 8 * ‖u‖ ^ 2 :=
  example_R_quadratic u

end Example

end Econ.TransPath.Audit
