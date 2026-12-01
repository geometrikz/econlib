/-
# Nonlinear transition paths near a steady state (bridge B17)

Boppart, Krusell and Mitman (2018), "Exploiting MIT shocks in
heterogeneous-agent economies: the impulse response as a numerical device",
JEDC 89; Auclert, Bardóczy, Rognlie and Straub (2021), "Using the
Sequence-Space Jacobian to Solve and Estimate Heterogeneous-Agent Models",
Econometrica 89(5).

`Bridges/Equilibrium/PartialGeneral` treats the **linear** general-equilibrium
response `u = b + A u` of a whole path of aggregates `u` (an element of a
Banach space `E` such as `ℓ^∞`) to a partial-equilibrium impulse `b`. The
true equilibrium path after an unanticipated ("MIT") shock solves a
**nonlinear** system. This file shows when the linear analysis is valid: near
the steady state the nonlinear transition path exists, is locally unique,
the standard solvers converge to it, and the linear (first-order) path is
within `O(κ ‖b‖)` of it, and within `O(‖b‖²)` when the nonlinearity is
quadratically small near the steady state.

**Results.**
* `IsBallContraction`, `exists_fixedPoint`, `fixedPoint_unique`,
  `iterate_dist_le`: the engine. A map that is a `q`-contraction on the
  closed ball of radius `ρ` around the steady state `0`, with
  `‖T 0‖ ≤ (1 - q) ρ`, maps the ball into itself, has a unique fixed point
  there, and its iterates from any point of the ball converge at rate `qⁿ`.
* **Feedback form** (`IsNLGE`): `u = b + A u + N u`, with `A` the linear
  feedback (as in `PartialGeneral`) and `N` the nonlinear part, `N 0 = 0` and
  `κ`-Lipschitz on the ball. If `‖A‖ + κ < 1` and
  `‖b‖ ≤ (1 - ‖A‖ - κ) ρ`:
  - `existsUnique_nlge`: a unique equilibrium path in the ball;
  - `feedback_iterate_le`: the "rounds of feedback" iteration
    `u ↦ b + A u + N u` (first round from `0` gives the PE impulse `b`)
    converges at rate `(‖A‖ + κ)ⁿ`;
  - `norm_nlge_le`: `‖u‖ ≤ ‖b‖ / (1 - ‖A‖ - κ)`;
  - `norm_sub_linear_le`: distance to the linear GE response `v`
    (`PEGE.IsGE A b v`) is at most `κ ‖b‖ / ((1 - ‖A‖)(1 - ‖A‖ - κ))`;
  - `norm_sub_linear_le_sq`: if moreover `‖N u‖ ≤ M ‖u‖²` on the ball (the
    nonlinearity is second order, e.g. `N` is `C²` with `DN(0) = 0`), the
    error is at most `M ‖b‖² / ((1 - ‖A‖)(1 - ‖A‖ - κ)²)`: **the linear
    impulse response is accurate to second order in the shock**.
* **Market-clearing form** (`newton`): solve `H u = b` for a nonlinear
  map `H` with `H 0 = 0`, using the steady-state Jacobian `J` (an invertible
  continuous linear map with inverse `L`), as in the sequence-space Jacobian
  quasi-Newton method `u ↦ u - L (H u - b)`. If the remainder `H - J` is
  `κ`-Lipschitz on the ball, `q = ‖L‖ κ < 1` and `‖L b‖ ≤ (1 - q) ρ`:
  `existsUnique_path` (a unique path in the ball clears markets),
  `newton_iterate_le` (the quasi-Newton iterates converge at rate `qⁿ`),
  `norm_sub_first_order_le` (the first-order path `L b` is within
  `q ‖L b‖ / (1 - q)`) and `norm_sub_first_order_le_sq` (within
  `‖L‖ M ‖L b‖² / (1 - q)²` when `‖H u - J u‖ ≤ M ‖u‖²`). The theorems hold
  for any invertible `J`; `L b` is the first-order path only when `J` is the
  Jacobian `DH(0)` (for `ρ > 0` the quadratic bound forces this: it makes
  `H` differentiable at `0` with derivative `J`). In both second-order results `0 ≤ M` is redundant
  but harmless.
* `Example`: on bounded sequences `ℕ →ᵇ ℝ` with static feedback `A = ½`
  and quadratic nonlinearity `N u = u²/8`, the hypotheses hold with `ρ = 1`,
  `κ = 1/4` for every shock with `‖b‖ ≤ 1/4` (`example_existsUnique`), and for
  `b ≠ 0` the nonlinear path differs from the linear one
  (`example_ne_linear`), so the nonlinearity matters. The same economy in
  market-clearing form (`exH u = u - A u - N u`, `J = ½`, `L = 2`) satisfies
  the quasi-Newton hypotheses (`example_newtonHyp`, `example_clear_iff`).
  Both remainders are quadratic with `M = 1/8` (`example_N_quadratic`,
  `example_R_quadratic`), so the second-order bounds apply too.

**Scope.** All results are local: uniqueness holds in the ball only (other,
far-away equilibrium paths are not excluded), and the shock must be small
relative to the region where the nonlinearity is controlled. Lipschitz
bounds on the ball are assumed, not derived from household problems; in a
model they follow from `C¹` (or `C²`) dependence of the aggregates on the
path (implicit function theorem in sequence space). The present-value
invariance of `PartialGeneral.one_le_norm_of_invariant` still rules out
`‖A‖ < 1` for the full intertemporal Keynesian cross, so the feedback form
applies to truncated or damped systems; the market-clearing form needs only
an invertible Jacobian.
-/
module

public import EconLean.Bridges.Equilibrium.PartialGeneral
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

noncomputable section

namespace Econ
namespace TransPath

open Metric Function Set
open scoped BoundedContinuousFunction

section Engine

variable {E : Type*} [NormedAddCommGroup E]

/-- `T` is a `q`-contraction on the closed ball of radius `ρ` around the
steady state `0`, and moves `0` by at most `(1 - q) ρ`. -/
structure IsBallContraction (T : E → E) (ρ q : ℝ) : Prop where
  q_nonneg : 0 ≤ q
  q_lt_one : q < 1
  lip : ∀ u ∈ closedBall (0 : E) ρ, ∀ v ∈ closedBall (0 : E) ρ, ‖T u - T v‖ ≤ q * ‖u - v‖
  center : ‖T 0‖ ≤ (1 - q) * ρ

namespace IsBallContraction

variable {T : E → E} {ρ q : ℝ}

theorem radius_nonneg (h : IsBallContraction T ρ q) : 0 ≤ ρ := by
  have h1 : 0 < 1 - q := by linarith [h.q_lt_one]
  have : 0 ≤ (1 - q) * ρ := (norm_nonneg _).trans h.center
  exact (mul_nonneg_iff_of_pos_left h1).mp this

theorem zero_mem (h : IsBallContraction T ρ q) : (0 : E) ∈ closedBall (0 : E) ρ :=
  mem_closedBall_self h.radius_nonneg

theorem mapsTo (h : IsBallContraction T ρ q) :
    MapsTo T (closedBall (0 : E) ρ) (closedBall (0 : E) ρ) := by
  intro u hu
  rw [mem_closedBall, dist_zero_right] at hu ⊢
  have h1 := h.lip u (by rwa [mem_closedBall, dist_zero_right]) 0 h.zero_mem
  rw [sub_zero] at h1
  calc ‖T u‖ = ‖(T u - T 0) + T 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖T u - T 0‖ + ‖T 0‖ := norm_add_le _ _
    _ ≤ q * ‖u‖ + (1 - q) * ρ := add_le_add h1 h.center
    _ ≤ q * ρ + (1 - q) * ρ := by gcongr; exact h.q_nonneg
    _ = ρ := by ring

theorem fixedPoint_unique (h : IsBallContraction T ρ q) {u v : E}
    (hu : u ∈ closedBall (0 : E) ρ) (hv : v ∈ closedBall (0 : E) ρ) (hTu : T u = u)
    (hTv : T v = v) : u = v := by
  have h1 := h.lip u hu v hv
  rw [hTu, hTv] at h1
  have : ‖u - v‖ = 0 := by
    have := norm_nonneg (u - v)
    nlinarith [h.q_lt_one]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

theorem exists_fixedPoint [CompleteSpace E] (h : IsBallContraction T ρ q) :
    ∃ u ∈ closedBall (0 : E) ρ, T u = u := by
  set s := closedBall (0 : E) ρ
  have : CompleteSpace s := isClosed_closedBall.completeSpace_coe
  have : Nonempty s := ⟨⟨0, h.zero_mem⟩⟩
  let g : s → s := fun x => ⟨T x, h.mapsTo x.2⟩
  have hg : ContractingWith ⟨q, h.q_nonneg⟩ g := by
    refine ⟨by exact_mod_cast h.q_lt_one, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact h.lip x x.2 y y.2
  refine ⟨(hg.fixedPoint g : s), (hg.fixedPoint g).2, ?_⟩
  have := hg.fixedPoint_isFixedPt
  exact congrArg Subtype.val this

/-- Iterates from any point of the ball converge to the fixed point at rate `qⁿ`. -/
theorem iterate_dist_le (h : IsBallContraction T ρ q) {u x : E}
    (hu : u ∈ closedBall (0 : E) ρ) (hTu : T u = u) (hx : x ∈ closedBall (0 : E) ρ)
    (n : ℕ) : ‖T^[n] x - u‖ ≤ q ^ n * ‖x - u‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', pow_succ]
    have hmem := h.mapsTo.iterate n hx
    calc ‖T (T^[n] x) - u‖ = ‖T (T^[n] x) - T u‖ := by rw [hTu]
      _ ≤ q * ‖T^[n] x - u‖ := h.lip _ hmem u hu
      _ ≤ q * (q ^ n * ‖x - u‖) := by gcongr; exact h.q_nonneg
      _ = q ^ n * q * ‖x - u‖ := by ring

end IsBallContraction

end Engine

section Feedback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `u` is a **nonlinear general-equilibrium path**: `u = b + A u + N u`, with
PE impulse `b`, linear feedback `A` and nonlinear part `N`. -/
def IsNLGE (A : E →L[ℝ] E) (N : E → E) (b u : E) : Prop := u = b + A u + N u

/-- The feedback map `u ↦ b + A u + N u`; iterating it from `0` gives the PE
impulse, then the first-round, second-round, … feedback. -/
def feedback (A : E →L[ℝ] E) (N : E → E) (b : E) (u : E) : E := b + A u + N u

/-- Standing hypotheses of the feedback form on the ball of radius `ρ`. -/
structure FeedbackHyp (A : E →L[ℝ] E) (N : E → E) (b : E) (ρ κ : ℝ) : Prop where
  κ_nonneg : 0 ≤ κ
  small : ‖A‖ + κ < 1
  N_zero : N 0 = 0
  N_lip : ∀ u ∈ closedBall (0 : E) ρ, ∀ v ∈ closedBall (0 : E) ρ, ‖N u - N v‖ ≤ κ * ‖u - v‖
  shock : ‖b‖ ≤ (1 - ‖A‖ - κ) * ρ

variable {A : E →L[ℝ] E} {N : E → E} {b : E} {ρ κ : ℝ}

theorem FeedbackHyp.contraction (h : FeedbackHyp A N b ρ κ) :
    IsBallContraction (feedback A N b) ρ (‖A‖ + κ) where
  q_nonneg := add_nonneg (norm_nonneg _) h.κ_nonneg
  q_lt_one := h.small
  lip u hu v hv := by
    have e : feedback A N b u - feedback A N b v = A (u - v) + (N u - N v) := by
      simp only [feedback, map_sub]; abel
    rw [e]
    calc ‖A (u - v) + (N u - N v)‖ ≤ ‖A (u - v)‖ + ‖N u - N v‖ := norm_add_le _ _
      _ ≤ ‖A‖ * ‖u - v‖ + κ * ‖u - v‖ := add_le_add (A.le_opNorm _) (h.N_lip u hu v hv)
      _ = (‖A‖ + κ) * ‖u - v‖ := by ring
  center := by
    simp only [feedback, map_zero, add_zero, h.N_zero]
    linarith [h.shock]

theorem isNLGE_iff {u : E} : IsNLGE A N b u ↔ feedback A N b u = u := by
  rw [IsNLGE, feedback, eq_comm]

/-- **Existence and local uniqueness** of the nonlinear equilibrium path. -/
theorem existsUnique_nlge [CompleteSpace E] (h : FeedbackHyp A N b ρ κ) :
    ∃! u, u ∈ closedBall (0 : E) ρ ∧ IsNLGE A N b u := by
  obtain ⟨u, hu, hfix⟩ := h.contraction.exists_fixedPoint
  refine ⟨u, ⟨hu, isNLGE_iff.mpr hfix⟩, fun v ⟨hv, hv'⟩ => ?_⟩
  exact h.contraction.fixedPoint_unique hv hu (isNLGE_iff.mp hv') hfix

/-- **Rounds of feedback converge**: the iterates of `u ↦ b + A u + N u` from
any path in the ball converge to the equilibrium path at rate `(‖A‖ + κ)ⁿ`. -/
theorem feedback_iterate_le (h : FeedbackHyp A N b ρ κ) {u x : E}
    (hu : u ∈ closedBall (0 : E) ρ) (hGE : IsNLGE A N b u) (hx : x ∈ closedBall (0 : E) ρ)
    (n : ℕ) : ‖(feedback A N b)^[n] x - u‖ ≤ (‖A‖ + κ) ^ n * ‖x - u‖ :=
  h.contraction.iterate_dist_le hu (isNLGE_iff.mp hGE) hx n

theorem FeedbackHyp.norm_N_le (h : FeedbackHyp A N b ρ κ) {u : E} (hu : u ∈ closedBall (0 : E) ρ) :
    ‖N u‖ ≤ κ * ‖u‖ := by
  have := h.N_lip u hu 0 (h.contraction.zero_mem)
  rwa [h.N_zero, sub_zero, sub_zero] at this

/-- Size of the nonlinear path: `‖u‖ ≤ ‖b‖ / (1 - ‖A‖ - κ)`. -/
theorem norm_nlge_le (h : FeedbackHyp A N b ρ κ) {u : E} (hu : u ∈ closedBall (0 : E) ρ)
    (hGE : IsNLGE A N b u) : ‖u‖ ≤ ‖b‖ / (1 - ‖A‖ - κ) := by
  have hpos : 0 < 1 - ‖A‖ - κ := by linarith [h.small]
  rw [le_div_iff₀ hpos]
  have h1 : ‖u‖ ≤ ‖b‖ + ‖A‖ * ‖u‖ + κ * ‖u‖ := by
    calc ‖u‖ = ‖b + A u + N u‖ := by rw [← hGE]
      _ ≤ ‖b + A u‖ + ‖N u‖ := norm_add_le _ _
      _ ≤ ‖b‖ + ‖A u‖ + ‖N u‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖b‖ + ‖A‖ * ‖u‖ + κ * ‖u‖ := by
        gcongr
        · exact A.le_opNorm u
        · exact h.norm_N_le hu
  nlinarith

/-- The nonlinear path minus the linear one is driven by the nonlinearity:
`‖u - v‖ ≤ ‖N u‖ / (1 - ‖A‖)`. -/
theorem norm_sub_linear_le_N (hA : ‖A‖ < 1) {u v : E} (hGE : IsNLGE A N b u)
    (hlin : PEGE.IsGE A b v) : ‖u - v‖ ≤ ‖N u‖ / (1 - ‖A‖) := by
  have hpos : 0 < 1 - ‖A‖ := by linarith
  rw [le_div_iff₀ hpos]
  have e : u - v = A (u - v) + N u := by
    unfold IsNLGE at hGE
    unfold PEGE.IsGE at hlin
    calc u - v = (b + A u + N u) - (b + A v) := by rw [← hGE, ← hlin]
      _ = A (u - v) + N u := by rw [map_sub]; abel
  have h1 : ‖u - v‖ ≤ ‖A‖ * ‖u - v‖ + ‖N u‖ := by
    calc ‖u - v‖ = ‖A (u - v) + N u‖ := by rw [← e]
      _ ≤ ‖A (u - v)‖ + ‖N u‖ := norm_add_le _ _
      _ ≤ ‖A‖ * ‖u - v‖ + ‖N u‖ := by gcongr; exact A.le_opNorm _
  nlinarith

/-- **Linearization error, first order**: the nonlinear path is within
`κ ‖b‖ / ((1 - ‖A‖)(1 - ‖A‖ - κ))` of the linear GE response. -/
theorem norm_sub_linear_le (h : FeedbackHyp A N b ρ κ) {u v : E}
    (hu : u ∈ closedBall (0 : E) ρ) (hGE : IsNLGE A N b u) (hlin : PEGE.IsGE A b v) :
    ‖u - v‖ ≤ κ * ‖b‖ / ((1 - ‖A‖) * (1 - ‖A‖ - κ)) := by
  have hA : ‖A‖ < 1 := by linarith [h.small, h.κ_nonneg]
  have hp1 : 0 < 1 - ‖A‖ := by linarith
  have hp2 : 0 < 1 - ‖A‖ - κ := by linarith [h.small]
  calc ‖u - v‖ ≤ ‖N u‖ / (1 - ‖A‖) := norm_sub_linear_le_N hA hGE hlin
    _ ≤ κ * (‖b‖ / (1 - ‖A‖ - κ)) / (1 - ‖A‖) := by
        gcongr
        exact (h.norm_N_le hu).trans (by gcongr; exacts [h.κ_nonneg, norm_nlge_le h hu hGE])
    _ = κ * ‖b‖ / ((1 - ‖A‖) * (1 - ‖A‖ - κ)) := by field_simp

/-- **Linearization error, second order**: if the nonlinearity is quadratic on
the ball, `‖N u‖ ≤ M ‖u‖²`, the linear impulse response is accurate to second
order in the shock: `‖u - v‖ ≤ M ‖b‖² / ((1 - ‖A‖)(1 - ‖A‖ - κ)²)`. -/
theorem norm_sub_linear_le_sq (h : FeedbackHyp A N b ρ κ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ u ∈ closedBall (0 : E) ρ, ‖N u‖ ≤ M * ‖u‖ ^ 2) {u v : E}
    (hu : u ∈ closedBall (0 : E) ρ) (hGE : IsNLGE A N b u) (hlin : PEGE.IsGE A b v) :
    ‖u - v‖ ≤ M * ‖b‖ ^ 2 / ((1 - ‖A‖) * (1 - ‖A‖ - κ) ^ 2) := by
  have hA : ‖A‖ < 1 := by linarith [h.small, h.κ_nonneg]
  have hp1 : 0 < 1 - ‖A‖ := by linarith
  have hp2 : 0 < 1 - ‖A‖ - κ := by linarith [h.small]
  calc ‖u - v‖ ≤ ‖N u‖ / (1 - ‖A‖) := norm_sub_linear_le_N hA hGE hlin
    _ ≤ M * (‖b‖ / (1 - ‖A‖ - κ)) ^ 2 / (1 - ‖A‖) := by
        gcongr
        exact (hM u hu).trans (by gcongr; exact norm_nlge_le h hu hGE)
    _ = M * ‖b‖ ^ 2 / ((1 - ‖A‖) * (1 - ‖A‖ - κ) ^ 2) := by field_simp

end Feedback

section Newton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quasi-Newton step with the steady-state Jacobian's inverse `L`:
`u ↦ u - L (H u - b)`. -/
def newton (H : E → E) (L : E →L[ℝ] E) (b : E) (u : E) : E := u - L (H u - b)

/-- Standing hypotheses of the market-clearing form: `H 0 = 0` (steady state),
`J` with two-sided inverse `L`, the remainder `H - J` is `κ`-Lipschitz on the
ball, `q = ‖L‖ κ < 1`, and the first-order path `L b` is small. Any
invertible `J` is allowed; `L b` is the first-order path when `J = DH(0)`. -/
structure NewtonHyp (H : E → E) (J L : E →L[ℝ] E) (b : E) (ρ κ : ℝ) : Prop where
  κ_nonneg : 0 ≤ κ
  H_zero : H 0 = 0
  left_inv : ∀ v, L (J v) = v
  right_inv : ∀ v, J (L v) = v
  R_lip : ∀ u ∈ closedBall (0 : E) ρ, ∀ v ∈ closedBall (0 : E) ρ,
    ‖(H u - J u) - (H v - J v)‖ ≤ κ * ‖u - v‖
  small : ‖L‖ * κ < 1
  shock : ‖L b‖ ≤ (1 - ‖L‖ * κ) * ρ

variable {H : E → E} {J L : E →L[ℝ] E} {b : E} {ρ κ : ℝ}

theorem NewtonHyp.newton_eq (h : NewtonHyp H J L b ρ κ) (u : E) :
    newton H L b u = L b - L (H u - J u) := by
  rw [newton, map_sub, map_sub, h.left_inv]; abel

theorem NewtonHyp.contraction (h : NewtonHyp H J L b ρ κ) :
    IsBallContraction (newton H L b) ρ (‖L‖ * κ) where
  q_nonneg := mul_nonneg (norm_nonneg _) h.κ_nonneg
  q_lt_one := h.small
  lip u hu v hv := by
    rw [h.newton_eq, h.newton_eq, sub_sub_sub_cancel_left, ← map_sub]
    calc ‖L ((H v - J v) - (H u - J u))‖ ≤ ‖L‖ * ‖(H v - J v) - (H u - J u)‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (κ * ‖v - u‖) := by gcongr; exact h.R_lip v hv u hu
      _ = ‖L‖ * κ * ‖u - v‖ := by rw [norm_sub_rev]; ring
  center := by rw [h.newton_eq, h.H_zero, map_zero, sub_zero, map_zero, sub_zero]; exact h.shock

theorem NewtonHyp.newton_fixed_iff (h : NewtonHyp H J L b ρ κ) {u : E} :
    newton H L b u = u ↔ H u = b := by
  rw [newton, sub_eq_self]
  constructor
  · intro h0
    have := congrArg J h0
    rw [h.right_inv, map_zero] at this
    exact sub_eq_zero.mp this
  · intro h0; rw [h0, sub_self, map_zero]

/-- **Existence and local uniqueness** of the market-clearing transition path. -/
theorem existsUnique_path [CompleteSpace E] (h : NewtonHyp H J L b ρ κ) :
    ∃! u, u ∈ closedBall (0 : E) ρ ∧ H u = b := by
  obtain ⟨u, hu, hfix⟩ := h.contraction.exists_fixedPoint
  refine ⟨u, ⟨hu, h.newton_fixed_iff.mp hfix⟩, fun v ⟨hv, hv'⟩ => ?_⟩
  exact h.contraction.fixedPoint_unique hv hu (h.newton_fixed_iff.mpr hv') hfix

/-- **The quasi-Newton solver converges** at rate `(‖L‖ κ)ⁿ` from any path in
the ball. -/
theorem newton_iterate_le (h : NewtonHyp H J L b ρ κ) {u x : E}
    (hu : u ∈ closedBall (0 : E) ρ) (hH : H u = b) (hx : x ∈ closedBall (0 : E) ρ) (n : ℕ) :
    ‖(newton H L b)^[n] x - u‖ ≤ (‖L‖ * κ) ^ n * ‖x - u‖ :=
  h.contraction.iterate_dist_le hu (h.newton_fixed_iff.mpr hH) hx n

theorem NewtonHyp.norm_sub_first_order_le_R (h : NewtonHyp H J L b ρ κ) {u : E}
    (hH : H u = b) : ‖u - L b‖ ≤ ‖L‖ * ‖H u - J u‖ := by
  have hfix := h.newton_fixed_iff.mpr hH
  rw [h.newton_eq] at hfix
  have : u - L b = -L (H u - J u) := by
    conv_lhs => rw [← hfix]
    abel
  rw [this, norm_neg]
  exact L.le_opNorm _

theorem NewtonHyp.norm_path_le (h : NewtonHyp H J L b ρ κ) {u : E}
    (hu : u ∈ closedBall (0 : E) ρ) (hH : H u = b) : ‖u‖ ≤ ‖L b‖ / (1 - ‖L‖ * κ) := by
  have hpos : 0 < 1 - ‖L‖ * κ := by linarith [h.small]
  rw [le_div_iff₀ hpos]
  have hR : ‖H u - J u‖ ≤ κ * ‖u‖ := by
    have := h.R_lip u hu 0 h.contraction.zero_mem
    rwa [h.H_zero, map_zero, sub_zero, sub_zero, sub_zero] at this
  have h1 : ‖u‖ ≤ ‖L b‖ + ‖L‖ * (κ * ‖u‖) := by
    calc ‖u‖ = ‖(u - L b) + L b‖ := by rw [sub_add_cancel]
      _ ≤ ‖u - L b‖ + ‖L b‖ := norm_add_le _ _
      _ ≤ ‖L‖ * ‖H u - J u‖ + ‖L b‖ := by gcongr; exact h.norm_sub_first_order_le_R hH
      _ ≤ ‖L‖ * (κ * ‖u‖) + ‖L b‖ := by gcongr
      _ = ‖L b‖ + ‖L‖ * (κ * ‖u‖) := by ring
  nlinarith

/-- **First-order accuracy**: the path is within `q ‖L b‖ / (1 - q)` of the
first-order (sequence-space Jacobian) path `L b`, where `q = ‖L‖ κ`. -/
theorem norm_sub_first_order_le (h : NewtonHyp H J L b ρ κ) {u : E}
    (hu : u ∈ closedBall (0 : E) ρ) (hH : H u = b) :
    ‖u - L b‖ ≤ ‖L‖ * κ * ‖L b‖ / (1 - ‖L‖ * κ) := by
  have hpos : 0 < 1 - ‖L‖ * κ := by linarith [h.small]
  have hR : ‖H u - J u‖ ≤ κ * ‖u‖ := by
    have := h.R_lip u hu 0 h.contraction.zero_mem
    rwa [h.H_zero, map_zero, sub_zero, sub_zero, sub_zero] at this
  calc ‖u - L b‖ ≤ ‖L‖ * ‖H u - J u‖ := h.norm_sub_first_order_le_R hH
    _ ≤ ‖L‖ * (κ * (‖L b‖ / (1 - ‖L‖ * κ))) := by
        gcongr
        exact hR.trans (by gcongr; exacts [h.κ_nonneg, h.norm_path_le hu hH])
    _ = ‖L‖ * κ * ‖L b‖ / (1 - ‖L‖ * κ) := by ring

/-- **Second-order accuracy**: if the remainder is quadratic on the ball,
`‖H u - J u‖ ≤ M ‖u‖²`, the first-order path `L b` is within
`‖L‖ M ‖L b‖² / (1 - q)²`. -/
theorem norm_sub_first_order_le_sq (h : NewtonHyp H J L b ρ κ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ u ∈ closedBall (0 : E) ρ, ‖H u - J u‖ ≤ M * ‖u‖ ^ 2) {u : E}
    (hu : u ∈ closedBall (0 : E) ρ) (hH : H u = b) :
    ‖u - L b‖ ≤ ‖L‖ * M * ‖L b‖ ^ 2 / (1 - ‖L‖ * κ) ^ 2 := by
  have hpos : 0 < 1 - ‖L‖ * κ := by linarith [h.small]
  calc ‖u - L b‖ ≤ ‖L‖ * ‖H u - J u‖ := h.norm_sub_first_order_le_R hH
    _ ≤ ‖L‖ * (M * (‖L b‖ / (1 - ‖L‖ * κ)) ^ 2) := by
        gcongr
        exact (hM u hu).trans (by gcongr; exact h.norm_path_le hu hH)
    _ = ‖L‖ * M * ‖L b‖ ^ 2 / (1 - ‖L‖ * κ) ^ 2 := by field_simp

end Newton

section Example

/-- Static feedback `A = ½` on bounded paths. -/
def exA : (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ) := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _

/-- Quadratic nonlinearity `N u = u² / 8` (period by period). -/
def exN (u : ℕ →ᵇ ℝ) : ℕ →ᵇ ℝ := (1 / 8 : ℝ) • (u * u)

theorem exA_norm : ‖exA‖ ≤ 1 / 2 := by
  unfold exA
  have h1 := ContinuousLinearMap.opNorm_smul_le (1 / 2 : ℝ) (ContinuousLinearMap.id ℝ (ℕ →ᵇ ℝ))
  have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℕ →ᵇ ℝ)
  rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
  nlinarith

theorem exN_lip : ∀ u ∈ closedBall (0 : ℕ →ᵇ ℝ) 1, ∀ v ∈ closedBall (0 : ℕ →ᵇ ℝ) 1,
    ‖exN u - exN v‖ ≤ 1 / 4 * ‖u - v‖ := by
  intro u hu v hv
  rw [mem_closedBall, dist_zero_right] at hu hv
  have e : exN u - exN v = (1 / 8 : ℝ) • ((u + v) * (u - v)) := by
    rw [← mul_self_sub_mul_self]
    ext n
    simp [exN]
    ring
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  have h1 : ‖(u + v) * (u - v)‖ ≤ ‖u + v‖ * ‖u - v‖ := norm_mul_le _ _
  have h2 : ‖u + v‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  have h3 : ‖(u + v) * (u - v)‖ ≤ 2 * ‖u - v‖ :=
    h1.trans (by gcongr)
  linarith

/-- **Non-vacuity.** In the example (`A = ½`, `N u = u²/8`, `ρ = 1`,
`κ = 1/4`) every shock with `‖b‖ ≤ 1/4` satisfies the hypotheses of the
feedback form. -/
theorem example_hyp {b : ℕ →ᵇ ℝ} (hb : ‖b‖ ≤ 1 / 4) : FeedbackHyp exA exN b 1 (1 / 4) where
  κ_nonneg := by norm_num
  small := by linarith [exA_norm]
  N_zero := by simp [exN]
  N_lip := exN_lip
  shock := by linarith [exA_norm]

theorem example_existsUnique {b : ℕ →ᵇ ℝ} (hb : ‖b‖ ≤ 1 / 4) :
    ∃! u, u ∈ closedBall (0 : ℕ →ᵇ ℝ) 1 ∧ IsNLGE exA exN b u :=
  existsUnique_nlge (example_hyp hb)

/-- In the example, for a nonzero shock the nonlinear equilibrium path is not
a linear GE response: the nonlinearity matters. -/
theorem example_ne_linear {b u : ℕ →ᵇ ℝ} (hb : b ≠ 0) (hGE : IsNLGE exA exN b u) :
    ¬ PEGE.IsGE exA b u := by
  intro hlin
  have hN : exN u = 0 := by
    have h1 := hGE
    unfold IsNLGE at h1
    unfold PEGE.IsGE at hlin
    have : b + exA u + exN u = b + exA u := by rw [← h1, ← hlin]
    simpa using this
  have hu : u = 0 := by
    ext n
    have := congrArg (fun f : ℕ →ᵇ ℝ => f n) hN
    simp [exN] at this
    simp only [FunLike.coe_zero, Pi.zero_apply]
    nlinarith [sq_nonneg (u n)]
  apply hb
  unfold PEGE.IsGE at hlin
  rw [hu, map_zero, add_zero] at hlin
  exact hlin.symm

/-- The example in market-clearing form: `H u = u - A u - N u`, with
steady-state Jacobian `J = ½` and inverse `L = 2`. -/
def exH (u : ℕ →ᵇ ℝ) : ℕ →ᵇ ℝ := u - exA u - exN u

def exJ : (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ) := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _

def exL : (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ) := (2 : ℝ) • ContinuousLinearMap.id ℝ _

theorem exL_norm : ‖exL‖ ≤ 2 := by
  unfold exL
  have h1 := ContinuousLinearMap.opNorm_smul_le (2 : ℝ) (ContinuousLinearMap.id ℝ (ℕ →ᵇ ℝ))
  have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℕ →ᵇ ℝ)
  rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  nlinarith

/-- Market clearing `H u = b` in the example is the feedback equation. -/
theorem example_clear_iff {b u : ℕ →ᵇ ℝ} : exH u = b ↔ IsNLGE exA exN b u := by
  unfold exH IsNLGE
  constructor
  · intro h; rw [← h]; abel
  · intro h; rw [sub_sub, sub_eq_iff_eq_add, ← add_assoc]; exact h

/-- **Non-vacuity of the market-clearing form.** The example satisfies its
hypotheses with `ρ = 1`, `κ = 1/4` (so `q = ‖L‖ κ ≤ 1/2`) for every shock
with `‖b‖ ≤ 1/4`. -/
theorem example_newtonHyp {b : ℕ →ᵇ ℝ} (hb : ‖b‖ ≤ 1 / 4) :
    NewtonHyp exH exJ exL b 1 (1 / 4) where
  κ_nonneg := by norm_num
  H_zero := by simp [exH, exN]
  left_inv v := by simp [exL, exJ, smul_smul]
  right_inv v := by simp [exL, exJ, smul_smul]
  R_lip u hu v hv := by
    have e : ∀ w, exH w - exJ w = -exN w := fun w => by
      simp only [exH, exA, exJ]
      ext n
      simp
      ring
    rw [e, e, neg_sub_neg, norm_sub_rev]
    exact exN_lip u hu v hv
  small := by nlinarith [exL_norm]
  shock := by
    have h1 : ‖exL b‖ ≤ ‖exL‖ * ‖b‖ := exL.le_opNorm b
    have h2 := exL_norm
    have h3 : 0 ≤ ‖exL‖ := exL.opNorm_nonneg
    have h4 : 0 ≤ ‖b‖ := norm_nonneg _
    nlinarith

/-- The example's nonlinearity is quadratic: `‖N u‖ ≤ ‖u‖² / 8`. -/
theorem example_N_quadratic (u : ℕ →ᵇ ℝ) : ‖exN u‖ ≤ 1 / 8 * ‖u‖ ^ 2 := by
  unfold exN
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), sq]
  gcongr
  exact norm_mul_le _ _

/-- The example's market-clearing remainder is quadratic:
`‖H u - J u‖ ≤ ‖u‖² / 8`. -/
theorem example_R_quadratic (u : ℕ →ᵇ ℝ) : ‖exH u - exJ u‖ ≤ 1 / 8 * ‖u‖ ^ 2 := by
  have e : exH u - exJ u = -exN u := by
    simp only [exH, exA, exJ]
    ext n
    simp
    ring
  rw [e, norm_neg]
  exact example_N_quadratic u

end Example

end TransPath
end Econ
