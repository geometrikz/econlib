/-
# Partial versus general equilibrium (bridge B4)

How a partial-equilibrium (PE) effect relates to the general-equilibrium (GE)
effect, which also includes the feedback from the aggregates, in a linear
(first-order) model. The PE/GE vocabulary follows the sequence-space
literature: Auclert, Bardóczy, Rognlie and Straub (2021), "Using the
Sequence-Space Jacobian to Solve and Estimate Heterogeneous-Agent Models",
Econometrica; Auclert, Rognlie and Straub (2024), "The Intertemporal Keynesian
Cross", JPE; Kaplan, Moll and Violante (2018), AER (direct versus indirect
effects). The cross-section part follows the "missing intercept" discussion
in Nakamura and Steinsson (2014, AER; 2018, JEP) and Wolf (2023, AER).

**Setting.** The response `u` of the aggregates (a whole path, so `u` lives
in a Banach space `E` such as `ℓ^∞`) satisfies `u = b + A u` (`IsGE`). Here
`b` is the PE impulse: the response of the aggregates when the aggregates
that enter the feedback are held at their steady-state values; `A` is the
feedback from those aggregates. Which variables are "held fixed" is a
modelling choice: the split of a GE system into `b` and `A` is not unique, and
"PE effect" is relative to it. In the intertemporal Keynesian cross
(`Macro/IKC`) with spending `dG` and taxes `dT`, `b = dG - M dT` and `A = M`
(the iMPC matrix).

**Results.**
* `isGE_iff`: `u` is a GE response iff `(1 - A) u = b`;
  `existsUnique_isGE_of_isUnit`: unique whenever `1 - A` is invertible.
* `existsUnique_isGE`, `isGE_iff_eq_tsum`: if `‖A‖ < 1`, the GE response is
  the Neumann series `u = ∑ₙ Aⁿ b`: the PE impulse plus first-round,
  second-round, … feedback.
* `norm_pe_le_of_isGE` (any `A`): `‖b‖ ≤ (1 + ‖A‖) ‖u‖`; `norm_le_of_isGE`
  and `norm_sub_le_of_isGE` (`‖A‖ < 1`): `‖u‖ ≤ ‖b‖ / (1 - ‖A‖)` and the PE
  error `‖u - b‖ ≤ ‖A‖ ‖b‖ / (1 - ‖A‖)`. So the PE effect is a good
  approximation whenever the feedback is small in norm (it can also be exact
  with large feedback, see the next item).
* `isGE_eq_self_iff`, `isGE_self_of_map_eq_zero`: PE equals GE iff the
  feedback annihilates the response; `A b = 0` makes `b` itself a GE response
  (the unique one when `1 - A` is invertible).
* `le_of_isGE`, `isGE_mono`: in an ordered Banach space with closed order and
  a positive feedback with `‖A‖ < 1` (strategic complementarity), the GE
  effect of a nonnegative PE impulse is at least the PE effect
  (amplification), and the GE response is monotone in the PE impulse.
* `smul_isGE`, `isPositive_smul`: the static multiplier `b / (1 - μ)`; it
  meets the hypotheses of the contraction and order results when `0 ≤ μ < 1`.
* `one_le_norm_of_invariant`: **limit of the contraction results.** If a
  nonzero functional `φ` is invariant, `φ ∘ A = φ`, then `‖A‖ ≥ 1`. The
  present-value budget of households in the intertemporal Keynesian cross,
  `qᵀ M = qᵀ`, is exactly such an invariance, so the contraction results do
  **not** apply to ARS's full iMPC matrix (consistent with
  `IKC.not_isUnit_of_pv`). `map_pe_eq_zero_of_invariant`: under such an
  invariance a GE response exists only if `φ b = 0` (the government's
  present-value budget), so for `φ ≠ 0`, `1 - A` is not invertible either
  (`not_isUnit_one_sub_of_invariant`). Static MPCs
  `0 ≤ μ < 1` satisfy the contraction results; truncated iMPC matrices typically
  have `1 - M` invertible (`existsUnique_isGE_of_isUnit`) but need not have
  `‖M‖ < 1` in the sup norm.
* **Missing intercept.** Unit-level responses `x_j = ε z_j + γ Z`: a common
  elasticity `ε` to own exposure `z_j`, plus a GE term `γ Z` common to all units
  (no spillovers across units; the analogue of `A u` above). Cross-sectional
  differences, and in particular the OLS slope of `x` on `z`, equal `ε`
  whatever `γ` (`crossSection_diff`, `crossSection_slope`); the aggregate
  (mean) response is `ε z̄ + γ Z` (`mean_response`).
  `crossSection_not_identified`: every aggregate effect is consistent with the
  same cross-sectional differences. The data here are the within-period
  differences, i.e. after time fixed effects, as in regional designs: the
  levels also move with other aggregate shocks and policy, which absorb the
  common term. So relative (cross-sectional) estimates alone do not determine
  the aggregate effect; a model of the GE term or additional aggregate evidence
  (as in Wolf's demand-equivalence approach) is needed.

**Deviations.** Linear model with the feedback operator taken as primitive;
nonlinear GE and the derivation of `A` from micro blocks are not covered.
Sequence-space methods solve `(1 - A) u = b` directly rather than by iterating
a contraction; `‖A‖ < 1` is only a sufficient condition (spectral-radius
conditions are not formalized here).
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section

namespace Econ
namespace PEGE

open Finset

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `u` is the general-equilibrium response to the partial-equilibrium impulse
`b` under the feedback `A`: `u = b + A u`. -/
def IsGE (A : E →L[ℝ] E) (b u : E) : Prop := u = b + A u

theorem isGE_iff (A : E →L[ℝ] E) (b u : E) : IsGE A b u ↔ (1 - A) u = b := by
  rw [show (1 - A) u = u - A u from rfl, sub_eq_iff_eq_add]; rfl

/-- PE and GE coincide exactly when the feedback annihilates the GE response. -/
theorem isGE_eq_self_iff (A : E →L[ℝ] E) {b u : E} (h : IsGE A b u) : u = b ↔ A u = 0 := by
  constructor
  · intro hub
    have := h
    rw [IsGE, ← hub] at this
    simpa using this
  · intro hA; rw [h, hA, add_zero]

/-- If the feedback annihilates the PE impulse, PE and GE coincide. -/
theorem isGE_self_of_map_eq_zero {A : E →L[ℝ] E} {b : E} (h : A b = 0) : IsGE A b b := by
  unfold IsGE; rw [h, add_zero]

/-- **Invariance restricts the PE impulse.** If a continuous linear functional
is invariant under the feedback, `φ ∘ A = φ` (e.g. the households'
present-value budget `qᵀ M = qᵀ`), a GE response exists only if `φ b = 0`
(e.g. the government's present-value budget). -/
theorem map_pe_eq_zero_of_invariant {A : E →L[ℝ] E} (φ : E →L[ℝ] ℝ) (h : φ.comp A = φ)
    {b u : E} (hu : IsGE A b u) : φ b = 0 := by
  have h1 : φ u = φ b + φ (A u) := by conv_lhs => rw [hu]
                                      exact map_add φ _ _
  have h2 : φ (A u) = φ u := congrArg (fun ψ : E →L[ℝ] ℝ => ψ u) h
  linarith

/-- Existence and uniqueness of the GE response whenever `1 - A` is invertible. -/
theorem existsUnique_isGE_of_isUnit {A : E →L[ℝ] E} (hA : IsUnit (1 - A)) (b : E) :
    ∃! u, IsGE A b u := by
  rcases hA with ⟨U, hU⟩
  refine ⟨(↑U⁻¹ : E →L[ℝ] E) b, ?_, fun v hv => ?_⟩
  · show IsGE A b _
    rw [isGE_iff, ← hU]
    change ((U : E →L[ℝ] E) * ↑U⁻¹) b = b
    rw [U.mul_inv]; rfl
  · have hv' : IsGE A b v := hv
    rw [isGE_iff, ← hU] at hv'
    have hv := hv'
    rw [← hv]
    change v = ((↑U⁻¹ : E →L[ℝ] E) * ↑U) v
    rw [U.inv_mul]; rfl

/-- Upper bound: `‖u‖ ≤ ‖b‖ / (1 - ‖A‖)`. -/
theorem norm_le_of_isGE {A : E →L[ℝ] E} (hA : ‖A‖ < 1) {b u : E} (h : IsGE A b u) :
    ‖u‖ ≤ ‖b‖ / (1 - ‖A‖) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : ‖u‖ ≤ ‖b‖ + ‖A‖ * ‖u‖ := by
    calc ‖u‖ = ‖b + A u‖ := by rw [← h]
      _ ≤ ‖b‖ + ‖A u‖ := norm_add_le _ _
      _ ≤ ‖b‖ + ‖A‖ * ‖u‖ := by gcongr; exact A.le_opNorm u
  nlinarith

/-- Lower bound, valid for any feedback: `‖b‖ ≤ (1 + ‖A‖) ‖u‖`. -/
theorem norm_pe_le_of_isGE {A : E →L[ℝ] E} {b u : E} (h : IsGE A b u) :
    ‖b‖ ≤ (1 + ‖A‖) * ‖u‖ := by
  have hb : b = u - A u := eq_sub_of_add_eq h.symm
  calc ‖b‖ = ‖u - A u‖ := by rw [← hb]
    _ ≤ ‖u‖ + ‖A u‖ := norm_sub_le _ _
    _ ≤ ‖u‖ + ‖A‖ * ‖u‖ := by gcongr; exact A.le_opNorm u
    _ = (1 + ‖A‖) * ‖u‖ := by ring

/-- The PE error: `‖u - b‖ ≤ ‖A‖ ‖b‖ / (1 - ‖A‖)`. -/
theorem norm_sub_le_of_isGE {A : E →L[ℝ] E} (hA : ‖A‖ < 1) {b u : E} (h : IsGE A b u) :
    ‖u - b‖ ≤ ‖A‖ * ‖b‖ / (1 - ‖A‖) := by
  have h1 : u - b = A u := sub_eq_of_eq_add' h
  rw [h1, mul_div_assoc]
  exact (A.le_opNorm u).trans (mul_le_mul_of_nonneg_left (norm_le_of_isGE hA h) (norm_nonneg _))

/-- Uniqueness of the GE response under a contractive feedback. -/
theorem isGE_unique {A : E →L[ℝ] E} (hA : ‖A‖ < 1) {b u v : E} (hu : IsGE A b u)
    (hv : IsGE A b v) : u = v := by
  have h : IsGE A 0 (u - v) := by
    unfold IsGE at *; rw [map_sub, zero_add]; conv_lhs => rw [hu, hv]
    abel
  have := norm_le_of_isGE hA h
  rw [norm_zero, zero_div] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

/-- Under a nonzero invariant functional, `1 - A` is not invertible: the GE
response is not determined for every PE impulse. -/
theorem not_isUnit_one_sub_of_invariant {A : E →L[ℝ] E} (φ : E →L[ℝ] ℝ) (hφ : φ ≠ 0)
    (h : φ.comp A = φ) : ¬ IsUnit (1 - A) := by
  intro hU
  apply hφ
  refine ContinuousLinearMap.ext fun b => ?_
  obtain ⟨u, hu, -⟩ := existsUnique_isGE_of_isUnit hU b
  exact map_pe_eq_zero_of_invariant φ h hu

variable [CompleteSpace E]

/-- **Neumann series.** Under a contractive feedback, the GE response is the PE
impulse plus all rounds of feedback, `u = ∑ₙ Aⁿ b`. -/
theorem isGE_tsum {A : E →L[ℝ] E} (hA : ‖A‖ < 1) (b : E) :
    IsGE A b (∑' n : ℕ, (A ^ n) b) := by
  have hs := summable_geometric_of_norm_lt_one hA
  have hev : ∀ S : E →L[ℝ] E, S b = (ContinuousLinearMap.apply ℝ E b) S := fun _ => rfl
  have key : (∑' n : ℕ, A ^ n) = 1 + A * ∑' n : ℕ, A ^ n := by
    have := mul_neg_geom_series A hA
    rw [sub_mul, one_mul] at this
    rw [← this]; abel
  have htsum : (∑' n : ℕ, (A ^ n) b) = (∑' n : ℕ, A ^ n) b := by
    rw [hev, ContinuousLinearMap.map_tsum _ hs]; rfl
  unfold IsGE
  rw [htsum]
  conv_lhs => rw [key]
  rfl

/-- **Existence and uniqueness of the GE response** under a contractive
feedback. -/
theorem existsUnique_isGE {A : E →L[ℝ] E} (hA : ‖A‖ < 1) (b : E) : ∃! u, IsGE A b u :=
  ⟨_, isGE_tsum hA b, fun _ hv => isGE_unique hA hv (isGE_tsum hA b)⟩

/-- **Invariance rules out contraction.** If a nonzero continuous linear
functional is invariant under the feedback, `φ ∘ A = φ` (e.g. a present-value
budget `qᵀ M = qᵀ`), then `‖A‖ ≥ 1`. -/
theorem one_le_norm_of_invariant {A : E →L[ℝ] E} (φ : E →L[ℝ] ℝ) (hφ : φ ≠ 0)
    (h : φ.comp A = φ) : 1 ≤ ‖A‖ := by
  by_contra hlt'
  have hlt : ‖A‖ < 1 := lt_of_not_ge hlt'
  apply hφ
  refine ContinuousLinearMap.ext fun b => ?_
  obtain ⟨u, hu, -⟩ := existsUnique_isGE hlt b
  have h1 : φ u = φ b + φ (A u) := by conv_lhs => rw [hu]
                                      exact map_add φ _ _
  have h2 : φ (A u) = φ u := congrArg (fun ψ : E →L[ℝ] ℝ => ψ u) h
  show φ b = 0
  linarith

theorem isGE_iff_eq_tsum {A : E →L[ℝ] E} (hA : ‖A‖ < 1) (b u : E) :
    IsGE A b u ↔ u = ∑' n : ℕ, (A ^ n) b :=
  ⟨fun h => isGE_unique hA h (isGE_tsum hA b), fun h => h ▸ isGE_tsum hA b⟩

omit [CompleteSpace E] in
/-- **Static multiplier (example).** With scalar feedback `A = μ • 1`
(a static MPC `μ ≠ 1`), the GE response is `b / (1 - μ)`. -/
theorem smul_isGE {μ : ℝ} (hμ : μ ≠ 1) (b : E) :
    IsGE (μ • (1 : E →L[ℝ] E)) b ((1 - μ)⁻¹ • b) := by
  have h1 : (1 - μ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ)
  show (1 - μ)⁻¹ • b = b + μ • ((1 - μ)⁻¹ • b)
  match_scalars
  field_simp
  ring

end Banach

section Order

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [PartialOrder E] [IsOrderedAddMonoid E] [OrderClosedTopology E]

/-- A positive feedback operator maps nonnegative vectors to nonnegative ones. -/
def IsPositive (A : E →L[ℝ] E) : Prop := ∀ v, 0 ≤ v → 0 ≤ A v

omit [CompleteSpace E] [IsOrderedAddMonoid E] [OrderClosedTopology E] in
theorem IsPositive.pow {A : E →L[ℝ] E} (hA : IsPositive A) (n : ℕ) : IsPositive (A ^ n) := by
  induction n with
  | zero => intro v hv; simpa using hv
  | succ n ih => intro v hv; rw [pow_succ]; exact ih _ (hA v hv)

omit [PartialOrder E] [IsOrderedAddMonoid E] [OrderClosedTopology E] in
theorem summable_pow_apply {A : E →L[ℝ] E} (hA : ‖A‖ < 1) (b : E) :
    Summable (fun n : ℕ => (A ^ n) b) :=
  (ContinuousLinearMap.apply ℝ E b).summable (summable_geometric_of_norm_lt_one hA)

/-- **Amplification.** With a positive contractive feedback, the GE effect of a
nonnegative PE impulse is at least the PE effect. -/
theorem le_of_isGE {A : E →L[ℝ] E} (hA : ‖A‖ < 1) (hpos : IsPositive A) {b u : E}
    (hb : 0 ≤ b) (h : IsGE A b u) : b ≤ u := by
  rw [(isGE_iff_eq_tsum hA b u).mp h]
  have := (summable_pow_apply hA b).le_tsum 0 (fun j _ => hpos.pow j b hb)
  simpa using this

/-- **Monotone comparative statics.** With a positive contractive feedback,
the GE response is monotone in the PE impulse. -/
theorem isGE_mono {A : E →L[ℝ] E} (hA : ‖A‖ < 1) (hpos : IsPositive A) {b b' u u' : E}
    (hbb : b ≤ b') (h : IsGE A b u) (h' : IsGE A b' u') : u ≤ u' := by
  have hd : IsGE A (b' - b) (u' - u) := by
    unfold IsGE at *; rw [map_sub]; conv_lhs => rw [h, h']
    abel
  exact sub_nonneg.mp (le_trans (sub_nonneg.mpr hbb) (le_of_isGE hA hpos (sub_nonneg.mpr hbb) hd))

omit [CompleteSpace E] [IsOrderedAddMonoid E] [OrderClosedTopology E] in
/-- Nonnegative scalar feedback is positive (example: `0 ≤ μ < 1` satisfies
the hypotheses of `le_of_isGE`). -/
theorem isPositive_smul {μ : ℝ} (hμ : 0 ≤ μ) [PosSMulMono ℝ E] :
    IsPositive (μ • (1 : E →L[ℝ] E)) := fun _ hv => smul_nonneg hμ hv

end Order

section CrossSection

variable {J : Type*} [Fintype J]

/-- Cross-sectional mean. -/
def mean (x : J → ℝ) : ℝ := (∑ j, x j) / Fintype.card J

/-- Cross-sectional covariance (population, equal weights). -/
def cov (x y : J → ℝ) : ℝ := mean (fun j => (x j - mean x) * (y j - mean y))

/-- OLS slope of `x` on `z` (with intercept) across units. -/
def slope (z x : J → ℝ) : ℝ := cov z x / cov z z

/-- Unit-level responses: own exposure `z j` with a micro elasticity `ε`
common to all units, plus a general-equilibrium term `γ Z` common to all
units (no cross-unit spillovers). -/
def response (ε γ Z : ℝ) (z : J → ℝ) : J → ℝ := fun j => ε * z j + γ * Z

theorem mean_add_const [Nonempty J] (x : J → ℝ) (c : ℝ) :
    mean (fun j => x j + c) = mean x + c := by
  have hJ : (Fintype.card J : ℝ) ≠ 0 := by positivity
  unfold mean; rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]; field_simp

theorem mean_const_mul (x : J → ℝ) (c : ℝ) : mean (fun j => c * x j) = c * mean x := by
  unfold mean; rw [← mul_sum]; ring

omit [Fintype J] in
/-- Cross-sectional differences identify `ε` and do not depend on the GE term. -/
theorem crossSection_diff (ε γ Z : ℝ) (z : J → ℝ) (i j : J) :
    response ε γ Z z i - response ε γ Z z j = ε * (z i - z j) := by
  unfold response; ring

/-- **The cross-sectional OLS slope recovers the micro elasticity `ε`,
whatever the GE term `γ Z`.** -/
theorem crossSection_slope [Nonempty J] (ε γ Z : ℝ) (z : J → ℝ) (hz : cov z z ≠ 0) :
    slope z (response ε γ Z z) = ε := by
  have hm : mean (response ε γ Z z) = ε * mean z + γ * Z := by
    unfold response; rw [mean_add_const (fun j => ε * z j), mean_const_mul]
  have hc : cov z (response ε γ Z z) = ε * cov z z := by
    unfold cov; rw [hm, ← mean_const_mul (fun j => (z j - mean z) * (z j - mean z)) ε]; congr 1; funext j; unfold response; ring
  unfold slope; rw [hc]; field_simp

/-- The aggregate (mean) response: micro effect on the mean exposure plus the
GE term. -/
theorem mean_response [Nonempty J] (ε γ Z : ℝ) (z : J → ℝ) :
    mean (response ε γ Z z) = ε * mean z + γ * Z := by
  unfold response; rw [mean_add_const (fun j => ε * z j), mean_const_mul]

/-- **Missing intercept: cross-sectional differences do not identify the
aggregate effect.** Given a nonzero aggregate shock `Z`, for every candidate
aggregate effect `T` there is a GE coefficient `γ'` such that the model
`(ε, γ')` produces exactly the same cross-sectional differences (hence the
same OLS slope) as `(ε, γ)` but has mean response `T`. The observed data here
are the differences (data after time fixed effects); the common level is
taken to be confounded with other aggregate shocks. -/
theorem crossSection_not_identified [Nonempty J] (ε γ Z : ℝ) (z : J → ℝ) (hZ : Z ≠ 0)
    (T : ℝ) : ∃ γ' : ℝ,
      (∀ i j, response ε γ' Z z i - response ε γ' Z z j =
        response ε γ Z z i - response ε γ Z z j) ∧
      (cov z z ≠ 0 → slope z (response ε γ' Z z) = slope z (response ε γ Z z)) ∧
      mean (response ε γ' Z z) = T := by
  refine ⟨(T - ε * mean z) / Z, fun i j => by rw [crossSection_diff, crossSection_diff],
    fun hz => by rw [crossSection_slope _ _ _ _ hz, crossSection_slope _ _ _ _ hz], ?_⟩
  rw [mean_response]; field_simp; ring

end CrossSection

end PEGE
end Econ
