/-
# The intertemporal Keynesian cross as a PE/GE system

Links `Macro/IKC` (the intertemporal Keynesian cross of Auclert, Rognlie and
Straub 2024) to the abstract partial/general-equilibrium framework of
`Bridges/Equilibrium/PartialGeneral`, and re-derives the cross's structural
facts from the abstract theorems.

**Dictionary.** With the iMPC matrix `M` acting on paths `ι → ℝ` (sup norm),
the cross `dY = dG + M (dY - dT)` is the GE system `u = b + A u` with PE
impulse `b = dG - M dT` (spending plus the direct consumption response to
taxes, holding income fixed) and feedback `A = M` (`isEq_iff_isGE`). The
households' present-value budget `qᵀ M = qᵀ` is invariance of the functional
`v ↦ q ⬝ᵥ v` (`pv_invariant`).

**Results.**
* `pv_budget_of_isEq`: the abstract `map_pe_eq_zero_of_invariant` gives back
  `IKC.pv_budget` (same statement, proved through the abstract theory): a GE response exists only if `q ⬝ᵥ dG = q ⬝ᵥ dT`.
* `one_le_norm_iMPC`: under the PV condition with `q ≠ 0`, the feedback has
  operator norm at least one, so the contraction results of
  `PartialGeneral` (Neumann series, the upper bounds, amplification) do not
  apply (the lower bound `norm_pe_le_of_isGE` needs no contraction).
* `not_isUnit_iMPC`, `not_isUnit_det_of_pv`: `1 - M` is not invertible as an
  operator, and hence (`isUnit_iff_det`) its determinant is not a unit: this
  re-derives `IKC.not_isUnit_of_pv` from the abstract
  `not_isUnit_one_sub_of_invariant`.
* `existsUnique_of_det`: when `det (1 - M)` is a unit (e.g. static MPCs
  `μ ≠ 1`, `IKC.static_isUnit`; truncated iMPC matrices typically), the abstract `existsUnique_isGE_of_isUnit` gives back
  `IKC.existsUnique_eq`.
* `isPositive_iMPC`: nonnegative iMPCs give an order-preserving
  (`PEGE.IsPositive`) feedback operator. Note that `le_of_isGE` also needs
  `‖M‖ < 1`, which never holds for a PV-consistent `M` with `q ≠ 0`
  (`one_le_norm_iMPC`).

**Scope.** Finite horizon (`ι` finite), as in `Macro/IKC`.
-/
module

public import EconLean.Macro.IKC
public import EconLean.Bridges.Equilibrium.PartialGeneral
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

namespace Econ
namespace IKC

open Matrix PEGE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The iMPC matrix as a continuous linear operator on paths. -/
def iMPCMap (M : Matrix ι ι ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' M)

theorem iMPCMap_apply (M : Matrix ι ι ℝ) (v : ι → ℝ) : iMPCMap M v = M *ᵥ v := by
  simp [iMPCMap]

/-- The present-value functional `v ↦ q ⬝ᵥ v`. -/
def pvFun (q : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, q i • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)

omit [DecidableEq ι] in
theorem pvFun_apply (q v : ι → ℝ) : pvFun q v = q ⬝ᵥ v := by
  simp [pvFun, dotProduct]

theorem pvFun_ne_zero {q : ι → ℝ} (hq : q ≠ 0) : pvFun q ≠ 0 := by
  intro h
  apply hq
  funext i
  have := congrArg (fun φ : (ι → ℝ) →L[ℝ] ℝ => φ (Pi.single i 1)) h
  simpa [pvFun_apply, dotProduct_single] using this

/-- **Dictionary.** The intertemporal Keynesian cross is the GE system with
PE impulse `dG - M dT` and feedback `M`. -/
theorem isEq_iff_isGE (M : Matrix ι ι ℝ) (dG dT dY : ι → ℝ) :
    IsEq M dG dT dY ↔ IsGE (iMPCMap M) (dG - M *ᵥ dT) dY := by
  unfold IsEq IsGE
  rw [iMPCMap_apply, mulVec_sub]
  constructor <;> intro h <;> (conv_lhs => rw [h]) <;> abel

/-- The households' present-value budget is invariance of the PV functional. -/
theorem pv_invariant (M : Matrix ι ι ℝ) {q : ι → ℝ} (hq : q ᵥ* M = q) :
    (pvFun q).comp (iMPCMap M) = pvFun q := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, pvFun_apply, iMPCMap_apply, dotProduct_mulVec, hq]

/-- **The PV budget, from the abstract theory.** -/
theorem pv_budget_of_isEq (M : Matrix ι ι ℝ) {q : ι → ℝ} (hq : q ᵥ* M = q)
    {dG dT dY : ι → ℝ} (h : IsEq M dG dT dY) : q ⬝ᵥ dG = q ⬝ᵥ dT := by
  have := map_pe_eq_zero_of_invariant (pvFun q) (pv_invariant M hq)
    ((isEq_iff_isGE M dG dT dY).1 h)
  rw [pvFun_apply, dotProduct_sub, dotProduct_mulVec, hq] at this
  linarith

/-- **Under the PV condition the feedback is not a contraction.** -/
theorem one_le_norm_iMPC (M : Matrix ι ι ℝ) {q : ι → ℝ} (hq0 : q ≠ 0) (hq : q ᵥ* M = q) :
    1 ≤ ‖iMPCMap M‖ :=
  one_le_norm_of_invariant (pvFun q) (pvFun_ne_zero hq0) (pv_invariant M hq)

/-- Under the PV condition `1 - M` is not invertible as an operator. -/
theorem not_isUnit_iMPC (M : Matrix ι ι ℝ) {q : ι → ℝ} (hq0 : q ≠ 0) (hq : q ᵥ* M = q) :
    ¬ IsUnit (1 - iMPCMap M) :=
  not_isUnit_one_sub_of_invariant (pvFun q) (pvFun_ne_zero hq0) (pv_invariant M hq)

/-- An invertible `det (1 - M)` makes `1 - M` invertible as an operator. -/
theorem isUnit_of_det (M : Matrix ι ι ℝ) (hM : IsUnit (1 - M).det) :
    IsUnit (1 - iMPCMap M) := by
  have e : ∀ v, (1 - iMPCMap M) v = (1 - M) *ᵥ v := fun v => by
    rw [sub_mulVec, one_mulVec, ← iMPCMap_apply]; rfl
  refine ⟨⟨1 - iMPCMap M, iMPCMap (1 - M)⁻¹, ?_, ?_⟩, rfl⟩
  · ext1 v
    change (1 - iMPCMap M) (iMPCMap (1 - M)⁻¹ v) = v
    rw [e, iMPCMap_apply, mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
  · ext1 v
    change iMPCMap (1 - M)⁻¹ ((1 - iMPCMap M) v) = v
    rw [e, iMPCMap_apply, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]

/-- `1 - M` is invertible as an operator iff `det (1 - M)` is a unit. -/
theorem isUnit_iff_det (M : Matrix ι ι ℝ) : IsUnit (1 - iMPCMap M) ↔ IsUnit (1 - M).det := by
  refine ⟨fun h => ?_, isUnit_of_det M⟩
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  have e : ∀ v, (1 - iMPCMap M) v = (1 - M) *ᵥ v := fun v => by
    rw [sub_mulVec, one_mulVec, ← iMPCMap_apply]; rfl
  obtain ⟨U, hU⟩ := h
  have : (1 - iMPCMap M) v = (1 - iMPCMap M) w := by rw [e, e]; exact hvw
  rw [← hU] at this
  have h1 : ∀ x, (↑U⁻¹ : (ι → ℝ) →L[ℝ] (ι → ℝ)) ((U : (ι → ℝ) →L[ℝ] (ι → ℝ)) x) = x :=
    fun x => by
      change ((↑U⁻¹ : (ι → ℝ) →L[ℝ] (ι → ℝ)) * ↑U) x = x
      rw [U.inv_mul]; rfl
  have := congrArg (fun x => (↑U⁻¹ : (ι → ℝ) →L[ℝ] (ι → ℝ)) x) this
  simp only [h1] at this
  exact this

/-- **`IKC.not_isUnit_of_pv` from the abstract theory** (same statement,
proved through `not_isUnit_one_sub_of_invariant`). -/
theorem not_isUnit_det_of_pv (M : Matrix ι ι ℝ) {q : ι → ℝ} (hq0 : q ≠ 0)
    (hq : q ᵥ* M = q) : ¬ IsUnit (1 - M).det :=
  fun h => not_isUnit_iMPC M hq0 hq (isUnit_of_det M h)

/-- **`IKC.existsUnique_eq` from the abstract theory** (same statement,
proved through `existsUnique_isGE_of_isUnit`). -/
theorem existsUnique_of_det (M : Matrix ι ι ℝ) (hM : IsUnit (1 - M).det) (dG dT : ι → ℝ) :
    ∃! dY, IsEq M dG dT dY := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_isGE_of_isUnit (isUnit_of_det M hM) (dG - M *ᵥ dT)
  exact ⟨u, (isEq_iff_isGE M dG dT u).2 hu,
    fun v hv => huniq v ((isEq_iff_isGE M dG dT v).1 hv)⟩

/-- Nonnegative iMPCs give a positive feedback operator. -/
theorem isPositive_iMPC {M : Matrix ι ι ℝ} (hM : ∀ s t, 0 ≤ M s t) :
    IsPositive (iMPCMap M) := fun v hv s => by
  rw [iMPCMap_apply]
  exact Finset.sum_nonneg fun t _ => mul_nonneg (hM s t) (hv t)

end IKC
end Econ
