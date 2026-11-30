/-
# Frozen statements: the intertemporal Keynesian cross as a PE/GE system

Headline statements of `Bridges/Equilibrium/IKCLink.lean`, copied verbatim after
the context-isolated adversarial review (record in `Audit/REVIEW-ikc-link.md`).
Each statement is closed by the library theorem, so this file stops compiling
if a library statement is ever weakened.
-/
module

public import EconLean.Bridges.Equilibrium.IKCLink

@[expose] public section

namespace Econ.Audit

open Matrix Econ.PEGE Econ.IKC

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem frozen_ikcl_isEq_iff_isGE (M : Matrix ι ι ℝ) (dG dT dY : ι → ℝ) :
    IsEq M dG dT dY ↔ IsGE (iMPCMap M) (dG - M *ᵥ dT) dY :=
  isEq_iff_isGE M dG dT dY

theorem frozen_ikcl_pv_invariant (M : Matrix ι ι ℝ) {q : ι → ℝ} (hq : q ᵥ* M = q) :
    (pvFun q).comp (iMPCMap M) = pvFun q :=
  pv_invariant M hq

theorem frozen_ikcl_pv_budget_of_isEq (M : Matrix ι ι ℝ) {q : ι → ℝ} (hq : q ᵥ* M = q)
    {dG dT dY : ι → ℝ} (h : IsEq M dG dT dY) : q ⬝ᵥ dG = q ⬝ᵥ dT :=
  pv_budget_of_isEq M hq h

theorem frozen_ikcl_one_le_norm_iMPC (M : Matrix ι ι ℝ) {q : ι → ℝ} (hq0 : q ≠ 0) (hq : q ᵥ* M = q) :
    1 ≤ ‖iMPCMap M‖ :=
  one_le_norm_iMPC M hq0 hq

theorem frozen_ikcl_not_isUnit_iMPC (M : Matrix ι ι ℝ) {q : ι → ℝ} (hq0 : q ≠ 0) (hq : q ᵥ* M = q) :
    ¬ IsUnit (1 - iMPCMap M) :=
  not_isUnit_iMPC M hq0 hq

theorem frozen_ikcl_isUnit_of_det (M : Matrix ι ι ℝ) (hM : IsUnit (1 - M).det) :
    IsUnit (1 - iMPCMap M) :=
  isUnit_of_det M hM

theorem frozen_ikcl_not_isUnit_det_of_pv (M : Matrix ι ι ℝ) {q : ι → ℝ} (hq0 : q ≠ 0)
    (hq : q ᵥ* M = q) : ¬ IsUnit (1 - M).det :=
  not_isUnit_det_of_pv M hq0 hq

theorem frozen_ikcl_existsUnique_of_det (M : Matrix ι ι ℝ) (hM : IsUnit (1 - M).det) (dG dT : ι → ℝ) :
    ∃! dY, IsEq M dG dT dY :=
  existsUnique_of_det M hM dG dT

theorem frozen_ikcl_isPositive_iMPC {M : Matrix ι ι ℝ} (hM : ∀ s t, 0 ≤ M s t) :
    IsPositive (iMPCMap M) :=
  isPositive_iMPC hM

theorem frozen_ikcl_iMPCMap_apply (M : Matrix ι ι ℝ) (v : ι → ℝ) : iMPCMap M v = M *ᵥ v :=
  iMPCMap_apply M v

omit [DecidableEq ι] in
theorem frozen_ikcl_pvFun_apply (q v : ι → ℝ) : pvFun q v = q ⬝ᵥ v :=
  pvFun_apply q v

theorem frozen_ikcl_pvFun_ne_zero {q : ι → ℝ} (hq : q ≠ 0) : pvFun q ≠ 0 :=
  pvFun_ne_zero hq

theorem frozen_ikcl_isUnit_iff_det (M : Matrix ι ι ℝ) :
    IsUnit (1 - iMPCMap M) ↔ IsUnit (1 - M).det :=
  isUnit_iff_det M

end Econ.Audit
