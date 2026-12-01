/-
# Ricardian equivalence and its failure in the intertemporal Keynesian cross

Auclert, Rognlie and Straub (2024), "The Intertemporal Keynesian Cross",
JPE, Sections 3–4 (representative agent vs two-agent iMPCs); Bilbiie (2008,
2020) on TANK; Galí, López-Salido and Vallés (2007); Barro (1974).

**Setting.** `Macro/IKC.lean`: demand-determined output solves
`dY = dG + M (dY − dT)`, with `M` the matrix of intertemporal MPCs and `q`
the present-value weights. Here we compute the two canonical iMPC matrices.
* **Permanent income (RA)**, `raM q`: with `β(1 + r) = 1` a household facing
  income change `dy` raises consumption by the same amount at every date,
  `(q · dy) / Σ q`, so `M_{ts} = q_s / Σ_u q_u`.
* **TANK**, `tankM μ q = μ I + (1 − μ) raM q`: a share `μ` of hand-to-mouth
  households spend income when received (iMPC matrix `I`), the rest are
  permanent-income consumers; both types receive the same disposable income.
  The algebraic results hold for any `μ ≠ 1`; the share interpretation needs
  `0 ≤ μ < 1`, assumed in the headline `tank_not_ricardian`.

**Results.**
* `isPV_raM`, `isPV_tankM`, `isPV_sum`: both matrices satisfy the
  present-value condition `qᵀ M = qᵀ`, and the condition is preserved by
  population averaging.
* `tank_iff`: **all equilibria of TANK**. An equilibrium exists iff the
  government budget balances in present value, and then the equilibria are
  `dY = dT + (dG − dT)/(1 − μ) + k·𝟙`, `k ∈ ℝ` (the constant `k` is the
  finite-horizon indeterminacy of `IKC.not_isUnit_of_pv`).
* `ra_iff`: the RA case `μ = 0`: equilibria are `dY = dG + k·𝟙`, whatever the
  timing of taxes.
* `tank_terminal_iff`, `ra_terminal_iff`: pinning the level by requiring
  `dY_e = 0` at a date `e` where policy is inactive (`dG_e = dT_e = 0`, e.g.
  a terminal date when the economy is back at steady state),
  the equilibrium is unique: `dY = dT + (dG − dT)/(1 − μ)` in TANK and
  `dY = dG` in RA.
* `ra_ricardian`, **Ricardian equivalence**: in RA, for a fixed spending path, any
  two equilibrium tax paths (equal in present value by `pv_budget`) give the
  same selected output path.
* `tank_not_ricardian`: in TANK with `0 < μ < 1`, for the same spending path,
  any two different equilibrium tax paths (necessarily of equal present value)
  give different output paths: `dY − dY' = −μ/(1 − μ) (dT − dT')`.
* `example_deficit`: a transfer at date 0 repaid at date 1: the unique
  selected equilibrium at `μ = 1/2` raises date-0 output by one in TANK
  (in general `μ/(1 − μ)`, by `tank_not_ricardian`) and leaves output
  unchanged in RA.

**Deviations.**
* Finite horizon. The finite-horizon indeterminacy (constant shifts `k·𝟙`) is
  resolved by requiring output to be zero at a date where policy is inactive,
  i.e. the economy returns to steady state. In infinite horizon with geometric
  `q` the constant path is bounded, so boundedness alone would not select it
  either; the selection formalized here is convergence to steady state.
* `raM` is the flat-consumption rule. It is the permanent-income iMPC matrix
  only when `q_t ∝ β^t` with `β(1 + r) = 1`; `q` is otherwise arbitrary here
  (only `Σ q ≠ 0`), and the index set carries no time order.
* Equal incidence: both TANK types receive disposable income `Y − T`.
  Bilbiie (2008, 2020) and Galí–López-Salido–Vallés allow different incidence
  of taxes, transfers and profits, which changes the multipliers.
* Constant real rate (no monetary response); no borrowing constraints inside
  the permanent-income block.
* `μ` here is the hand-to-mouth share (Bilbiie's `λ`), not the static MPC `μ`
  of `IKC.static_cross`.
-/
module

public import EconLean.Macro.IKC

@[expose] public section

noncomputable section

namespace Econ
namespace IKCRic

open Matrix Finset Econ.IKC

variable {ι : Type*} [Fintype ι]

/-- The **present-value condition** `qᵀ M = qᵀ`: every unit of income is
eventually spent, in present value. -/
def IsPV (q : ι → ℝ) (M : Matrix ι ι ℝ) : Prop := q ᵥ* M = q

/-- The **flat-consumption iMPC matrix** `M_{ts} = q_s / Σ_u q_u`: income
`dy` raises consumption at every date by `(q · dy) / Σ q`. This is the
permanent-income (RA) iMPC matrix when `q_t ∝ β^t` and `β(1 + r) = 1`. -/
def raM (q : ι → ℝ) : Matrix ι ι ℝ := Matrix.of fun _ s => q s / ∑ u, q u

/-- The **TANK iMPC matrix**: a share `μ` of hand-to-mouth households. -/
def tankM [DecidableEq ι] (μ : ℝ) (q : ι → ℝ) : Matrix ι ι ℝ :=
  μ • (1 : Matrix ι ι ℝ) + (1 - μ) • raM q

theorem raM_mulVec (q x : ι → ℝ) : raM q *ᵥ x = fun _ => (q ⬝ᵥ x) / ∑ u, q u := by
  funext t
  simp only [mulVec, dotProduct, raM, Matrix.of_apply, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem tankM_mulVec [DecidableEq ι] (μ : ℝ) (q x : ι → ℝ) :
    tankM μ q *ᵥ x = μ • x + (1 - μ) • fun _ => (q ⬝ᵥ x) / ∑ u, q u := by
  simp only [tankM, add_mulVec, smul_mulVec, one_mulVec, raM_mulVec]

/-- The flat-consumption matrix satisfies the present-value condition. -/
theorem isPV_raM {q : ι → ℝ} (hS : ∑ u, q u ≠ 0) : IsPV q (raM q) := by
  funext s
  simp only [vecMul, dotProduct, raM, Matrix.of_apply]
  rw [← Finset.sum_mul]
  field_simp

theorem isPV_one [DecidableEq ι] (q : ι → ℝ) : IsPV q (1 : Matrix ι ι ℝ) := vecMul_one q

/-- **Aggregation**: a population average (weights summing to one) of iMPC matrices that each satisfy
the present-value condition satisfies it too. -/
theorem isPV_sum {κ : Type*} (s : Finset κ) (w : κ → ℝ) (hw : ∑ i ∈ s, w i = 1)
    {q : ι → ℝ} {M : κ → Matrix ι ι ℝ} (hM : ∀ i ∈ s, IsPV q (M i)) :
    IsPV q (∑ i ∈ s, w i • M i) := by
  unfold IsPV
  rw [vecMul_sum]
  calc ∑ i ∈ s, q ᵥ* (w i • M i) = ∑ i ∈ s, w i • q := Finset.sum_congr rfl fun i hi => by
        rw [vecMul_smul, hM i hi]
    _ = q := by rw [← Finset.sum_smul, hw, one_smul]

theorem isPV_tankM [DecidableEq ι] (μ : ℝ) {q : ι → ℝ} (hS : ∑ u, q u ≠ 0) :
    IsPV q (tankM μ q) := by
  unfold IsPV tankM
  rw [vecMul_add, vecMul_smul, vecMul_smul, vecMul_one, isPV_raM hS, ← add_smul]
  simp

theorem dotProduct_const (q : ι → ℝ) (k : ℝ) : q ⬝ᵥ (fun _ => k) = (∑ u, q u) * k := by
  simp [dotProduct, Finset.sum_mul]

/-- **All equilibria of the TANK cross.** -/
theorem tank_iff [DecidableEq ι] {μ : ℝ} (hμ : μ ≠ 1) {q : ι → ℝ} (hS : ∑ u, q u ≠ 0)
    (dG dT dY : ι → ℝ) :
    IsEq (tankM μ q) dG dT dY ↔
      q ⬝ᵥ dG = q ⬝ᵥ dT ∧ ∃ k : ℝ, dY = dT + (1 - μ)⁻¹ • (dG - dT) + fun _ => k := by
  have h1 : 1 - μ ≠ 0 := sub_ne_zero.2 (Ne.symm hμ)
  constructor
  · intro h
    refine ⟨pv_budget _ q (isPV_tankM μ hS) h, (q ⬝ᵥ (dY - dT)) / ∑ u, q u, ?_⟩
    have h' := h
    unfold IsEq at h'
    rw [tankM_mulVec] at h'
    set k := (q ⬝ᵥ (dY - dT)) / ∑ u, q u
    funext t
    have := congrFun h' t
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this ⊢
    field_simp
    linear_combination this
  · rintro ⟨hpv, k, rfl⟩
    have hx : q ⬝ᵥ (dT + (1 - μ)⁻¹ • (dG - dT) + (fun _ => k) - dT) = (∑ u, q u) * k := by
      rw [show dT + (1 - μ)⁻¹ • (dG - dT) + (fun _ => k) - dT
          = (1 - μ)⁻¹ • (dG - dT) + fun _ => k by abel,
        dotProduct_add, dotProduct_smul, dotProduct_sub, hpv, sub_self, smul_zero, zero_add,
        dotProduct_const]
    unfold IsEq
    rw [tankM_mulVec, hx]
    funext t
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring

theorem tankM_zero [DecidableEq ι] (q : ι → ℝ) : tankM 0 q = raM q := by
  simp [tankM]

/-- **All equilibria of the RA cross**: `dY = dG + k·𝟙`, independent of the
timing of taxes. -/
theorem ra_iff {q : ι → ℝ} (hS : ∑ u, q u ≠ 0) (dG dT dY : ι → ℝ) :
    IsEq (raM q) dG dT dY ↔ q ⬝ᵥ dG = q ⬝ᵥ dT ∧ ∃ k : ℝ, dY = dG + fun _ => k := by
  classical
  rw [← tankM_zero, tank_iff (by norm_num) hS]
  simp only [sub_zero, inv_one, one_smul]
  constructor
  · rintro ⟨h, k, hk⟩; exact ⟨h, k, by rw [hk]; abel⟩
  · rintro ⟨h, k, hk⟩; exact ⟨h, k, by rw [hk]; abel⟩

/-- **TANK with a terminal condition**: if policy is back at steady state at
date `e` and output must be too, the equilibrium is unique,
`dY = dT + (dG − dT)/(1 − μ)`. -/
theorem tank_terminal_iff [DecidableEq ι] {μ : ℝ} (hμ : μ ≠ 1) {q : ι → ℝ}
    (hS : ∑ u, q u ≠ 0) {dG dT : ι → ℝ} (hpv : q ⬝ᵥ dG = q ⬝ᵥ dT) (e : ι)
    (hG : dG e = 0) (hT : dT e = 0) (dY : ι → ℝ) :
    (IsEq (tankM μ q) dG dT dY ∧ dY e = 0) ↔ dY = dT + (1 - μ)⁻¹ • (dG - dT) := by
  rw [tank_iff hμ hS]
  constructor
  · rintro ⟨⟨-, k, rfl⟩, he⟩
    have : k = 0 := by
      simpa [hG, hT] using he
    subst this
    funext t; simp
  · rintro rfl
    refine ⟨⟨hpv, 0, ?_⟩, by simp [hG, hT]⟩
    funext t; simp

/-- **RA with a terminal condition**: the unique equilibrium is `dY = dG`
(balanced-budget multiplier one, and tax timing irrelevant). -/
theorem ra_terminal_iff {q : ι → ℝ} (hS : ∑ u, q u ≠ 0) {dG dT : ι → ℝ}
    (hpv : q ⬝ᵥ dG = q ⬝ᵥ dT) (e : ι) (hG : dG e = 0) (hT : dT e = 0) (dY : ι → ℝ) :
    (IsEq (raM q) dG dT dY ∧ dY e = 0) ↔ dY = dG := by
  classical
  rw [← tankM_zero, tank_terminal_iff (by norm_num) hS hpv e hG hT]
  simp only [sub_zero, inv_one, one_smul]
  constructor
  · intro h; rw [h]; abel
  · intro h; rw [h]; abel

/-- **Ricardian equivalence** in the RA cross: for a fixed spending path,
two equilibrium tax paths (equal in present value, as implied by `pv_budget`),
with policy inactive at `e`, give the same output path selected by `dY_e = 0`. -/
theorem ra_ricardian {q : ι → ℝ} (hS : ∑ u, q u ≠ 0) {dG dT dT' dY dY' : ι → ℝ}
    (e : ι) (hG : dG e = 0) (hT : dT e = 0) (hT' : dT' e = 0)
    (h : IsEq (raM q) dG dT dY) (he : dY e = 0)
    (h' : IsEq (raM q) dG dT' dY') (he' : dY' e = 0) : dY = dY' := by
  have hpv := pv_budget _ q (isPV_raM hS) h
  have hpv' := pv_budget _ q (isPV_raM hS) h'
  rw [(ra_terminal_iff hS hpv e hG hT dY).1 ⟨h, he⟩,
    (ra_terminal_iff hS hpv' e hG hT' dY').1 ⟨h', he'⟩]

/-- **Failure of Ricardian equivalence in TANK**: with a share `0 < μ < 1`
of hand-to-mouth households and a fixed spending path, two different
equilibrium tax paths (which by `pv_budget` have equal present value) always
give different output paths; precisely `dY − dY' = −μ/(1 − μ) (dT − dT')`,
so a higher tax lowers output with multiplier `μ/(1 − μ)`. -/
theorem tank_not_ricardian [DecidableEq ι] {μ : ℝ} (hμpos : 0 < μ) (hμ1 : μ < 1) {q : ι → ℝ}
    (hS : ∑ u, q u ≠ 0) {dG dT dT' dY dY' : ι → ℝ}
    (e : ι) (hG : dG e = 0) (hT : dT e = 0) (hT' : dT' e = 0)
    (h : IsEq (tankM μ q) dG dT dY) (he : dY e = 0)
    (h' : IsEq (tankM μ q) dG dT' dY') (he' : dY' e = 0) :
    dY - dY' = (-(μ / (1 - μ))) • (dT - dT') ∧ (dT ≠ dT' → dY ≠ dY') := by
  have hμ : μ ≠ 1 := hμ1.ne
  have hμ0 : μ ≠ 0 := hμpos.ne'
  have h1 : 1 - μ ≠ 0 := sub_ne_zero.2 (Ne.symm hμ)
  have hpv := pv_budget _ q (isPV_tankM μ hS) h
  have hpv' := pv_budget _ q (isPV_tankM μ hS) h'
  have E := (tank_terminal_iff hμ hS hpv e hG hT dY).1 ⟨h, he⟩
  have E' := (tank_terminal_iff hμ hS hpv' e hG hT' dY').1 ⟨h', he'⟩
  have hdiff : dY - dY' = (-(μ / (1 - μ))) • (dT - dT') := by
    rw [E, E']
    funext t
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  refine ⟨hdiff, fun hne hY => hne ?_⟩
  rw [hY, sub_self] at hdiff
  have hc : -(μ / (1 - μ)) ≠ 0 := neg_ne_zero.2 (div_ne_zero hμ0 h1)
  exact sub_eq_zero.1 ((smul_eq_zero.1 hdiff.symm).resolve_left hc)

/-- **A deficit-financed transfer**: three dates, `r = 0`, a unit transfer
at date 0 repaid at date 1, policy inactive at date 2. With half the
households hand-to-mouth, the unique equilibrium with `dY₂ = 0` has date-0
output up one-for-one and date-1 output down one-for-one; in RA the unique
such equilibrium has output unchanged. -/
theorem example_deficit :
    (∀ dY : Fin 3 → ℝ,
      (IsEq (tankM (1 / 2) (fun _ : Fin 3 => (1 : ℝ))) 0 ![-1, 1, 0] dY ∧ dY 2 = 0) ↔
        dY = ![1, -1, 0]) ∧
    ∀ dY : Fin 3 → ℝ,
      (IsEq (raM (fun _ : Fin 3 => (1 : ℝ))) 0 ![-1, 1, 0] dY ∧ dY 2 = 0) ↔ dY = 0 := by
  have hS : ∑ _u : Fin 3, (1 : ℝ) ≠ 0 := by simp
  have hpv : (fun _ : Fin 3 => (1 : ℝ)) ⬝ᵥ 0 = (fun _ : Fin 3 => (1 : ℝ)) ⬝ᵥ ![-1, 1, 0] := by
    simp [dotProduct, Fin.sum_univ_three]
  have heq : (![-1, 1, 0] : Fin 3 → ℝ) + (1 - 1 / 2 : ℝ)⁻¹ • (0 - ![-1, 1, 0]) = ![1, -1, 0] := by
    funext t; fin_cases t <;> norm_num
  refine ⟨fun dY => ?_, fun dY => ?_⟩
  · rw [tank_terminal_iff (by norm_num) hS hpv 2 rfl rfl dY, heq]
  · exact ra_terminal_iff hS hpv 2 rfl rfl dY

end IKCRic
end Econ
