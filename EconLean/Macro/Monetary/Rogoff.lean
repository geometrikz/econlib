/-
# The conservative central banker (Rogoff)

Rogoff (1985), "The Optimal Degree of Commitment to an Intermediate
Monetary Target", QJE; Walsh, *Monetary Theory and Policy*, §7.3.1;
extends `Econ.BarroGordon` with supply shocks.

**Setting.** Output follows `y − ȳ = π − πᵉ + e` with a supply shock `e`
drawn from a finite distribution with weights `w`, mean zero and variance
`σ² > 0` (`ShockDist`). Society's loss is `π² + λ(y − ȳ − k)²` with
`λ > 0` and distortion `k ≠ 0`. Policy is delegated to a central banker
with weight `λ_b ≥ 0` on output, who sets `π` after seeing `e`, taking
`πᵉ` as given (discretion); expectations are rational,
`πᵉ = E[π]`.

**Results.**
* `banker_best_response`, `banker_best_response_unique`: state by state, the banker's unique optimum is
  `π(e) = λ_b(πᵉ + k − e)/(1 + λ_b)`.
* `re_expectations`: rational expectations force `πᵉ = λ_b k` (the
  inflation bias); `policy_eq`: `π(e) = λ_b k − λ_b e/(1 + λ_b)`.
* `expected_loss_eq`, `socialEL_eq`: society's expected loss in the RE
  equilibrium (`πᵉ = λ_b k`, from `re_expectations`) is
  `L(λ_b) = λ_b²k² + λk² + σ²(λ_b² + λ)/(1 + λ_b)²`: lowering `λ_b` cuts
  the inflation bias `λ_b k` but worsens stabilization of supply shocks.
* `hasDerivAt_L`: `L'(x) = 2xk² + 2σ²(x − λ)/(1 + x)³`; `deriv_L_eq`:
  `L'(x) = 2g(x)/(1 + x)³` with `g(x) = xk²(1 + x)³ − σ²(λ − x)`, which is
  continuous and strictly increasing on `[0, ∞)` (`g_strictMonoOn`).
* `exists_optimal`: there is a unique optimal weight `λ_b*` on `[0, ∞)`,
  and **`0 < λ_b* < λ`**: society should appoint a banker who is more
  conservative than itself (Rogoff's result) but not a pure inflation
  hawk (`λ_b = 0` gives up all stabilization).
* `optimal_banker`: the same result stated directly for society's expected
  loss `socialEL` in the discretionary RE equilibrium.

**Deviations.** Finite shock distribution; one-shot game; the banker's
weight is restricted to `λ_b ≥ 0`. Informally (not formalized): for
`λ_b ≤ −1` the banker's loss has no minimiser (it is unbounded below or
linear in `π`), and on `(−1, 0)` one has `g < 0`, so `L` is decreasing
there and `λ_b = 0` beats any such weight.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace Econ
namespace Rogoff

open Finset Set

/-- A finite mean-zero shock distribution with variance `σ2 > 0`. -/
structure ShockDist (ι : Type*) [Fintype ι] where
  w : ι → ℝ
  e : ι → ℝ
  σ2 : ℝ
  hw : ∀ i, 0 ≤ w i
  hsum : ∑ i, w i = 1
  hmean : ∑ i, w i * e i = 0
  hvar : ∑ i, w i * e i ^ 2 = σ2
  hσ : 0 < σ2

variable {ι : Type*} [Fintype ι]

/-- The banker's period loss. -/
def bankerLoss (lb k πe e π : ℝ) : ℝ := π ^ 2 + lb * (π - πe + e - k) ^ 2

/-- **The banker's best response.** -/
theorem banker_best_response {lb : ℝ} (hlb : 0 ≤ lb) (k πe e π : ℝ) :
    bankerLoss lb k πe e (lb * (πe + k - e) / (1 + lb)) ≤ bankerLoss lb k πe e π := by
  have h1 : 0 < 1 + lb := by linarith
  have key : bankerLoss lb k πe e π - bankerLoss lb k πe e (lb * (πe + k - e) / (1 + lb)) =
      (1 + lb) * (π - lb * (πe + k - e) / (1 + lb)) ^ 2 := by
    unfold bankerLoss; field_simp; ring
  nlinarith [sq_nonneg (π - lb * (πe + k - e) / (1 + lb))]

/-- The banker's best response is **unique**. -/
theorem banker_best_response_unique {lb : ℝ} (hlb : 0 ≤ lb) (k πe e π : ℝ)
    (hπ : π ≠ lb * (πe + k - e) / (1 + lb)) :
    bankerLoss lb k πe e (lb * (πe + k - e) / (1 + lb)) < bankerLoss lb k πe e π := by
  have h1 : 0 < 1 + lb := by linarith
  have key : bankerLoss lb k πe e π - bankerLoss lb k πe e (lb * (πe + k - e) / (1 + lb)) =
      (1 + lb) * (π - lb * (πe + k - e) / (1 + lb)) ^ 2 := by
    unfold bankerLoss; field_simp; ring
  have : 0 < (π - lb * (πe + k - e) / (1 + lb)) ^ 2 := by
    have := sub_ne_zero.mpr hπ; positivity
  nlinarith

/-- The banker's policy given expectations. -/
def policy (lb k πe e : ℝ) : ℝ := lb * (πe + k - e) / (1 + lb)

/-- **Rational expectations** pin down `πᵉ = λ_b k`. -/
theorem re_expectations (D : ShockDist ι) {lb : ℝ} (hlb : 0 ≤ lb) (k πe : ℝ) :
    πe = ∑ i, D.w i * policy lb k πe (D.e i) ↔ πe = lb * k := by
  have h1 : (1 + lb) ≠ 0 := by linarith
  have hE : ∑ i, D.w i * policy lb k πe (D.e i) = lb * (πe + k) / (1 + lb) := by
    simp only [policy]
    have : ∀ i, D.w i * (lb * (πe + k - D.e i) / (1 + lb)) =
        lb * (πe + k) / (1 + lb) * D.w i - lb / (1 + lb) * (D.w i * D.e i) := by
      intro i; field_simp
    simp_rw [this, sum_sub_distrib, ← mul_sum, D.hsum, D.hmean]; ring
  rw [hE]
  constructor <;> intro h
  · field_simp at h; linarith
  · rw [h]; field_simp; ring

theorem policy_eq (lb k e : ℝ) (hlb : 0 ≤ lb) :
    policy lb k (lb * k) e = lb * k - lb * e / (1 + lb) := by
  have h1 : (1 + lb) ≠ 0 := by linarith
  unfold policy; field_simp; ring

/-- Society's period loss `π² + λ(y − ȳ − k)²` with `y − ȳ = π − πᵉ + e`. -/
def socialLoss (lam k πe e π : ℝ) : ℝ := π ^ 2 + lam * (π - πe + e - k) ^ 2

/-- Society's expected loss in the discretionary RE equilibrium with banker
weight `lb`. Expectations are set to `πᵉ = lb k`, the unique RE expectation
by `re_expectations`; the banker plays `policy`, his unique best response by
`banker_best_response_unique`. -/
def socialEL (D : ShockDist ι) (lam k lb : ℝ) : ℝ :=
  ∑ i, D.w i * socialLoss lam k (lb * k) (D.e i) (policy lb k (lb * k) (D.e i))

/-- Society's expected loss when the banker has weight `x`. -/
def L (lam k σ2 x : ℝ) : ℝ := x ^ 2 * k ^ 2 + lam * k ^ 2 + σ2 * (x ^ 2 + lam) / (1 + x) ^ 2

/-- **Society's expected loss** in the equilibrium with banker weight `lb`. -/
theorem expected_loss_eq (D : ShockDist ι) {lb : ℝ} (hlb : 0 ≤ lb) (lam k : ℝ) :
    ∑ i, D.w i * (policy lb k (lb * k) (D.e i) ^ 2 +
      lam * (policy lb k (lb * k) (D.e i) - lb * k + D.e i - k) ^ 2) = L lam k D.σ2 lb := by
  have h1 : (1 + lb) ≠ 0 := by linarith
  have : ∀ i, D.w i * (policy lb k (lb * k) (D.e i) ^ 2 +
      lam * (policy lb k (lb * k) (D.e i) - lb * k + D.e i - k) ^ 2) =
      (lb ^ 2 * k ^ 2 + lam * k ^ 2) * D.w i +
        (-(2 * lb ^ 2 * k) / (1 + lb) - 2 * lam * k / (1 + lb)) * (D.w i * D.e i) +
        ((lb ^ 2 + lam) / (1 + lb) ^ 2) * (D.w i * D.e i ^ 2) := by
    intro i; rw [policy_eq _ _ _ hlb]; field_simp; ring
  simp_rw [this, sum_add_distrib, ← mul_sum, D.hsum, D.hmean, D.hvar]
  unfold L; field_simp; ring

/-- The derivative of the expected loss. -/
theorem hasDerivAt_L (lam k σ2 : ℝ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (L lam k σ2) (2 * x * k ^ 2 + 2 * σ2 * (x - lam) / (1 + x) ^ 3) x := by
  have h1 : (1 + x) ≠ 0 := by linarith
  have hA : HasDerivAt (fun x => x ^ 2 * k ^ 2 + lam * k ^ 2) (2 * x * k ^ 2) x := by
    have := ((hasDerivAt_pow 2 x).mul_const (k ^ 2)).add_const (lam * k ^ 2)
    convert this using 1; simp
  have hB : HasDerivAt (fun x => σ2 * (x ^ 2 + lam) / (1 + x) ^ 2)
      ((σ2 * (2 * x) * (1 + x) ^ 2 - σ2 * (x ^ 2 + lam) * (2 * (1 + x))) / ((1 + x) ^ 2) ^ 2) x := by
    have hn := ((hasDerivAt_pow 2 x).add_const lam).const_mul σ2
    have hd := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).pow 2
    refine (hn.div hd (pow_ne_zero 2 h1)).congr_deriv ?_
    simp
  have := hA.add hB
  convert this using 1
  · funext y; simp [L]
  · field_simp; ring

/-- The sign-determining numerator of `L'`. -/
def g (lam k σ2 x : ℝ) : ℝ := x * k ^ 2 * (1 + x) ^ 3 - σ2 * (lam - x)

theorem deriv_L_eq (lam k σ2 : ℝ) {x : ℝ} (hx : -1 < x) :
    deriv (L lam k σ2) x = 2 * g lam k σ2 x / (1 + x) ^ 3 := by
  have h1 : (1 + x) ≠ 0 := by linarith
  rw [(hasDerivAt_L lam k σ2 hx).deriv, g]; field_simp; ring

theorem g_strictMonoOn (lam k σ2 : ℝ) (hσ : 0 < σ2) : StrictMonoOn (g lam k σ2) (Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  have h1 : a * k ^ 2 * (1 + a) ^ 3 ≤ b * k ^ 2 * (1 + b) ^ 3 := by
    have e1 : (1 + a) ^ 3 ≤ (1 + b) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have e2 : 0 ≤ k ^ 2 := sq_nonneg k
    have e3 : 0 ≤ (1 + a) ^ 3 := by positivity
    calc a * k ^ 2 * (1 + a) ^ 3 ≤ b * k ^ 2 * (1 + a) ^ 3 := by gcongr
      _ ≤ b * k ^ 2 * (1 + b) ^ 3 := by gcongr
  unfold g; nlinarith

theorem continuous_g (lam k σ2 : ℝ) : Continuous (g lam k σ2) := by unfold g; fun_prop

/-- **Rogoff's conservative central banker**: there is a unique optimal
banker weight on `[0, ∞)`, and it lies strictly between `0` and society's
own weight `λ`. -/
theorem exists_optimal {lam k σ2 : ℝ} (hlam : 0 < lam) (hk : k ≠ 0) (hσ : 0 < σ2) :
    ∃ x, 0 < x ∧ x < lam ∧ (∀ y, 0 ≤ y → y ≠ x → L lam k σ2 x < L lam k σ2 y) := by
  have hk2 : 0 < k ^ 2 := by positivity
  have hg0 : g lam k σ2 0 < 0 := by simp [g]; nlinarith
  have hgl : 0 < g lam k σ2 lam := by
    simp only [g, sub_self, mul_zero, sub_zero]; positivity
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc hlam.le (continuous_g lam k σ2).continuousOn
    (show (0:ℝ) ∈ Icc (g lam k σ2 0) (g lam k σ2 lam) from ⟨hg0.le, hgl.le⟩)
  have hx0 : 0 < x := by
    rcases hx.1.lt_or_eq with h | h
    · exact h
    · subst h; linarith
  have hxl : x < lam := by
    rcases hx.2.lt_or_eq with h | h
    · exact h
    · subst h; linarith
  have hmono := g_strictMonoOn lam k σ2 hσ
  have hgx0 : g lam k σ2 x = 0 := hgx
  have hcont : ContinuousOn (L lam k σ2) (Ici 0) := fun y hy =>
    (hasDerivAt_L lam k σ2 (by simp at hy; linarith)).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (L lam k σ2) (Icc 0 x) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 x) (hcont.mono Icc_subset_Ici_self)
      (fun y hy => ?_)
    rw [interior_Icc] at hy
    rw [deriv_L_eq lam k σ2 (by linarith [hy.1])]
    have : g lam k σ2 y < 0 := by
      rw [← hgx0]; exact hmono (le_of_lt hy.1) hx0.le hy.2
    have : 0 < (1 + y) ^ 3 := by have := hy.1; positivity
    exact div_neg_of_neg_of_pos (by linarith) this
  have hmon : StrictMonoOn (L lam k σ2) (Ici x) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici x) (hcont.mono (Ici_subset_Ici.2 hx0.le))
      (fun y hy => ?_)
    rw [interior_Ici] at hy
    have hy' : x < y := hy
    rw [deriv_L_eq lam k σ2 (by linarith)]
    have : 0 < g lam k σ2 y := by
      rw [← hgx0]; exact hmono hx0.le (by simp; linarith) hy'
    have : 0 < (1 + y) ^ 3 := by have : 0 < 1 + y := by linarith
                                 positivity
    positivity
  refine ⟨x, hx0, hxl, fun y hy hne => ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact hanti ⟨hy, h.le⟩ ⟨hx0.le, le_rfl⟩ h
  · exact hmon (le_refl x) h.le h

theorem socialEL_eq (D : ShockDist ι) {lb : ℝ} (hlb : 0 ≤ lb) (lam k : ℝ) :
    socialEL D lam k lb = L lam k D.σ2 lb := by
  rw [← expected_loss_eq D hlb lam k]; rfl

/-- **Rogoff's result for the equilibrium loss**: society's expected loss in
the discretionary RE equilibrium has a unique minimiser over banker weights
`lb ≥ 0`, and it satisfies `0 < lb* < λ`. -/
theorem optimal_banker (D : ShockDist ι) {lam k : ℝ} (hlam : 0 < lam) (hk : k ≠ 0) :
    ∃ lb, 0 < lb ∧ lb < lam ∧
      ∀ lb', 0 ≤ lb' → lb' ≠ lb → socialEL D lam k lb < socialEL D lam k lb' := by
  obtain ⟨x, hx0, hxl, h⟩ := exists_optimal hlam hk D.hσ
  refine ⟨x, hx0, hxl, fun y hy hne => ?_⟩
  rw [socialEL_eq D hx0.le, socialEL_eq D hy]; exact h y hy hne

end Rogoff
end Econ

end
