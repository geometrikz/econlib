/-
# The capital levy: time inconsistency of optimal capital taxation

Kydland and Prescott (1977), "Rules Rather than Discretion", JPE; Fischer
(1980), "Dynamic Inconsistency, Cooperation and the Benevolent Dissembling
Government", JEDC; Ljungqvist and Sargent, *Recursive Macroeconomic
Theory*, ch. on credible government policies.

**Setting.** Two stages. A representative household invests `k ≥ 0` at
date 0 at convex cost `k²/2`; capital pays a gross return `R > 0` at date 1
and is taxed at rate `τ ∈ [0, 1]`. Household payoff
`(1 − τ) R k − k²/2`. Revenue is valued at `λ > 1` per unit (the marginal
value of public funds, reflecting the distortion of the alternative tax
it replaces), so the government's date-1 objective is
`W(τ, k) = (1 − τ) R k − k²/2 + λ τ R k`.

* **Commitment (Ramsey)**: the government announces `τ` before `k` is
  chosen and maximizes `V(τ) = W(τ, k(τ))`, where `k(τ) = (1 − τ) R` is
  the household's best response.
* **Discretion**: the government picks `τ` after `k` is sunk. A
  discretionary (subgame-perfect) equilibrium is a policy rule
  `σ : k ↦ τ` that is sequentially rational at **every** `k ≥ 0`, together
  with an investment `k` that is a best response to the rule (`IsSPE`).

**Results.**
* `household_br`, `isHHBR_iff`: the household's unique best response is
  `k = (1 − τ) R`.
* `ramsey_opt`: the unique commitment tax (over all `τ ∈ ℝ`, so the bounds
  play no role here) is `τ* = (λ − 1)/(2λ − 1) ∈ (0, ½)`.
* `time_inconsistent`: once `k* = k(τ*)` is sunk, the full levy `τ = 1` is
  the unique ex-post optimum on `[0, 1]`, so the Ramsey plan is not
  sequentially rational (`ramsey_not_credible`: `τ = 1` beats `τ*`).
* `isSPE_iff`: in every discretionary equilibrium the rule levies
  `σ(k) = 1` on any positive capital and nobody invests (`k = 0`);
  `σ(0)` is arbitrary. `spe_value`: the equilibrium value is `0`;
  `spe_loss`: strictly below the commitment value.
* `welfare_loss`: discretion yields `V = 0 < V(τ*)`.

**Deviations.** Two periods, a single household, a reduced-form value of
revenue `λ > 1` instead of a modelled distorting tax, and tax rates
restricted to `[0, 1]`. The upper bound does real work under discretion:
without it `W(·, k)` is unbounded for `k > 0` and no ex-post optimum exists.
`λ > 1` drives the result: by the formula in `W_sub`, with `λ = 1` the
ex-post gain from the levy would vanish (not formalized, since `Params`
assumes `λ > 1`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace Econ
namespace CapitalLevy

open Set

structure Params where
  R : ℝ
  lam : ℝ
  hR : 0 < R
  hlam : 1 < lam

namespace Params
variable (P : Params)

/-- Household payoff from investing `k` when the tax is `τ`. -/
def hh (τ k : ℝ) : ℝ := (1 - τ) * P.R * k - k ^ 2 / 2

/-- Household best response. -/
def kOf (τ : ℝ) : ℝ := (1 - τ) * P.R

/-- Government date-1 objective given sunk capital `k`. -/
def W (τ k : ℝ) : ℝ := P.hh τ k + P.lam * τ * P.R * k

/-- Commitment value of announcing `τ`. -/
def V (τ : ℝ) : ℝ := P.W τ (P.kOf τ)

/-- The Ramsey (commitment) tax. -/
def τstar : ℝ := (P.lam - 1) / (2 * P.lam - 1)

/-- **Household best response**: for `τ ≤ 1`, `k = (1 − τ) R` is the
unique maximizer of the household payoff over `k ≥ 0`. -/
theorem household_br {τ : ℝ} (hτ : τ ≤ 1) :
    0 ≤ P.kOf τ ∧ ∀ k, 0 ≤ k → k ≠ P.kOf τ → P.hh τ k < P.hh τ (P.kOf τ) := by
  refine ⟨mul_nonneg (by linarith) P.hR.le, fun k _ hk => ?_⟩
  have : 0 < (k - P.kOf τ) ^ 2 := by positivity [sub_ne_zero.2 hk]
  unfold hh kOf at *; nlinarith

theorem τstar_mem : 0 < P.τstar ∧ P.τstar < 1 / 2 := by
  unfold τstar
  have h : 0 < 2 * P.lam - 1 := by linarith [P.hlam]
  constructor
  · exact div_pos (by linarith [P.hlam]) h
  · rw [div_lt_iff₀ h]; linarith

theorem V_eq (τ : ℝ) : P.V τ = P.R ^ 2 * ((1 - τ) ^ 2 / 2 + P.lam * τ * (1 - τ)) := by
  unfold V W hh kOf; ring

/-- **The Ramsey tax**: `τ*` is the unique maximizer of the commitment
value on `[0, 1]`. -/
theorem ramsey_opt : P.τstar ∈ Icc (0 : ℝ) 1 ∧
    ∀ τ : ℝ, τ ≠ P.τstar → P.V τ < P.V P.τstar := by
  obtain ⟨h0, h1⟩ := P.τstar_mem
  refine ⟨⟨h0.le, by linarith⟩, fun τ hτ => ?_⟩
  have hd : 0 < 2 * P.lam - 1 := by linarith [P.hlam]
  -- V(τ)/R² = const − (2λ − 1)/2 · (τ − τ*)²
  have key : ∀ x, (1 - x) ^ 2 / 2 + P.lam * x * (1 - x) =
      (1 - P.τstar) ^ 2 / 2 + P.lam * P.τstar * (1 - P.τstar)
        - (2 * P.lam - 1) / 2 * (x - P.τstar) ^ 2 := by
    intro x; unfold τstar; field_simp; ring
  rw [P.V_eq, P.V_eq, key τ]
  have : 0 < (τ - P.τstar) ^ 2 := by positivity [sub_ne_zero.2 hτ]
  have hR2 : 0 < P.R ^ 2 := by positivity [P.hR]
  nlinarith [mul_pos hR2 (mul_pos (half_pos hd) this)]

/-- The government's ex-post gain from raising the levy is
`(λ − 1) R k (τ' − τ)`. -/
theorem W_sub (τ τ' k : ℝ) : P.W τ' k - P.W τ k = (P.lam - 1) * P.R * k * (τ' - τ) := by
  unfold W hh; ring

/-- **Time inconsistency**: once the Ramsey capital is sunk, the full levy
is the unique ex-post optimum on `[0, 1]`; in particular it beats `τ*`. -/
theorem time_inconsistent : ∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ 1 →
    P.W τ (P.kOf P.τstar) < P.W 1 (P.kOf P.τstar) := by
  intro τ hτ hne
  obtain ⟨_, h1⟩ := P.τstar_mem
  have hk : 0 < P.kOf P.τstar := mul_pos (by linarith) P.hR
  have := P.W_sub τ 1 (P.kOf P.τstar)
  have hlt : τ < 1 := lt_of_le_of_ne hτ.2 hne
  have : 0 < (P.lam - 1) * P.R * P.kOf P.τstar * (1 - τ) :=
    mul_pos (mul_pos (mul_pos (by linarith [P.hlam]) P.hR) hk) (by linarith)
  linarith

theorem ramsey_not_credible : P.W P.τstar (P.kOf P.τstar) < P.W 1 (P.kOf P.τstar) := by
  obtain ⟨h0, h1⟩ := P.τstar_mem
  exact P.time_inconsistent _ ⟨h0.le, by linarith⟩ (by linarith)

/-- The household best-responds to `τ` over `k ≥ 0`. -/
def IsHHBR (τ k : ℝ) : Prop := 0 ≤ k ∧ ∀ k', 0 ≤ k' → P.hh τ k' ≤ P.hh τ k

theorem isHHBR_iff {τ : ℝ} (hτ : τ ≤ 1) (k : ℝ) : P.IsHHBR τ k ↔ k = P.kOf τ := by
  obtain ⟨h0, h⟩ := P.household_br hτ
  constructor
  · rintro ⟨hk, hmax⟩
    by_contra hne
    exact absurd (hmax _ h0) (not_le.2 (h k hk hne))
  · rintro rfl
    refine ⟨h0, fun k' hk' => ?_⟩
    by_cases e : k' = P.kOf τ
    · rw [e]
    · exact (h k' hk' e).le

/-- A **discretionary (subgame-perfect) equilibrium**: a policy rule `σ`
that is sequentially rational after every `k ≥ 0`, and an investment `k`
that is a best response to the rule. -/
def IsSPE (σ : ℝ → ℝ) (k : ℝ) : Prop :=
  (∀ k', 0 ≤ k' → σ k' ∈ Icc (0 : ℝ) 1 ∧ ∀ τ' ∈ Icc (0 : ℝ) 1, P.W τ' k' ≤ P.W (σ k') k') ∧
    0 ≤ k ∧ ∀ k', 0 ≤ k' → P.hh (σ k') k' ≤ P.hh (σ k) k

/-- **Discretionary equilibria**: the rule levies everything on positive
capital, and nobody invests. -/
theorem isSPE_iff (σ : ℝ → ℝ) (k : ℝ) : P.IsSPE σ k ↔
    (∀ k', 0 ≤ k' → σ k' ∈ Icc (0 : ℝ) 1) ∧ (∀ k', 0 < k' → σ k' = 1) ∧ k = 0 := by
  have hl : 0 < P.lam - 1 := by linarith [P.hlam]
  constructor
  · rintro ⟨hg, hk0, hhh⟩
    have hσ1 : ∀ k', 0 < k' → σ k' = 1 := by
      intro k' hk'
      obtain ⟨⟨_, h1⟩, hbr⟩ := hg k' hk'.le
      have := hbr 1 ⟨by norm_num, le_refl _⟩
      have hs := P.W_sub (σ k') 1 k'
      have : (P.lam - 1) * P.R * k' * (1 - σ k') ≤ 0 := by linarith
      have : 1 - σ k' ≤ 0 := by
        by_contra hc; replace hc := lt_of_not_ge hc
        have := mul_pos (mul_pos (mul_pos hl P.hR) hk') hc; linarith
      linarith
    refine ⟨fun k' hk' => (hg k' hk').1, hσ1, ?_⟩
    rcases hk0.lt_or_eq with hpos | h0
    · exfalso
      have := hhh 0 le_rfl
      rw [hσ1 k hpos] at this
      unfold hh at this
      nlinarith
    · exact h0.symm
  · rintro ⟨hmem, hσ1, rfl⟩
    refine ⟨fun k' hk' => ⟨hmem k' hk', fun τ' hτ' => ?_⟩, le_rfl, fun k' hk' => ?_⟩
    · rcases hk'.lt_or_eq with hpos | h0
      · rw [hσ1 k' hpos]
        have := P.W_sub τ' 1 k'
        have : 0 ≤ (P.lam - 1) * P.R * k' * (1 - τ') :=
          mul_nonneg (mul_nonneg (mul_nonneg hl.le P.hR.le) hpos.le) (by linarith [hτ'.2])
        linarith
      · subst h0; have := P.W_sub (σ 0) τ' 0; simp at this; linarith
    · rcases hk'.lt_or_eq with hpos | h0
      · rw [hσ1 k' hpos]; unfold hh; nlinarith
      · subst h0; exact le_rfl

/-- The discretionary outcome is worth `0` to the government. -/
theorem spe_value {σ : ℝ → ℝ} {k : ℝ} (h : P.IsSPE σ k) : P.W (σ k) k = 0 := by
  obtain ⟨-, -, rfl⟩ := (P.isSPE_iff σ k).1 h
  unfold W hh; ring

/-- An equilibrium exists. -/
theorem exists_spe : P.IsSPE (fun _ => 1) 0 :=
  (P.isSPE_iff _ _).2 ⟨fun _ _ => ⟨by norm_num, le_refl _⟩, fun _ _ => rfl, rfl⟩

/-- **Welfare loss from discretion**: the discretionary outcome (full levy,
no investment) is worth `V 1 = 0`, strictly less than the commitment
value. -/
theorem welfare_loss : P.V 1 = 0 ∧ 0 < P.V P.τstar := by
  refine ⟨by rw [P.V_eq]; ring, ?_⟩
  obtain ⟨h0, h1⟩ := P.τstar_mem
  rw [P.V_eq]
  have : 0 < (1 - P.τstar) ^ 2 / 2 + P.lam * P.τstar * (1 - P.τstar) := by
    have : 0 < 1 - P.τstar := by linarith
    have : 0 < P.lam := by linarith [P.hlam]
    positivity
  have hR2 : 0 < P.R ^ 2 := by positivity [P.hR]
  positivity

/-- **Discretion is strictly worse than commitment.** -/
theorem spe_loss {σ : ℝ → ℝ} {k : ℝ} (h : P.IsSPE σ k) : P.W (σ k) k < P.V P.τstar := by
  rw [P.spe_value h]; exact P.welfare_loss.2

end Params
end CapitalLevy
end Econ

end
