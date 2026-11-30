/-
# Self-fulfilling currency crises: the escape-clause model

Obstfeld (1996), "Models of Currency Crises with Self-Fulfilling
Features", EER; Obstfeld (1997), "Destabilizing Effects of Exchange-Rate
Escape Clauses", JIE; Obstfeld and Rogoff, *Foundations*, §9.4.

**Setting.** A government that pegs the exchange rate chooses devaluation
(inflation) `π` after the public has formed expectations `πᵉ`. Output is
`y = ȳ + α (π − πᵉ) − u`, the government targets `y* = ȳ + k` (`k > 0`),
and its loss is `(y − y*)² + β π²` plus a fixed cost `C > 0` of abandoning
the peg (`π ≠ 0`). Writing `z = k + u > 0` for the combined distortion and
shock, the loss is
`G(πᵉ, π) = (z + α πᵉ − α π)² + β π² + C·[π ≠ 0]`, `α, β > 0`.
A **rational-expectations equilibrium** is an expectation `πᵉ` that the
government, best-responding over all `π ∈ ℝ`, validates: `π = πᵉ`
minimizes `G(πᵉ, ·)` (`IsEq`).

**Results.**
* `best_dev`, `best_dev_G`: given `πᵉ` (with `π̂ ≠ 0`), the best
  devaluation is `π̂ = α (z + α πᵉ)/(α² + β)`, with loss
  `β (z + α πᵉ)²/(α² + β) + C`.
* `isEq_iff`: the equilibria are exactly
  - the **peg** `πᵉ = 0`, iff `α² z²/(α² + β) ≤ C`, and
  - the **devaluation** `πᵉ = α z/β`, iff `C ≤ α² (α² + β) z²/β²`.
* `multiple_iff`: both are equilibria iff
  `α² z²/(α² + β) ≤ C ≤ α² (α² + β) z²/β²`, an interval that is always
  non-empty (`threshold_lt`): for intermediate fundamentals a speculative
  attack is **self-fulfilling**.
* `unique_peg`, `unique_dev`: a high exit cost gives a unique peg, a low
  one a unique devaluation. `unique_peg_z`, `unique_dev_z`: in terms of
  fundamentals, a small distortion `z² < β² C/(α² (α² + β))` gives a
  unique peg and a large one `z² > (α² + β) C/α²` a unique devaluation.
  `exists_eq`: an equilibrium always exists.

**Deviations.** A perfect-foresight reduced form: the shock `u` is known
when expectations are formed. In Obstfeld's stochastic model `πᵉ` is set
before `u` is realized, equals `E[π(u)]`, and the thresholds become cutoffs
`ū(πᵉ)` on the shock defined by a fixed point; that version is not
formalized here. The fixed cost does not depend on the size of the
devaluation and also applies to revaluations (`π < 0`); `z > 0` (the
government wants to inflate, not deflate), so revaluations are never chosen
in equilibrium (`eq_nonneg`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace Econ
namespace EscapeClause

structure Params where
  α : ℝ
  β : ℝ
  C : ℝ
  z : ℝ
  hα : 0 < α
  hβ : 0 < β
  hC : 0 < C
  hz : 0 < z

namespace Params
variable (P : Params)

open Classical in
/-- The government's loss. -/
def G (πe π : ℝ) : ℝ :=
  (P.z + P.α * πe - P.α * π) ^ 2 + P.β * π ^ 2 + if π = 0 then 0 else P.C

/-- The quadratic part of the loss. -/
def Q (πe π : ℝ) : ℝ := (P.z + P.α * πe - P.α * π) ^ 2 + P.β * π ^ 2

/-- The best devaluation given expectations. -/
def πhat (πe : ℝ) : ℝ := P.α * (P.z + P.α * πe) / (P.α ^ 2 + P.β)

/-- Rational-expectations equilibrium. -/
def IsEq (πe : ℝ) : Prop := ∀ π, P.G πe πe ≤ P.G πe π

/-- Peg threshold. -/
def cPeg : ℝ := P.α ^ 2 * P.z ^ 2 / (P.α ^ 2 + P.β)

/-- Devaluation threshold. -/
def cDev : ℝ := P.α ^ 2 * (P.α ^ 2 + P.β) * P.z ^ 2 / P.β ^ 2

/-- The devaluation expectation. -/
def πdev : ℝ := P.α * P.z / P.β

theorem G_zero (πe : ℝ) : P.G πe 0 = (P.z + P.α * πe) ^ 2 := by simp [G]

theorem G_ne (πe : ℝ) {π : ℝ} (h : π ≠ 0) : P.G πe π = P.Q πe π + P.C := by
  simp [G, Q, h]

theorem Q_decomp (πe π : ℝ) : P.Q πe π =
    P.β * (P.z + P.α * πe) ^ 2 / (P.α ^ 2 + P.β) + (P.α ^ 2 + P.β) * (π - P.πhat πe) ^ 2 := by
  have : 0 < P.α ^ 2 + P.β := by have := P.hβ; positivity
  unfold Q πhat; field_simp; ring

/-- **The best devaluation** minimizes the quadratic loss, uniquely. -/
theorem best_dev (πe π : ℝ) (h : π ≠ P.πhat πe) :
    P.Q πe (P.πhat πe) < P.Q πe π ∧
      P.Q πe (P.πhat πe) = P.β * (P.z + P.α * πe) ^ 2 / (P.α ^ 2 + P.β) := by
  have h1 := P.Q_decomp πe π
  have h2 := P.Q_decomp πe (P.πhat πe)
  have : 0 < (P.α ^ 2 + P.β) * (π - P.πhat πe) ^ 2 := by
    have := P.hβ; have := sub_ne_zero.2 h; positivity
  simp only [sub_self] at h2
  constructor <;> nlinarith

/-- **Best devaluation, in terms of the full loss**: when `π̂ ≠ 0`, it
minimizes the loss over all devaluations `π ≠ 0`, at cost
`β (z + α πᵉ)²/(α² + β) + C`. -/
theorem best_dev_G (πe : ℝ) (h0 : P.πhat πe ≠ 0) :
    (∀ π, π ≠ 0 → P.G πe (P.πhat πe) ≤ P.G πe π) ∧
      P.G πe (P.πhat πe) = P.β * (P.z + P.α * πe) ^ 2 / (P.α ^ 2 + P.β) + P.C := by
  have hv : P.Q πe (P.πhat πe) = P.β * (P.z + P.α * πe) ^ 2 / (P.α ^ 2 + P.β) := by
    rw [P.Q_decomp]; ring
  refine ⟨fun π hπ => ?_, by rw [P.G_ne πe h0, hv]⟩
  rw [P.G_ne πe h0, P.G_ne πe hπ]
  by_cases e : π = P.πhat πe
  · rw [e]
  · linarith [(P.best_dev πe π e).1]

theorem Q_ge (πe π : ℝ) : P.β * (P.z + P.α * πe) ^ 2 / (P.α ^ 2 + P.β) ≤ P.Q πe π := by
  rw [P.Q_decomp]; have := P.hβ; nlinarith [sq_nonneg (π - P.πhat πe), sq_nonneg P.α]

theorem cPeg_identity (πe : ℝ) : (P.z + P.α * πe) ^ 2 -
    P.β * (P.z + P.α * πe) ^ 2 / (P.α ^ 2 + P.β) =
      P.α ^ 2 * (P.z + P.α * πe) ^ 2 / (P.α ^ 2 + P.β) := by
  have : 0 < P.α ^ 2 + P.β := by have := P.hβ; positivity
  field_simp; ring

theorem πhat_dev : P.πhat P.πdev = P.πdev := by
  unfold πhat πdev; have := P.hβ.ne'; have : 0 < P.α ^ 2 + P.β := by have := P.hβ; positivity
  field_simp; ring

theorem πdev_pos : 0 < P.πdev := div_pos (mul_pos P.hα P.hz) P.hβ

theorem Q_dev_min :
    P.Q P.πdev P.πdev = P.β * (P.z + P.α * P.πdev) ^ 2 / (P.α ^ 2 + P.β) := by
  rw [P.Q_decomp, P.πhat_dev]; ring

theorem cDev_eq : P.α ^ 2 * (P.z + P.α * P.πdev) ^ 2 / (P.α ^ 2 + P.β) = P.cDev := by
  have : 0 < P.α ^ 2 + P.β := by have := P.hβ; positivity
  unfold cDev πdev; have := P.hβ.ne'; field_simp; ring

/-- **Characterization of the equilibria.** -/
theorem isEq_iff (πe : ℝ) :
    P.IsEq πe ↔ (πe = 0 ∧ P.cPeg ≤ P.C) ∨ (πe = P.πdev ∧ P.C ≤ P.cDev) := by
  have hs : 0 < P.α ^ 2 + P.β := by have := P.hβ; positivity
  constructor
  · intro h
    by_cases h0 : πe = 0
    · left; refine ⟨h0, ?_⟩
      subst h0
      have hne : P.πhat 0 ≠ 0 := by
        unfold πhat; simp only [mul_zero, add_zero]
        exact (div_pos (mul_pos P.hα P.hz) hs).ne'
      have := h (P.πhat 0)
      rw [P.G_zero, P.G_ne 0 hne, (P.best_dev 0 0 (Ne.symm hne)).2] at this
      have hi := P.cPeg_identity 0
      unfold cPeg; simp only [mul_zero, add_zero] at *; linarith
    · -- the equilibrium is a devaluation
      have hQ : πe = P.πhat πe := by
        by_contra hne
        by_cases hh : P.πhat πe = 0
        · have := h 0
          rw [P.G_ne πe h0, P.G_zero] at this
          have hb := (P.best_dev πe πe hne).1
          have hq0 : P.Q πe 0 = (P.z + P.α * πe) ^ 2 := by unfold Q; ring
          rw [hh, hq0] at hb; linarith [P.hC]
        · have := h (P.πhat πe)
          rw [P.G_ne πe h0, P.G_ne πe hh] at this
          linarith [(P.best_dev πe πe hne).1]
      have hv : πe = P.πdev := by
        have e := hQ; unfold πhat at e; unfold πdev
        have := P.hβ.ne'
        field_simp at e ⊢; nlinarith [e]
      right; refine ⟨hv, ?_⟩
      subst hv
      have := h 0
      rw [P.G_ne _ h0, P.G_zero, P.Q_dev_min] at this
      have hi := P.cPeg_identity P.πdev
      linarith [P.cDev_eq]
  · rintro (⟨rfl, hc⟩ | ⟨rfl, hc⟩)
    · intro π
      by_cases hπ : π = 0
      · rw [hπ]
      rw [P.G_ne 0 hπ]
      simp only [G, ite_true, mul_zero, add_zero, sub_zero]
      have := P.Q_ge 0 π
      have hi := P.cPeg_identity 0
      unfold cPeg at hc; simp only [mul_zero, add_zero] at *; linarith
    · intro π
      have hd := P.πdev_pos
      rw [P.G_ne _ hd.ne']
      have hmin := P.Q_dev_min
      by_cases hπ : π = 0
      · rw [hπ, P.G_zero, hmin]
        have hi := P.cPeg_identity P.πdev
        linarith [P.cDev_eq]
      · rw [P.G_ne _ hπ, hmin]; linarith [P.Q_ge P.πdev π]

/-- The multiplicity interval is non-empty. -/
theorem threshold_lt : P.cPeg < P.cDev := by
  unfold cPeg cDev
  have hs : 0 < P.α ^ 2 + P.β := by have := P.hβ; positivity
  have ha : 0 < P.α ^ 2 * P.z ^ 2 := by have := P.hα; have := P.hz; positivity
  rw [div_lt_div_iff₀ hs (by have := P.hβ; positivity)]
  have : P.β ^ 2 < (P.α ^ 2 + P.β) * (P.α ^ 2 + P.β) := by
    have := P.hα; have := P.hβ; nlinarith [pow_pos P.hα 2]
  nlinarith

/-- **Self-fulfilling crises**: the peg and the devaluation are both
equilibria iff `C` lies between the thresholds. -/
theorem multiple_iff : (P.IsEq 0 ∧ P.IsEq P.πdev) ↔ P.cPeg ≤ P.C ∧ P.C ≤ P.cDev := by
  have hd := P.πdev_pos.ne'
  rw [P.isEq_iff, P.isEq_iff]
  constructor
  · rintro ⟨h1 | ⟨h, _⟩, h2 | ⟨h', _⟩⟩
    · exact ⟨h1.2, (h2.1 ▸ hd) rfl |>.elim⟩
    · exact ⟨h1.2, by assumption⟩
    · exact absurd h.symm hd
    · exact absurd h.symm hd
  · rintro ⟨a, b⟩; exact ⟨Or.inl ⟨rfl, a⟩, Or.inr ⟨rfl, b⟩⟩

/-- **Good fundamentals: unique peg.** -/
theorem unique_peg (h : P.cDev < P.C) : ∀ πe, P.IsEq πe ↔ πe = 0 := by
  intro πe; rw [P.isEq_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact h1
    · linarith
  · rintro rfl; exact Or.inl ⟨rfl, by linarith [P.threshold_lt]⟩

/-- **Bad fundamentals: unique devaluation.** -/
theorem unique_dev (h : P.C < P.cPeg) : ∀ πe, P.IsEq πe ↔ πe = P.πdev := by
  intro πe; rw [P.isEq_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · exact h1
  · rintro rfl; exact Or.inr ⟨rfl, by linarith [P.threshold_lt]⟩

/-- **Small distortion: unique peg.** -/
theorem unique_peg_z (h : P.z ^ 2 < P.β ^ 2 * P.C / (P.α ^ 2 * (P.α ^ 2 + P.β))) :
    ∀ πe, P.IsEq πe ↔ πe = 0 := by
  apply P.unique_peg
  have hs : 0 < P.α ^ 2 + P.β := by have := P.hβ; positivity
  have ha : 0 < P.α ^ 2 := by have := P.hα; positivity
  have hb : 0 < P.β ^ 2 := by have := P.hβ; positivity
  unfold cDev
  rw [div_lt_iff₀ hb]
  rw [lt_div_iff₀ (mul_pos ha hs)] at h
  nlinarith

/-- **Large distortion: unique devaluation.** -/
theorem unique_dev_z (h : (P.α ^ 2 + P.β) * P.C / P.α ^ 2 < P.z ^ 2) :
    ∀ πe, P.IsEq πe ↔ πe = P.πdev := by
  apply P.unique_dev
  have hs : 0 < P.α ^ 2 + P.β := by have := P.hβ; positivity
  have ha : 0 < P.α ^ 2 := by have := P.hα; positivity
  unfold cPeg
  rw [lt_div_iff₀ hs]
  rw [div_lt_iff₀ ha] at h
  nlinarith

/-- Equilibrium expectations are never a revaluation. -/
theorem eq_nonneg {πe : ℝ} (h : P.IsEq πe) : 0 ≤ πe := by
  rcases (P.isEq_iff πe).1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact le_rfl
  · exact P.πdev_pos.le

/-- **An equilibrium always exists.** -/
theorem exists_eq : ∃ πe, P.IsEq πe := by
  by_cases h : P.cPeg ≤ P.C
  · exact ⟨0, (P.isEq_iff 0).2 (Or.inl ⟨rfl, h⟩)⟩
  · exact ⟨P.πdev, (P.isEq_iff _).2 (Or.inr ⟨rfl, by linarith [P.threshold_lt]⟩)⟩

end Params
end EscapeClause
end Econ

end
