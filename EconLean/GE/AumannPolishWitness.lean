/-
# Aumann's theorem with a non-compact type space: a witness

`GE.PolishTypes` removes compactness of the type space: types may range over
any Polish (complete separable metric) space, and the law of types need only be
a probability measure (it is automatically tight). This file gives a witness
whose types are genuinely unbounded, so no compact type space contains them.

## Main results

* `cdSq t x = x₀ x₁ (1 + t² x₀)`, `t ∈ ℝ`: Cobb–Douglas-like, not strongly
  monotone (each `cdSq t` is in fact quasi-concave; the theorems do not need
  this).
* `polChar a = (-log a, (-log a, -log a))`: trader `a ∈ [0,1]` has type
  `-log a` and owns `-log a` of each good.
* `not_ae_le_polType`: the types are essentially unbounded.
* `cdSq_polChar_core`: a Walrasian equilibrium exists, the core is nonempty and
  equals the set of Walrasian allocations.

## Scope

The witness exercises the Polish theorems with `K = ℝ` and a type law that no
bounded set carries. The preferences themselves are not beyond the compact
theorems: `τ = 1/(1+t²)` and `x₀ x₁ (τ + (1-τ) x₀)` reparametrize the same
family over `[0,1]` (at `τ = 0`: `x₀² x₁`). In Hildenbrand's closed-convergence
topology the space of continuous monotone preferences is itself compact, so the
gain of `GE.PolishTypes` is in the parametrization a model may use, not in the
set of preferences covered.
-/
module

public import EconLean.GE.AumannInteriorExistence

@[expose] public section

noncomputable section

namespace Econ

namespace DistExistence

open MeasureTheory Set Filter Continuum ProbabilityTheory

/-- Type `t ∈ ℝ` has utility `x₀ x₁ (1 + t² x₀)`. -/
def cdSq (t : ℝ) (x : Fin 2 → ℝ) : ℝ := x 0 * x 1 * (1 + t ^ 2 * x 0)

/-- The corresponding preference relations. -/
def cdSqRel (t : ℝ) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop := prefOf (cdSq t)

theorem continuous_cdSq : Continuous (Function.uncurry cdSq) := by
  unfold cdSq Function.uncurry
  fun_prop

theorem interiorStronglyMonotone_cdSqRel (t : ℝ) :
    InteriorStronglyMonotone (cdSqRel t) := by
  intro x y hx hxy hne
  have hx0 := hx 0
  have hx1 := hx 1
  have hprod : x 0 * x 1 < y 0 * y 1 := by
    by_cases h0 : x 0 < y 0
    · nlinarith [hxy 1]
    · have he0 : x 0 = y 0 := le_antisymm (hxy 0) (not_lt.1 h0)
      have h1 : x 1 < y 1 := by
        refine lt_of_le_of_ne (hxy 1) fun he1 => hne (funext fun i => ?_)
        fin_cases i
        · exact he0
        · exact he1
      rw [← he0]
      exact mul_lt_mul_of_pos_left h1 hx0
  have ht : 0 ≤ t ^ 2 := sq_nonneg t
  have hc : 1 + t ^ 2 * x 0 ≤ 1 + t ^ 2 * y 0 := by nlinarith [hxy 0]
  have hcpos : 0 < 1 + t ^ 2 * x 0 := by nlinarith
  have hlt : cdSq t x < cdSq t y := by
    unfold cdSq
    calc x 0 * x 1 * (1 + t ^ 2 * x 0) < y 0 * y 1 * (1 + t ^ 2 * x 0) :=
          mul_lt_mul_of_pos_right hprod hcpos
      _ ≤ y 0 * y 1 * (1 + t ^ 2 * y 0) :=
          mul_le_mul_of_nonneg_left hc (by nlinarith [mul_pos hx0 hx1])
  exact ⟨hlt.le, not_le.2 hlt⟩

theorem boundaryWorse_cdSqRel (t : ℝ) : BoundaryWorse (cdSqRel t) := by
  intro x y hx ⟨i, hi⟩ hy
  have hx0 : x 0 * x 1 = 0 := by
    fin_cases i
    · simp only [Fin.zero_eta] at hi; rw [hi, zero_mul]
    · simp only [Fin.mk_one] at hi; rw [hi, mul_zero]
  have ht : 0 ≤ t ^ 2 := sq_nonneg t
  have hlt : cdSq t x < cdSq t y := by
    unfold cdSq
    rw [hx0, zero_mul]
    have := hy 0
    exact mul_pos (mul_pos (hy 0) (hy 1)) (by nlinarith)
  exact ⟨hlt.le, not_le.2 hlt⟩

theorem rational_cdSqRel (t : ℝ) : Rational (cdSqRel t) := (represents_prefOf _).rational

theorem isClosed_cdSqRel_graph :
    IsClosed {z : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) |
      0 ≤ z.2.1 ∧ 0 ≤ z.2.2 ∧ cdSqRel z.1 z.2.1 z.2.2} := by
  have h1 : Continuous fun z : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) => cdSq z.1 z.2.2 :=
    continuous_cdSq.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have h2 : Continuous fun z : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) => cdSq z.1 z.2.1 :=
    continuous_cdSq.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  exact (isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
    ((isClosed_le continuous_const (continuous_snd.comp continuous_snd)).inter
      (isClosed_le h1 h2))

/-- The witness preferences are not strongly monotone. -/
theorem not_stronglyMonotone_cdSqRel (t : ℝ) : ¬ StronglyMonotone (cdSqRel t) := by
  intro hm
  have h := hm 0 ![1, 0] le_rfl (fun i => by fin_cases i <;> simp) (fun he => by
    have := congrFun he 0
    simp at this)
  exact h.2 (by simp [cdSqRel, cdSq, prefOf])

/-- The family is heterogeneous: types `0` and `1` rank `(1, 5/2)` and `(2, 1)`
differently. -/
theorem cdSqRel_zero_ne_one : cdSqRel 0 ≠ cdSqRel 1 := by
  intro h
  have h1 := congrFun (congrFun h ![1, 5 / 2]) ![2, 1]
  simp only [cdSqRel, cdSq, prefOf, eq_iff_iff] at h1
  norm_num at h1

/-- Trader `a` has type `-log a` and owns `-log a` of each good (with `a`
clamped to `[0,1]`). -/
def polChar (a : ℝ) : ℝ × (Fin 2 → ℝ) := ((logCharC a).2 0, (logCharC a).2)

theorem measurable_polChar : Measurable polChar :=
  ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_logCharC)).prodMk
    (measurable_snd.comp measurable_logCharC)

theorem polChar_nonneg (a : ℝ) : 0 ≤ (polChar a).2 := logCharC_nonneg a

theorem integrable_polChar :
    Integrable (fun a => (polChar a).2) (volume.restrict (Icc (0 : ℝ) 1)) :=
  integrable_logCharC

/-- **The types are essentially unbounded**: no bound holds almost everywhere,
so in this parametrization the type law is not carried by any compact subset of
`ℝ`. -/
theorem not_ae_le_polType (B : ℝ) :
    ¬ ∀ᵐ a ∂(volume.restrict (Icc (0 : ℝ) 1)), (polChar a).1 ≤ B :=
  not_ae_le_logCharC B

/-- **Witness for Polish type spaces**: traders `a ∈ [0,1]` of type `-log a ∈ ℝ`
(unbounded in `ℝ`; utility `x₀ x₁ (1 + (log a)² x₀)`, not strongly monotone) owning
`-log a` of each good: an equilibrium exists, the core is nonempty, and it
equals the set of Walrasian allocations. -/
theorem cdSq_polChar_core :
    (∃ p x, PositivePrices p ∧ (relEconomyOn (volume.restrict (Icc (0 : ℝ) 1)) cdSqRel
        polChar_nonneg integrable_polChar).IsWalrasianEquilibrium p x) ∧
      (∃ x, (relEconomyOn (volume.restrict (Icc (0 : ℝ) 1)) cdSqRel polChar_nonneg
        integrable_polChar).InCore x) ∧
      ∀ x, (relEconomyOn (volume.restrict (Icc (0 : ℝ) 1)) cdSqRel polChar_nonneg
        integrable_polChar).InCore x ↔ ∃ p : Fin 2 → ℝ, (∀ i, 0 < p i) ∧
          (relEconomyOn (volume.restrict (Icc (0 : ℝ) 1)) cdSqRel polChar_nonneg
            integrable_polChar).IsWalrasianEquilibrium p x :=
  relEconomyOn_interior_core (K := ℝ) (R := cdSqRel)
    (c := polChar) Lyapunov.nonatomic_volume_Icc rational_cdSqRel
    interiorStronglyMonotone_cdSqRel boundaryWorse_cdSqRel isClosed_cdSqRel_graph
    measurable_polChar polChar_nonneg integrable_polChar fun i => by
      rw [show (fun a => (polChar a).2 i) = fun a => (logCharC a).2 i from rfl,
        integral_logCharC]
      exact one_pos

end DistExistence

end Econ
