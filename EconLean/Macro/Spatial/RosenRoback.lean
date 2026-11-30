/-
# Spatial equilibrium with amenities: Rosen–Roback

Rosen (1979), "Wage-Based Indexes of Urban Quality of Life"; Roback (1982),
"Wages, Rents, and the Quality of Life", JPE; Albouy (2016), "What Are
Cities Worth?", REStat; Glaeser, *Cities, Agglomeration and Spatial
Equilibrium*, ch. 2.

**Setting** (log-linear). Workers are freely mobile and supply one unit of
labour. In city `i` the log wage is `w`, the log land rent `r`, the log
amenity `a`. With Cobb–Douglas preferences with housing share `α ∈ (0, 1)`,
indirect utility is `w − α r + a`, equalized across cities at the common
level `v` (`WorkerEq`). Firms produce a freely traded numeraire with constant
technology from labour and land with cost shares `θL, θN > 0` (constant
returns, `θL + θN = 1`, is the canonical case; the results do not use it) and
log productivity `p` (absorbing the unit-cost constant); free entry means
unit cost equals price: `θL w + θN r = p` (`FirmEq`).

**Results.**
* `solve`, `unique`: given `(a, p, v)` there is exactly one wage–rent
  pair, `w = (θN (v − a) + α p)/D`, `r = (p − θL (v − a))/D` with
  `D = θN + α θL > 0`.
* `amenity_incidence`: a better amenity raises rents
  (`∂r/∂a = θL/D > 0`) and lowers wages (`∂w/∂a = −θN/D < 0`): workers pay
  for amenities through both prices.
* `productivity_incidence`: higher productivity raises both rents and
  wages (`∂r/∂p = 1/D`, `∂w/∂p = α/D`).
* `full_capitalization`: `α ∂r/∂a − ∂w/∂a = 1`: the amenity is fully
  paid for by workers through the two prices.
* `productive_amenity`: if the amenity also raises productivity,
  `p = p₀ + κ a`, its wage effect is `(α κ − θN)/D`, of ambiguous sign
  (Roback's result).
* `quality_of_life`: the amenity difference between two cities is recovered
  from prices alone: `a₁ − a₂ = α (r₁ − r₂) − (w₁ − w₂)` (Rosen's
  quality-of-life index, Albouy's form with a single housing share).

**Deviations.** Log-linear (Cobb–Douglas) specification; the common
utility `v` is taken as given (small open city), and city population and
land-market clearing are not modelled; land is used by firms and households
at a common rent; no non-traded goods other than housing, no taxes,
homogeneous workers, wages the only income (Albouy's wage weight `s_w = 1`).
`quality_of_life` uses only worker indifference.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace Econ
namespace RosenRoback

/-- Parameters. -/
structure Params where
  α : ℝ
  θL : ℝ
  θN : ℝ
  hα : 0 < α ∧ α < 1
  hθL : 0 < θL
  hθN : 0 < θN

namespace Params

variable (P : Params)

/-- Workers' indifference across cities. -/
def WorkerEq (v a w r : ℝ) : Prop := w - P.α * r + a = v

/-- Firms' zero-profit condition. -/
def FirmEq (p w r : ℝ) : Prop := P.θL * w + P.θN * r = p

/-- The determinant `θN + α θL`. -/
def D : ℝ := P.θN + P.α * P.θL

theorem D_pos : 0 < P.D := by
  have := mul_pos P.hα.1 P.hθL
  simp only [D]; linarith [P.hθN]

/-- Equilibrium log wage. -/
def wage (v a p : ℝ) : ℝ := (P.θN * (v - a) + P.α * p) / P.D

/-- Equilibrium log rent. -/
def rent (v a p : ℝ) : ℝ := (p - P.θL * (v - a)) / P.D

/-- The closed form solves both conditions. -/
theorem solve (v a p : ℝ) :
    P.WorkerEq v a (P.wage v a p) (P.rent v a p) ∧ P.FirmEq p (P.wage v a p) (P.rent v a p) := by
  have hD := P.D_pos.ne'
  constructor
  · simp only [WorkerEq, wage, rent, D] at hD ⊢
    field_simp
    ring
  · simp only [FirmEq, wage, rent]
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD, D]
    ring

/-- **Uniqueness** of the city's wage and rent. -/
theorem unique {v a p w r : ℝ} (hW : P.WorkerEq v a w r) (hF : P.FirmEq p w r) :
    w = P.wage v a p ∧ r = P.rent v a p := by
  have hD := P.D_pos
  simp only [WorkerEq, FirmEq] at hW hF
  constructor
  · rw [wage, eq_div_iff hD.ne', D]
    linear_combination P.θN * hW + P.α * hF
  · rw [rent, eq_div_iff hD.ne', D]
    linear_combination (-P.θL) * hW + hF

/-- **Incidence of amenities**: rents rise and wages fall one-for-`D`. -/
theorem amenity_incidence (v a a' p : ℝ) :
    P.rent v a' p - P.rent v a p = P.θL / P.D * (a' - a) ∧
      P.wage v a' p - P.wage v a p = -(P.θN / P.D) * (a' - a) := by
  have hD := P.D_pos.ne'
  constructor <;> (simp only [rent, wage]; field_simp; ring)

theorem amenity_raises_rent_lowers_wage {v a a' p : ℝ} (h : a < a') :
    P.rent v a p < P.rent v a' p ∧ P.wage v a' p < P.wage v a p := by
  obtain ⟨h1, h2⟩ := P.amenity_incidence v a a' p
  have hD := P.D_pos
  have k1 : 0 < P.θL / P.D * (a' - a) := mul_pos (div_pos P.hθL hD) (by linarith)
  have k2 : 0 < P.θN / P.D * (a' - a) := mul_pos (div_pos P.hθN hD) (by linarith)
  constructor <;> linarith

/-- **Incidence of productivity**: rents and wages both rise. -/
theorem productivity_incidence (v a p p' : ℝ) :
    P.rent v a p' - P.rent v a p = 1 / P.D * (p' - p) ∧
      P.wage v a p' - P.wage v a p = P.α / P.D * (p' - p) := by
  have hD := P.D_pos.ne'
  constructor <;> (simp only [rent, wage]; field_simp; ring)

theorem productivity_raises_both {v a p p' : ℝ} (h : p < p') :
    P.rent v a p < P.rent v a p' ∧ P.wage v a p < P.wage v a p' := by
  obtain ⟨h1, h2⟩ := P.productivity_incidence v a p p'
  have hD := P.D_pos
  have k1 : 0 < 1 / P.D * (p' - p) := mul_pos (by positivity) (by linarith)
  have k2 : 0 < P.α / P.D * (p' - p) := mul_pos (div_pos P.hα.1 hD) (by linarith)
  constructor <;> linarith

/-- **Full capitalization**: `α ∂r/∂a − ∂w/∂a = 1`. -/
theorem full_capitalization : P.α * (P.θL / P.D) - (-(P.θN / P.D)) = 1 := by
  have hD := P.D_pos.ne'
  rw [D] at hD ⊢
  field_simp
  ring

/-- **Productive amenities** (`p = p₀ + κ a`): the wage effect of the
amenity is `(α κ − θN)/D`, positive iff `α κ > θN`. -/
theorem productive_amenity (v p₀ κ a a' : ℝ) :
    P.wage v a' (p₀ + κ * a') - P.wage v a (p₀ + κ * a) = (P.α * κ - P.θN) / P.D * (a' - a) := by
  have hD := P.D_pos.ne'
  simp only [wage]
  field_simp
  ring

/-- **The quality-of-life index.** In any two cities in equilibrium at the
common utility `v`, amenity differences are revealed by prices:
`a₁ − a₂ = α (r₁ − r₂) − (w₁ − w₂)`, whatever the productivities. -/
theorem quality_of_life {v a₁ a₂ w₁ w₂ r₁ r₂ : ℝ} (h₁ : P.WorkerEq v a₁ w₁ r₁)
    (h₂ : P.WorkerEq v a₂ w₂ r₂) : a₁ - a₂ = P.α * (r₁ - r₂) - (w₁ - w₂) := by
  simp only [WorkerEq] at h₁ h₂
  linarith

end Params
end RosenRoback
end Econ

end
