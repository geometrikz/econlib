/-
# The policy-ineffectiveness proposition

Sargent and Wallace (1975), "'Rational' Expectations, the Optimal Monetary
Instrument, and the Optimal Money Supply Rule", JPE 83(2); Sargent and
Wallace (1976), JME 2; Lucas (1972); Romer, *Advanced Macroeconomics*,
§6.4 (Lucas supply with rational expectations).

**Setting.** A measure space `Ω` (a probability space in applications;
the results need only that `μ` is σ-finite on `F`) and a σ-algebra
`F ≤ mΩ` of information available when expectations are formed. All
variables are log deviations, `E[·] = μ[· | F]`.
* Lucas supply: `y = a (p − E p) + u` with `a > 0`.
* Aggregate demand (quantity equation, velocity normalised): `m − p = y`.
* Money rule with feedback: `m = g x + e`, where `x` is a signal and `g`
  the feedback coefficient chosen by the central bank.
* Shocks `e` (monetary) and `u` (supply) are integrable and unanticipated:
  `E e = E u = 0`.
`IsEq` collects the two equilibrium equations (a.s.); it is a
rational-expectations equilibrium under the standing assumptions
`F ≤ mΩ`, σ-finiteness and the conditions on `x, e, u`, which each
result assumes.

**Results.**
* `output_eq`: if the rule only uses public information (`x`
  `F`-measurable), every equilibrium has `y = (a e + u)/(1 + a)` a.s.:
  output does not depend on the systematic part of policy (`g`, `x`):
  **policy ineffectiveness** (`policy_ineffective` compares two rules).
* `expected_price`, `price_eq`: `E p = g x` and
  `p = g x + (e − u)/(1 + a)` a.s.: systematic policy moves only prices.
* `only_surprises_matter`: `y = a/(1 + a)·(m − E m) + u/(1 + a)` with
  `0 < a/(1 + a) < 1`: output responds only to unanticipated money.
* `output_eq_general`, `information_advantage`: if the bank's signal is
  not public, `y = (a (g (x − E x) + e) + u)/(1 + a)`, and two rules
  `g ≠ g'` give outputs differing by `a (g − g')(x − E x)/(1 + a)`: the
  proposition rests on the absence of an information advantage.
* `exists_eq_general`: an equilibrium exists for every rule, public or
  private signal.

**Deviations.** Static one-period reduced form (in Sargent–Wallace the
feedback is on lagged equilibrium output inside a dynamic model; here `x`
is an exogenous signal); the quantity equation replaces their IS–LM
demand block; linear supply and demand; no constant in the money rule
(absorbed in `x`).
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

@[expose] public section

noncomputable section

namespace Econ
namespace PolicyIneffectiveness

open MeasureTheory Filter

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {F : MeasurableSpace Ω}

/-- The equilibrium equations of the Lucas–Sargent–Wallace economy with
supply slope `a`, rule `m = g x + e` and supply shock `u` (a
rational-expectations equilibrium under the standing assumptions of the
theorems below). -/
def IsEq (μ : Measure Ω) (F : MeasurableSpace Ω) (a g : ℝ) (x e u p y : Ω → ℝ) : Prop :=
  Integrable p μ ∧ Integrable y μ ∧
    y =ᵐ[μ] a • (p - μ[p | F]) + u ∧ g • x + e - p =ᵐ[μ] y

/-- Expectations of output vanish in equilibrium. -/
theorem condExp_y (hF : F ≤ mΩ) [SigmaFinite (μ.trim hF)] {a g : ℝ} {x e u p y : Ω → ℝ}
    (hu : Integrable u μ) (hu0 : μ[u | F] =ᵐ[μ] 0) (h : IsEq μ F a g x e u p y) :
    μ[y | F] =ᵐ[μ] 0 := by
  obtain ⟨hp, -, hy, -⟩ := h
  have hpp : Integrable (p - μ[p | F]) μ := hp.sub integrable_condExp
  have c1 : μ[y | F] =ᵐ[μ] μ[a • (p - μ[p | F]) + u | F] := condExp_congr_ae hy
  have c2 : μ[a • (p - μ[p | F]) + u | F] =ᵐ[μ] μ[a • (p - μ[p | F]) | F] + μ[u | F] :=
    condExp_add (hpp.smul a) hu F
  have c3 : μ[a • (p - μ[p | F]) | F] =ᵐ[μ] a • μ[p - μ[p | F] | F] := condExp_smul a _ F
  have c4 : μ[p - μ[p | F] | F] =ᵐ[μ] μ[p | F] - μ[μ[p | F] | F] :=
    condExp_sub hp integrable_condExp F
  have c5 : μ[μ[p | F] | F] = μ[p | F] :=
    condExp_of_stronglyMeasurable hF stronglyMeasurable_condExp integrable_condExp
  filter_upwards [c1, c2, c3, c4, hu0] with ω e1 e2 e3 e4 e5
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at *
  rw [e1, e2, e3, e4, c5, e5]
  ring

/-- Expected prices with a possibly private signal: `E p = g E x` a.s. -/
theorem expected_price_general (hF : F ≤ mΩ) [SigmaFinite (μ.trim hF)] {a g : ℝ}
    {x e u p y : Ω → ℝ} (hxi : Integrable x μ) (he : Integrable e μ)
    (he0 : μ[e | F] =ᵐ[μ] 0) (hu : Integrable u μ) (hu0 : μ[u | F] =ᵐ[μ] 0)
    (h : IsEq μ F a g x e u p y) : μ[p | F] =ᵐ[μ] g • μ[x | F] := by
  have hyF := condExp_y hF hu hu0 h
  obtain ⟨hp, hyi, -, hm⟩ := h
  have hpe : p =ᵐ[μ] g • x + e - y := by
    filter_upwards [hm] with ω e1
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
    linarith
  have hgx : Integrable (g • x) μ := hxi.smul g
  have c1 : μ[p | F] =ᵐ[μ] μ[g • x + e - y | F] := condExp_congr_ae hpe
  have c2 : μ[g • x + e - y | F] =ᵐ[μ] μ[g • x + e | F] - μ[y | F] :=
    condExp_sub (hgx.add he) hyi F
  have c3 : μ[g • x + e | F] =ᵐ[μ] μ[g • x | F] + μ[e | F] := condExp_add hgx he F
  have c4 : μ[g • x | F] =ᵐ[μ] g • μ[x | F] := condExp_smul g x F
  filter_upwards [c1, c2, c3, c4, he0, hyF] with ω e1 e2 e3 e4 e5 e6
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at *
  rw [e1, e2, e3, e4, e5, e6]
  simp

/-- **Output with a possibly private signal**:
`y = (a (g (x − E x) + e) + u)/(1 + a)` a.s. -/
theorem output_eq_general (hF : F ≤ mΩ) [SigmaFinite (μ.trim hF)] {a g : ℝ} (ha : 0 < a)
    {x e u p y : Ω → ℝ} (hxi : Integrable x μ)
    (he : Integrable e μ) (he0 : μ[e | F] =ᵐ[μ] 0) (hu : Integrable u μ)
    (hu0 : μ[u | F] =ᵐ[μ] 0) (h : IsEq μ F a g x e u p y) :
    y =ᵐ[μ] fun ω => (a * (g * (x ω - μ[x | F] ω) + e ω) + u ω) / (1 + a) := by
  have hEp := expected_price_general hF hxi he he0 hu hu0 h
  obtain ⟨-, -, hy, hm⟩ := h
  filter_upwards [hEp, hy, hm] with ω e1 e2 e3
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at *
  rw [e1] at e2
  rw [eq_div_iff (by linarith)]
  nlinarith

/-- **Information advantage restores policy effectiveness**: with the same
signal and shocks, rules `g` and `g'` give outputs differing by
`a (g − g')(x − E x)/(1 + a)` a.s. -/
theorem information_advantage (hF : F ≤ mΩ) [SigmaFinite (μ.trim hF)] {a g g' : ℝ}
    (ha : 0 < a) {x e u p y p' y' : Ω → ℝ} (hxi : Integrable x μ)
    (he : Integrable e μ) (he0 : μ[e | F] =ᵐ[μ] 0) (hu : Integrable u μ)
    (hu0 : μ[u | F] =ᵐ[μ] 0) (h : IsEq μ F a g x e u p y) (h' : IsEq μ F a g' x e u p' y') :
    y - y' =ᵐ[μ] fun ω => a * (g - g') * (x ω - μ[x | F] ω) / (1 + a) := by
  filter_upwards [output_eq_general hF ha hxi he he0 hu hu0 h,
    output_eq_general hF ha hxi he he0 hu hu0 h'] with ω e1 e2
  simp only [Pi.sub_apply]
  rw [e1, e2]
  field_simp
  ring

/-- **Expected prices absorb systematic policy**: `E p = g x` a.s. -/
theorem expected_price (hF : F ≤ mΩ) [SigmaFinite (μ.trim hF)] {a g : ℝ} {x e u p y : Ω → ℝ}
    (hx : StronglyMeasurable[F] x) (hxi : Integrable x μ) (he : Integrable e μ)
    (he0 : μ[e | F] =ᵐ[μ] 0) (hu : Integrable u μ) (hu0 : μ[u | F] =ᵐ[μ] 0)
    (h : IsEq μ F a g x e u p y) : μ[p | F] =ᵐ[μ] g • x := by
  have hyF := condExp_y hF hu hu0 h
  obtain ⟨hp, hyi, -, hm⟩ := h
  have hpe : p =ᵐ[μ] g • x + e - y := by
    filter_upwards [hm] with ω e1
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
    linarith
  have hgx : Integrable (g • x) μ := hxi.smul g
  have c1 : μ[p | F] =ᵐ[μ] μ[g • x + e - y | F] := condExp_congr_ae hpe
  have c2 : μ[g • x + e - y | F] =ᵐ[μ] μ[g • x + e | F] - μ[y | F] :=
    condExp_sub (hgx.add he) hyi F
  have c3 : μ[g • x + e | F] =ᵐ[μ] μ[g • x | F] + μ[e | F] := condExp_add hgx he F
  have c4 : μ[g • x | F] = g • x :=
    condExp_of_stronglyMeasurable hF (hx.const_smul g) hgx
  filter_upwards [c1, c2, c3, he0, hyF] with ω e1 e2 e3 e4 e5
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at *
  rw [e1, e2, e3, c4, e4, e5]
  simp

/-- **Policy ineffectiveness**: in every equilibrium
`y = (a e + u)/(1 + a)` a.s., whatever the feedback rule `(g, x)`. -/
theorem output_eq (hF : F ≤ mΩ) [SigmaFinite (μ.trim hF)] {a g : ℝ} (ha : 0 < a)
    {x e u p y : Ω → ℝ} (hx : StronglyMeasurable[F] x) (hxi : Integrable x μ)
    (he : Integrable e μ) (he0 : μ[e | F] =ᵐ[μ] 0) (hu : Integrable u μ)
    (hu0 : μ[u | F] =ᵐ[μ] 0) (h : IsEq μ F a g x e u p y) :
    y =ᵐ[μ] fun ω => (a * e ω + u ω) / (1 + a) := by
  have hEp := expected_price hF hx hxi he he0 hu hu0 h
  obtain ⟨-, -, hy, hm⟩ := h
  filter_upwards [hEp, hy, hm] with ω e1 e2 e3
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at *
  rw [e1] at e2
  rw [eq_div_iff (by linarith)]
  nlinarith

/-- Two central banks with different feedback rules produce the same
output in every equilibrium. -/
theorem policy_ineffective (hF : F ≤ mΩ) [SigmaFinite (μ.trim hF)] {a g g' : ℝ} (ha : 0 < a)
    {x x' e u p y p' y' : Ω → ℝ} (hx : StronglyMeasurable[F] x) (hxi : Integrable x μ)
    (hx' : StronglyMeasurable[F] x') (hxi' : Integrable x' μ)
    (he : Integrable e μ) (he0 : μ[e | F] =ᵐ[μ] 0) (hu : Integrable u μ)
    (hu0 : μ[u | F] =ᵐ[μ] 0) (h : IsEq μ F a g x e u p y) (h' : IsEq μ F a g' x' e u p' y') :
    y =ᵐ[μ] y' :=
  (output_eq hF ha hx hxi he he0 hu hu0 h).trans
    (output_eq hF ha hx' hxi' he he0 hu hu0 h').symm

/-- **Only surprises matter**: whatever the signal, equilibrium output
depends on money only through unanticipated money `m − E m`, with
coefficient `a/(1 + a) ∈ (0, 1)`. Policy ineffectiveness (public `x`) and
the information advantage (private `x`) are the two cases of whether
`g (x − E x)` vanishes. -/
theorem only_surprises_matter (hF : F ≤ mΩ) [SigmaFinite (μ.trim hF)] {a g : ℝ} (ha : 0 < a)
    {x e u p y : Ω → ℝ} (hxi : Integrable x μ)
    (he : Integrable e μ) (he0 : μ[e | F] =ᵐ[μ] 0) (hu : Integrable u μ)
    (hu0 : μ[u | F] =ᵐ[μ] 0) (h : IsEq μ F a g x e u p y) :
    y =ᵐ[μ] (a / (1 + a)) • (g • x + e - μ[g • x + e | F]) + (1 / (1 + a)) • u ∧
      0 < a / (1 + a) ∧ a / (1 + a) < 1 := by
  refine ⟨?_, by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  have hgx : Integrable (g • x) μ := hxi.smul g
  have c1 : μ[g • x + e | F] =ᵐ[μ] μ[g • x | F] + μ[e | F] := condExp_add hgx he F
  have c2 : μ[g • x | F] =ᵐ[μ] g • μ[x | F] := condExp_smul g x F
  filter_upwards [output_eq_general hF ha hxi he he0 hu hu0 h, c1, c2, he0] with ω e1 e2 e3 e4
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at *
  rw [e1, e2, e3, e4]
  field_simp
  ring

/-- **Equilibrium price**: `p = g x + (e − u)/(1 + a)` a.s. -/
theorem price_eq (hF : F ≤ mΩ) [SigmaFinite (μ.trim hF)] {a g : ℝ} (ha : 0 < a)
    {x e u p y : Ω → ℝ} (hx : StronglyMeasurable[F] x) (hxi : Integrable x μ)
    (he : Integrable e μ) (he0 : μ[e | F] =ᵐ[μ] 0) (hu : Integrable u μ)
    (hu0 : μ[u | F] =ᵐ[μ] 0) (h : IsEq μ F a g x e u p y) :
    p =ᵐ[μ] fun ω => g * x ω + (e ω - u ω) / (1 + a) := by
  have hy := output_eq hF ha hx hxi he he0 hu hu0 h
  obtain ⟨-, -, -, hm⟩ := h
  filter_upwards [hy, hm] with ω e1 e2
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at *
  have : p ω = g * x ω + e ω - y ω := by linarith
  rw [this, e1]
  field_simp
  ring

/-- **Existence** for every rule, whether or not the signal is public. -/
theorem exists_eq_general (hF : F ≤ mΩ) [SigmaFinite (μ.trim hF)] {a g : ℝ} (ha : 0 < a)
    {x e u : Ω → ℝ} (hxi : Integrable x μ)
    (he : Integrable e μ) (he0 : μ[e | F] =ᵐ[μ] 0) (hu : Integrable u μ)
    (hu0 : μ[u | F] =ᵐ[μ] 0) :
    ∃ p y, IsEq μ F a g x e u p y := by
  set c := 1 / (1 + a) with hc
  set z : Ω → ℝ := g • (x - μ[x | F]) + e with hz
  let y : Ω → ℝ := (a * c) • z + c • u
  let p : Ω → ℝ := g • x + (e - y)
  have hxx : Integrable (x - μ[x | F]) μ := hxi.sub integrable_condExp
  have hzi : Integrable z μ := (hxx.smul g).add he
  have hgx : Integrable (g • x) μ := hxi.smul g
  have hyi : Integrable y μ := (hzi.smul _).add (hu.smul _)
  have hey : Integrable (e - y) μ := he.sub hyi
  have hEz : μ[z | F] =ᵐ[μ] 0 := by
    have c1 : μ[z | F] =ᵐ[μ] μ[g • (x - μ[x | F]) | F] + μ[e | F] :=
      condExp_add (hxx.smul g) he F
    have c2 : μ[g • (x - μ[x | F]) | F] =ᵐ[μ] g • μ[x - μ[x | F] | F] := condExp_smul _ _ F
    have c3 : μ[x - μ[x | F] | F] =ᵐ[μ] μ[x | F] - μ[μ[x | F] | F] :=
      condExp_sub hxi integrable_condExp F
    have c4 : μ[μ[x | F] | F] = μ[x | F] :=
      condExp_of_stronglyMeasurable hF stronglyMeasurable_condExp integrable_condExp
    filter_upwards [c1, c2, c3, he0] with ω e1 e2 e3 e4
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at *
    rw [e1, e2, e3, c4, e4]; ring
  have hEy : μ[y | F] =ᵐ[μ] 0 := by
    have c1 : μ[y | F] =ᵐ[μ] μ[(a * c) • z | F] + μ[c • u | F] :=
      condExp_add (hzi.smul _) (hu.smul _) F
    have c2 : μ[(a * c) • z | F] =ᵐ[μ] (a * c) • μ[z | F] := condExp_smul _ _ F
    have c3 : μ[c • u | F] =ᵐ[μ] c • μ[u | F] := condExp_smul _ _ F
    filter_upwards [c1, c2, c3, hEz, hu0] with ω e1 e2 e3 e4 e5
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at *
    rw [e1, e2, e3, e4, e5]; ring
  have hEp : μ[p | F] =ᵐ[μ] g • μ[x | F] := by
    have c1 : μ[p | F] =ᵐ[μ] μ[g • x | F] + μ[e - y | F] := condExp_add hgx hey F
    have c2 : μ[g • x | F] =ᵐ[μ] g • μ[x | F] := condExp_smul _ _ F
    have c3 : μ[e - y | F] =ᵐ[μ] μ[e | F] - μ[y | F] := condExp_sub he hyi F
    filter_upwards [c1, c2, c3, he0, hEy] with ω e1 e2 e3 e4 e5
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at *
    rw [e1, e2, e3, e4, e5]; ring
  refine ⟨p, y, hgx.add hey, hyi, ?_, ?_⟩
  · filter_upwards [hEp] with ω e1
    simp only [p, y, hz, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at *
    rw [e1]
    have : (1 + a) * c = 1 := by rw [hc]; field_simp
    linear_combination (a * (g * (x ω - μ[x | F] ω) + e ω) + u ω) * this
  · filter_upwards with ω
    simp only [p, Pi.add_apply, Pi.sub_apply]
    ring

/-- **Existence** with a public signal. -/
theorem exists_eq (hF : F ≤ mΩ) [SigmaFinite (μ.trim hF)] {a g : ℝ} (ha : 0 < a)
    {x e u : Ω → ℝ} (hxi : Integrable x μ)
    (he : Integrable e μ) (he0 : μ[e | F] =ᵐ[μ] 0) (hu : Integrable u μ)
    (hu0 : μ[u | F] =ᵐ[μ] 0) :
    ∃ p y, IsEq μ F a g x e u p y :=
  exists_eq_general hF ha hxi he he0 hu hu0

end PolicyIneffectiveness
end Econ

end
