/-
# The Malthusian trap

Malthus (1798); Ashraf and Galor (2011), "Dynamics and Stagnation in the
Malthusian Epoch", AER; Galor, *Unified Growth Theory*, ch. 3; Clark,
*A Farewell to Alms*.

**Setting.** Output per person is `y = A L^{−α}` (fixed land; `α ∈ (0, 1)`
is the land share, i.e. the strength of diminishing returns to labor, and
`1 − α` the labor share), so log income is
`x = a − α ℓ` with `a = log A`, `ℓ = log L`. Population responds to income
relative to subsistence `ȳ > 0`: `L_{t+1}/L_t = (y_t/ȳ)^θ` with `θ > 0`
and `θ α < 1` (a sufficient condition for monotone convergence; `θα < 2`
would give oscillating convergence), i.e. `ℓ_{t+1} = ℓ_t + θ (x_t − log ȳ)`.
Technology may grow: `a_{t+1} = a_t + g` with `g ≥ 0` (`IsPath`).

**Results.**
* `income_law`: log income follows
  `x_{t+1} − x* = (1 − αθ)(x_t − x*)` with `x* = log ȳ + g/(αθ)`.
* `tendsto_income`: income converges to `ȳ e^{g/(αθ)}` from any initial
  population and technology.
* `malthusian_trap`: with constant technology (`g = 0`) income converges
  to subsistence `ȳ`, whatever the technology level.
* `population_absorbs`: with `g = 0`, log population converges to
  `(a₀ − log ȳ)/α`.
* `better_technology`: with `g = 0`, an economy with better technology
  `a₀ < a₀'` ends with the same (subsistence) income, its log population
  exceeds the other's by `(a₀' − a₀)/α` in the limit, and it is
  eventually more populous.
* `pop_growth_rate`: population growth converges to `g/α`: technological
  progress shows up as population growth (Ashraf–Galor).
* `xstar_gt`, `growth_raises_income`: with `g > 0` long-run income is above
  subsistence, and faster progress raises it.

**Deviations.** Deterministic, log-linear population response; no
fertility choice or human capital (the post-Malthusian transition of
unified growth theory is not modelled).
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace Econ
namespace Malthus

open Filter Topology Real

structure Params where
  α : ℝ
  θ : ℝ
  ybar : ℝ
  g : ℝ
  hα : 0 < α
  hα1 : α < 1
  hθ : 0 < θ
  hθα : θ * α < 1
  hy : 0 < ybar
  hg : 0 ≤ g

namespace Params
variable (P : Params)

/-- Log income per person. -/
def x (a ℓ : ℕ → ℝ) (t : ℕ) : ℝ := a t - P.α * ℓ t

/-- A Malthusian path of log technology `a` and log population `ℓ`. -/
def IsPath (a ℓ : ℕ → ℝ) : Prop :=
  (∀ t, a (t + 1) = a t + P.g) ∧ ∀ t, ℓ (t + 1) = ℓ t + P.θ * (P.x a ℓ t - log P.ybar)

/-- Long-run log income. -/
def xstar : ℝ := log P.ybar + P.g / (P.α * P.θ)

theorem income_law {a ℓ : ℕ → ℝ} (h : P.IsPath a ℓ) (t : ℕ) :
    P.x a ℓ (t + 1) - P.xstar = (1 - P.α * P.θ) * (P.x a ℓ t - P.xstar) := by
  unfold x xstar
  rw [h.1 t, h.2 t]
  unfold x
  have hq : P.α * P.θ * (P.g / (P.α * P.θ)) = P.g :=
    mul_div_cancel₀ _ (mul_pos P.hα P.hθ).ne'
  linear_combination -hq

theorem income_closed {a ℓ : ℕ → ℝ} (h : P.IsPath a ℓ) (t : ℕ) :
    P.x a ℓ t - P.xstar = (1 - P.α * P.θ) ^ t * (P.x a ℓ 0 - P.xstar) := by
  induction t with
  | zero => simp
  | succ n ih => rw [P.income_law h n, ih, pow_succ]; ring

theorem rate_mem : 0 ≤ 1 - P.α * P.θ ∧ 1 - P.α * P.θ < 1 := by
  have := mul_pos P.hα P.hθ
  constructor <;> nlinarith [P.hθα]

/-- **Income converges** to `x* = log ȳ + g/(αθ)`. -/
theorem tendsto_income {a ℓ : ℕ → ℝ} (h : P.IsPath a ℓ) :
    Tendsto (P.x a ℓ) atTop (𝓝 P.xstar) := by
  obtain ⟨h0, h1⟩ := P.rate_mem
  have hp : Tendsto (fun t : ℕ => (1 - P.α * P.θ) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  have := (hp.mul_const (P.x a ℓ 0 - P.xstar)).add_const P.xstar
  rw [zero_mul, zero_add] at this
  refine this.congr fun t => ?_
  linarith [P.income_closed h t]

/-- **The Malthusian trap**: with constant technology income converges to
subsistence, whatever the technology level. -/
theorem malthusian_trap (hg0 : P.g = 0) {a ℓ : ℕ → ℝ} (h : P.IsPath a ℓ) :
    Tendsto (fun t => exp (P.x a ℓ t)) atTop (𝓝 P.ybar) := by
  have hx := P.tendsto_income h
  have : P.xstar = log P.ybar := by unfold xstar; rw [hg0, zero_div, add_zero]
  rw [this] at hx
  have := (continuous_exp.tendsto _).comp hx
  rwa [exp_log P.hy] at this

/-- **Population absorbs technology**: with constant technology `a₀`, log
population converges to `(a₀ − log ȳ)/α`. -/
theorem population_absorbs (hg0 : P.g = 0) {a ℓ : ℕ → ℝ} (h : P.IsPath a ℓ) :
    Tendsto ℓ atTop (𝓝 ((a 0 - log P.ybar) / P.α)) := by
  have ha : ∀ t, a t = a 0 := by
    intro t; induction t with
    | zero => rfl
    | succ n ih => rw [h.1 n, ih, hg0, add_zero]
  have hx := P.tendsto_income h
  have hxs : P.xstar = log P.ybar := by unfold xstar; rw [hg0, zero_div, add_zero]
  rw [hxs] at hx
  have hℓ : ℓ = fun t => (a 0 - P.x a ℓ t) / P.α := by
    funext t; unfold x; rw [ha t]; field_simp [P.hα.ne']; ring
  rw [hℓ]
  exact ((tendsto_const_nhds.sub hx).div_const P.α)

/-- **A better technology raises population, not income**: two economies
with constant technologies `a₀ < a₀'` both converge to subsistence income,
the log-population gap converges to `(a₀' − a₀)/α`, and the better-technology
economy is eventually more populous. -/
theorem better_technology (hg0 : P.g = 0) {a ℓ a' ℓ' : ℕ → ℝ} (h : P.IsPath a ℓ)
    (h' : P.IsPath a' ℓ') (hA : a 0 < a' 0) :
    Tendsto (fun t => exp (P.x a ℓ t)) atTop (𝓝 P.ybar) ∧
      Tendsto (fun t => exp (P.x a' ℓ' t)) atTop (𝓝 P.ybar) ∧
      Tendsto (fun t => ℓ' t - ℓ t) atTop (𝓝 ((a' 0 - a 0) / P.α)) ∧
      ∀ᶠ t in atTop, ℓ t < ℓ' t := by
  have hgap : Tendsto (fun t => ℓ' t - ℓ t) atTop (𝓝 ((a' 0 - a 0) / P.α)) := by
    have := (P.population_absorbs hg0 h').sub (P.population_absorbs hg0 h)
    convert this using 2; ring
  refine ⟨P.malthusian_trap hg0 h, P.malthusian_trap hg0 h', hgap, ?_⟩
  have hpos : (0 : ℝ) < (a' 0 - a 0) / P.α := div_pos (by linarith) P.hα
  filter_upwards [hgap.eventually (lt_mem_nhds hpos)] with t ht
  linarith

/-- **Population growth converges to `g/α`** (Ashraf–Galor): technological
progress is absorbed by population growth. -/
theorem pop_growth_rate {a ℓ : ℕ → ℝ} (h : P.IsPath a ℓ) :
    Tendsto (fun t => ℓ (t + 1) - ℓ t) atTop (𝓝 (P.g / P.α)) := by
  have hx := ((P.tendsto_income h).sub_const (log P.ybar)).const_mul P.θ
  have : P.θ * (P.xstar - log P.ybar) = P.g / P.α := by
    unfold xstar; field_simp [P.hα.ne', P.hθ.ne']; ring
  rw [this] at hx
  refine hx.congr fun t => ?_
  rw [h.2 t]; ring

/-- With technological progress, long-run income is above subsistence. -/
theorem xstar_gt (hg : 0 < P.g) : log P.ybar < P.xstar := by
  unfold xstar; have := div_pos hg (mul_pos P.hα P.hθ); linarith

/-- **Faster technological progress raises long-run income.** -/
theorem growth_raises_income (Q : Params) (hα : P.α = Q.α) (hθ : P.θ = Q.θ)
    (hy : P.ybar = Q.ybar) (hgg : P.g < Q.g) : P.xstar < Q.xstar := by
  unfold xstar; rw [hα, hθ, hy]
  have := mul_pos Q.hα Q.hθ
  have : P.g / (Q.α * Q.θ) < Q.g / (Q.α * Q.θ) := div_lt_div_of_pos_right hgg this
  linarith

/-- Paths exist from any initial technology and population. -/
theorem exists_path (a0 ℓ0 : ℝ) : ∃ a ℓ, P.IsPath a ℓ ∧ a 0 = a0 ∧ ℓ 0 = ℓ0 := by
  let a : ℕ → ℝ := fun t => a0 + t * P.g
  let ℓ : ℕ → ℝ := fun t => Nat.rec ℓ0 (fun n l => l + P.θ * (a n - P.α * l - log P.ybar)) t
  refine ⟨a, ℓ, ⟨fun t => ?_, fun t => ?_⟩, by simp [a], rfl⟩
  · simp only [a]; push_cast; ring
  · rfl

end Params
end Malthus
end Econ

end
