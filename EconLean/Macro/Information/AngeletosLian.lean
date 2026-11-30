/-
# Incomplete information dampens general-equilibrium feedback (Angeletos–Lian)

Angeletos and Lian (2018), "Forward Guidance without Common Knowledge",
AER, §II–III; Angeletos and Lian (2023), "Dampening General Equilibrium:
Incomplete Information and Bounded Rationality", *Handbook of Economic
Expectations*, §3. The beauty-contest form `a_i = φ E_i θ + γ E_i ā` and
its higher-order-expectation expansion go back to Morris and Shin (2002,
AER) and Angeletos and Pavan (2007, Econometrica).

**Setting.** A continuum of agents choose `a_i = φ E_i θ + γ E_i ā`: `φ` is
the partial-equilibrium (direct) effect of the fundamental `θ` and `γ < 1`
the general-equilibrium feedback from the aggregate action `ā` (`γ > 0`
strategic complementarity, e.g. Keynesian income–spending feedback; `γ < 0`
substitutability, e.g. price feedback). The prior is `θ ~ N(0, 1/α)` and
agent `i` sees a private signal `x_i = θ + ε_i` with precision `β`, so
`E_i θ = λ x_i` with `λ = β/(α + β) ∈ (0, 1)`. In a linear equilibrium
`a_i = κ x_i`, so `ā = κ θ` and `E_i ā = κ λ x_i`; the fixed point is
`κ = φ λ + γ κ λ` (`IsEq`). Under common knowledge of `θ` (full
information) the aggregate response is `κ* = φ/(1 − γ)` (`fullInfo`).

**Results.**
* `isEq_iff`: the linear equilibrium is unique, `κ = φλ/(1 − γλ)`.
* `kappa_eq_fullInfo` (a definitional rewriting): the closed form is the
  full-information formula with PE effect `φλ` and GE feedback `γλ`;
  `ge_dampened`: `|γλ| < |γ|`, so **GE feedback is dampened for either
  sign of `γ`**.
* `hasSum_higherOrder`: the equilibrium is the sum over the belief
  hierarchy, `κ = Σ_h φ γ^h Ē^{h+1}` where `avgExp h = λ^h` is the
  coefficient of the order-`h` average expectation `Ē^h θ = λ^h θ`, whenever
  `|γλ| < 1`.
* `attenuation`: with `φ > 0`, `0 < κ < κ*`; `full_info_limit`: as private
  information becomes perfect (`β → ∞`), `κ → κ*`.
* `ratio_lt_iff`, `one_lt_ratio_iff`: the net response relative to
  `λκ*` (first-order beliefs times the full-information response),
  `ratio = κ/(λκ*)`, is below 1 iff `γ > 0` and above 1 iff `γ < 0`: with
  complementarity the dampened feedback lowers the response, with
  substitutability the dampened offsetting force raises it.
* `ratio_strictAnti`: `ratio` (and so `κ/κ* = λ · ratio`,
  `kappa_div_fullInfo`) strictly falls as the GE feedback `γ` rises.
* `attenuation_strictMono_lam`: more precise private information, less
  attenuation `κ/κ*`, for every `γ < 1`; `ratio_strictMono_lam` /
  `ratio_strictAnti_lam`: `ratio` rises in `λ` if `γ > 0` and falls if
  `γ < 0`.

**Deviations.** Static representation; AL's dynamic forward-guidance
horizon effect (discounting compounding with the horizon) is not
formalized; Gaussian updating is summarized by the shrinkage `λ`; linear
equilibria only.
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace Econ
namespace AngeletosLian

/-- Primitives: PE effect `φ`, GE feedback `γ < 1`, prior precision `α`,
private-signal precision `β`. -/
structure Params where
  φ : ℝ
  γ : ℝ
  α : ℝ
  β : ℝ
  hγ : γ < 1
  hα : 0 < α
  hβ : 0 < β

namespace Params

variable (P : Params)

/-- Bayesian shrinkage: `E_i θ = λ x_i`. -/
def lam : ℝ := P.β / (P.α + P.β)

theorem lam_pos : 0 < P.lam := div_pos P.hβ (add_pos P.hα P.hβ)

theorem lam_lt_one : P.lam < 1 := by
  rw [lam, div_lt_one (add_pos P.hα P.hβ)]; linarith [P.hα]

theorem one_sub_gl_pos : 0 < 1 - P.γ * P.lam := by
  have h1 := P.lam_pos; have h2 := P.lam_lt_one; have := P.hγ
  rcases le_or_gt P.γ 0 with h | h
  · nlinarith
  · nlinarith

/-- The linear-equilibrium fixed point. -/
def IsEq (κ : ℝ) : Prop := κ = P.φ * P.lam + P.γ * κ * P.lam

/-- The equilibrium response. -/
def kappa : ℝ := P.φ * P.lam / (1 - P.γ * P.lam)

/-- The full-information response `φ/(1 − γ)`. -/
def fullInfo (φ γ : ℝ) : ℝ := φ / (1 - γ)

/-- **Uniqueness and closed form.** -/
theorem isEq_iff (κ : ℝ) : P.IsEq κ ↔ κ = P.kappa := by
  have h := P.one_sub_gl_pos.ne'
  unfold IsEq kappa
  constructor
  · intro e; rw [eq_div_iff h]; linarith
  · intro e; rw [e]; linear_combination div_mul_cancel₀ (P.φ * P.lam) h

theorem kappa_isEq : P.IsEq P.kappa := (P.isEq_iff _).2 rfl

/-- The closed form is the full-information formula with PE effect `φλ`
and GE feedback `γλ` (a definitional rewriting). -/
theorem kappa_eq_fullInfo : P.kappa = fullInfo (P.φ * P.lam) (P.γ * P.lam) := rfl

/-- **GE feedback is dampened for either sign.** -/
theorem ge_dampened (h : P.γ ≠ 0) : |P.γ * P.lam| < |P.γ| := by
  rw [abs_mul, abs_of_pos P.lam_pos]
  have := abs_pos.2 h
  nlinarith [P.lam_lt_one]

/-- The coefficient of the order-`h` average expectation: `Ē^h θ = λ^h θ`
(`Ē¹θ = λθ` from `E_i θ = λ x_i`, and averaging `E_i[λ^h θ]` gives
`λ^{h+1} θ`). -/
def avgExp (h : ℕ) : ℝ := P.lam ^ h

theorem avgExp_succ (h : ℕ) : P.avgExp (h + 1) = P.lam * P.avgExp h := by
  simp [avgExp, pow_succ, mul_comm]

/-- **The belief hierarchy**: `κ = Σ_h φ γ^h Ē^{h+1}`. -/
theorem hasSum_higherOrder (hγ' : -1 < P.γ * P.lam) :
    HasSum (fun h : ℕ => P.φ * P.γ ^ h * P.avgExp (h + 1)) P.kappa := by
  have habs : |P.γ * P.lam| < 1 := by
    rw [abs_lt]; exact ⟨hγ', by linarith [P.one_sub_gl_pos]⟩
  have hs := (hasSum_geometric_of_abs_lt_one habs).mul_left (P.φ * P.lam)
  convert hs using 1
  · funext h; rw [avgExp, mul_pow, pow_succ]; ring
  · rw [kappa, div_eq_mul_inv]

/-- **Attenuation**: `0 < κ < κ*` when `φ > 0`. -/
theorem attenuation (hφ : 0 < P.φ) : 0 < P.kappa ∧ P.kappa < fullInfo P.φ P.γ := by
  have h0 := P.lam_pos; have h1 := P.lam_lt_one; have h2 := P.one_sub_gl_pos
  have h3 : 0 < 1 - P.γ := by linarith [P.hγ]
  refine ⟨div_pos (mul_pos hφ h0) h2, ?_⟩
  unfold kappa fullInfo
  rw [div_lt_div_iff₀ h2 h3]
  -- `φλ(1 − γ) < φ(1 − γλ)` iff `λ − γλ < 1 − γλ`
  nlinarith [mul_pos hφ (by linarith : (0:ℝ) < 1 - P.lam)]

/-- **Full-information limit**: as the private-signal precision `β → ∞`,
the equilibrium response tends to the full-information response. -/
theorem full_info_limit (φ γ α : ℝ) (hγ : γ < 1) (hα : 0 < α) :
    Filter.Tendsto (fun β => φ * (β / (α + β)) / (1 - γ * (β / (α + β)))) Filter.atTop
      (nhds (fullInfo φ γ)) := by
  have hl : Filter.Tendsto (fun β : ℝ => β / (α + β)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun β : ℝ => 1 - α / (α + β)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_left _ _ Filter.tendsto_id))
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with β hβ
    field_simp; ring
  have h3 : (1 : ℝ) - γ * 1 ≠ 0 := by linarith
  have := ((tendsto_const_nhds (x := φ)).mul hl).div
    ((tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := γ)).mul hl)) h3
  simp only [mul_one, fullInfo] at this ⊢
  exact this

/-- The response relative to the first-order belief and full-information
response: `κ/(λκ*) = (1 − γ)/(1 − γλ)`. -/
def ratio : ℝ := (1 - P.γ) / (1 - P.γ * P.lam)

theorem kappa_eq_ratio : P.kappa = P.lam * fullInfo P.φ P.γ * P.ratio := by
  have h2 := P.one_sub_gl_pos.ne'
  have h3 : 1 - P.γ ≠ 0 := by linarith [P.hγ]
  unfold kappa fullInfo ratio; field_simp

/-- `κ/κ* = λ · ratio`. -/
theorem kappa_div_fullInfo (hφ : P.φ ≠ 0) : P.kappa / fullInfo P.φ P.γ = P.lam * P.ratio := by
  have h3 : 1 - P.γ ≠ 0 := by linarith [P.hγ]
  rw [P.kappa_eq_ratio]
  have : fullInfo P.φ P.γ ≠ 0 := div_ne_zero hφ h3
  field_simp

/-- **Net response below `λκ*` iff complementarity.** -/
theorem ratio_lt_iff : P.ratio < 1 ↔ 0 < P.γ := by
  have h2 := P.one_sub_gl_pos; have h1 := P.lam_lt_one
  rw [ratio, div_lt_one h2]
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

/-- **Net response above `λκ*` iff substitutability.** -/
theorem one_lt_ratio_iff : 1 < P.ratio ↔ P.γ < 0 := by
  have h2 := P.one_sub_gl_pos; have h1 := P.lam_lt_one
  rw [ratio, one_lt_div h2]
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

/-- **More GE feedback, more attenuation**: for two economies differing
only in `γ`, `ratio` (hence `κ/κ* = λ · ratio`) is strictly lower in the one
with the larger `γ`. -/
theorem ratio_strictAnti (P' : Params) (hα : P.α = P'.α) (hβ : P.β = P'.β)
    (h : P.γ < P'.γ) : P'.ratio < P.ratio := by
  have hl : P.lam = P'.lam := by simp [lam, hα, hβ]
  have h2 := P.one_sub_gl_pos; have h2' := P'.one_sub_gl_pos
  have h1 := P.lam_lt_one
  unfold ratio
  rw [← hl] at h2' ⊢
  rw [div_lt_div_iff₀ h2' h2]
  nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h1)]

/-- **More precise private information, less attenuation**:
`κ/κ* = λ · ratio` rises in `λ` for every `γ < 1`. -/
theorem attenuation_strictMono_lam (P' : Params) (hγe : P.γ = P'.γ)
    (h : P.lam < P'.lam) : P.lam * P.ratio < P'.lam * P'.ratio := by
  have h2 := P.one_sub_gl_pos; have h2' := P'.one_sub_gl_pos
  have h3 : 0 < 1 - P.γ := by linarith [P.hγ]
  unfold ratio
  rw [← hγe] at h2' ⊢
  rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ h2 h2']
  nlinarith [mul_pos h3 (sub_pos.2 h)]

/-- `ratio` falls in `λ` under substitutability `γ < 0`. -/
theorem ratio_strictAnti_lam (P' : Params) (hγe : P.γ = P'.γ) (hγ0 : P.γ < 0)
    (h : P.lam < P'.lam) : P'.ratio < P.ratio := by
  have h2 := P.one_sub_gl_pos; have h2' := P'.one_sub_gl_pos
  have h3 : 0 < 1 - P.γ := by linarith [P.hγ]
  unfold ratio
  rw [← hγe] at h2' ⊢
  rw [div_lt_div_iff₀ h2' h2]
  nlinarith [mul_pos (mul_pos h3 (neg_pos.2 hγ0)) (sub_pos.2 h)]

/-- `ratio` rises in `λ` under complementarity `γ > 0`. -/
theorem ratio_strictMono_lam (P' : Params) (hγe : P.γ = P'.γ) (hγ0 : 0 < P.γ)
    (h : P.lam < P'.lam) : P.ratio < P'.ratio := by
  have h2 := P.one_sub_gl_pos; have h2' := P'.one_sub_gl_pos
  have h3 : 0 < 1 - P.γ := by linarith [P.hγ]
  unfold ratio
  rw [← hγe] at h2' ⊢
  rw [div_lt_div_iff₀ h2 h2']
  nlinarith [mul_pos (mul_pos h3 hγ0) (sub_pos.2 h)]

end Params
end AngeletosLian
end Econ

end
