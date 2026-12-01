/-
# Brunnermeier–Sannikov: the loss spiral in a tractable Markov equilibrium

The economic idea is from Brunnermeier and Sannikov (2014), "A Macroeconomic
Model with a Financial Sector", AER (which has risk-neutral experts). The
equations are those of the log-utility "basic" model in Brunnermeier and
Sannikov (2016), "Macro, Money and Finance: A Continuous-Time Approach",
Handbook of Macroeconomics 2B, §3.

**Setting.** Capital `K` evolves as `dK/K = (Φ(ι) − δ) dt + σ dZ`. Experts
produce `a` per unit of capital, households `a_h < a`. Both have log utility
with discount rate `ρ`, so each consumes `ρ` times its net worth.
Investment is `ι = (q − 1)/κ`, the optimal rate for the Handbook's
`Φ(ι) = log(κι + 1)/κ` with goods cost `ι`. The state is
the experts' wealth share `η ∈ (0, 1)`. Experts hold the share `ψ` of capital
and households hold the rest, financed by riskless debt. In a Markov
equilibrium the capital price `q(η)` has volatility `σ^q`, and `η` has
volatility `σ^η`.

**Markov-equilibrium conditions at `η`** (`IsMarkovEq`):
* goods market: `ρ q = ψ a + (1 − ψ) a_h − ι(q)`;
* Itô's lemma for `q(η)`: `σ^q q = q'(η) η σ^η`;
* the wealth share's volatility: `σ^η = (ψ/η − 1)(σ + σ^q)`;
* capital allocation, from the log investors' portfolio conditions. If
  `ψ < 1` (households hold some capital), the productivity gap equals the
  difference in required risk premia:
  `(a − a_h)/q = (ψ/η − (1 − ψ)/(1 − η)) (σ + σ^q)²`. If `ψ = 1`, the gap is
  at least the experts' premium, `(a − a_h)/q ≥ (σ + σ^q)²/η`;
* total capital-return volatility `σ + σ^q > 0`.

**Results.**
* `q_eq`: `q = q̄(ψ) := (1 + κ(ψ a + (1 − ψ) a_h))/(1 + κρ)`; `fire_sale`:
  `q < q̄(1)` iff `ψ < 1`, so capital is sold at a discount exactly when it is
  misallocated to households.
* `spiral_identity` and `amplification`, the **loss spiral**:
  `σ + σ^q = σ / (1 − (ψ − η) q'/q)`. The denominator is positive (because
  `σ + σ^q > 0` is assumed, which selects the economically relevant root).
  If `q' ≥ 0`, total volatility is at least `σ`. It is strictly above `σ` when
  `q' > 0` and experts are levered (`ψ > η`).
* `psi_crisis` and `eta_le_psi`: in the crisis region
  `ψ = η + η(1 − η)(a − a_h)/(q (σ + σ^q)²) > η`, so experts are always at
  least fully invested and strictly levered when households hold capital.
* `crisis_near_zero`: at any `η < η* := σ² q̄(1)/(a − a_h)` with `q' ≥ 0`
  there, households hold capital (`ψ < 1`). So wherever the capital price is
  nondecreasing, states near `η = 0` are in the crisis region.
* `normal_times`: where `ψ ≡ 1` locally, `σ^q = 0`, so there is no
  amplification.
* `corner_isMarkovEq`: if `η* < 1`, the "normal times" corner `ψ ≡ 1`,
  `q ≡ q̄(1)`, `σ^q ≡ 0` satisfies the pointwise conditions on `[η*, 1)`. In
  the global solution the normal region `[η^ψ, 1)` is typically smaller,
  since `σ^q > 0` as `ψ ↑ 1`.
* `crisis_witness`: the crisis branch is satisfiable too. There is a state
  with `ψ < 1`, `ψ > η`, `q' > 0` and `σ^q > 0`, so the loss spiral is
  active there.

**Deviations.** We impose the equilibrium conditions pointwise on a set `U`
of states (possibly a single point, where `q'(η)` is then a free number) and
do not solve the global ODE for `q(η)` on `(0, 1)`, as the papers do
numerically. The results are therefore local implications of the equilibrium
conditions, which is also how the papers derive them. They are not properties
of the solved equilibrium, such as existence, monotonicity of `q`, or the
location of the boundary `η^ψ`. `DifferentiableAt q η` excludes the boundary
state `η^ψ`, where `q` generally has a kink.
The drift of `η`, the boundary behavior at `η = 0`,
and the stationary distribution are not formalized. Capital-return volatility
is assumed positive (the direction of the fundamental shock). Experts and
households have the same discount rate `ρ` (the Handbook allows `ρ_e ≠ ρ_h`,
in which case the goods market reads `(η ρ_e + (1 − η) ρ_h) q = …` and `q`
depends on `η` as well as `ψ`). Equal rates are what make `q` a function of
`ψ` alone (`q_eq`, `fire_sale`); they also mean the economy has no
nondegenerate stationary distribution. Depreciation
and `Φ` enter only through the drift, so they do not appear.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

noncomputable section

namespace Econ
namespace BruSan

open Filter Topology Set

/-- Parameters: expert and household productivity `a > a_h ≥ 0`, discount
rate `ρ`, adjustment cost `κ`, fundamental volatility `σ`. -/
structure Params where
  a : ℝ
  ah : ℝ
  ρ : ℝ
  κ : ℝ
  σ : ℝ
  hah : 0 ≤ ah
  hlt : ah < a
  hρ : 0 < ρ
  hκ : 0 < κ
  hσ : 0 < σ

namespace Params

variable (P : Params)

/-- The capital price consistent with goods-market clearing when experts hold
the share `ψ` of capital. -/
def qOf (ψ : ℝ) : ℝ := (1 + P.κ * (ψ * P.a + (1 - ψ) * P.ah)) / (1 + P.κ * P.ρ)

/-- The threshold `η* = σ² q̄(1)/(a − a_h)` below which the economy must be in
the crisis region. -/
def etaStar : ℝ := P.σ ^ 2 * P.qOf 1 / (P.a - P.ah)

/-- **Markov-equilibrium conditions** on a set `U ⊆ (0, 1)` of wealth
shares, for the capital price `q`, the experts' capital share `ψ`, and the
volatilities `σq` (of `q`) and `ση` (of `η`). -/
def IsMarkovEq (U : Set ℝ) (q ψ σq ση : ℝ → ℝ) : Prop :=
  U ⊆ Ioo 0 1 ∧ ∀ η ∈ U,
    0 ≤ ψ η ∧ ψ η ≤ 1 ∧
    P.ρ * q η = ψ η * P.a + (1 - ψ η) * P.ah - (q η - 1) / P.κ ∧
    DifferentiableAt ℝ q η ∧
    σq η * q η = deriv q η * η * ση η ∧
    ση η = (ψ η / η - 1) * (P.σ + σq η) ∧
    0 < P.σ + σq η ∧
    (ψ η < 1 → (P.a - P.ah) / q η = (ψ η / η - (1 - ψ η) / (1 - η)) * (P.σ + σq η) ^ 2) ∧
    (ψ η = 1 → (P.σ + σq η) ^ 2 / η ≤ (P.a - P.ah) / q η)

theorem qOf_pos {ψ : ℝ} (hψ : 0 ≤ ψ) (hψ1 : ψ ≤ 1) : 0 < P.qOf ψ := by
  have := P.hah; have := P.hlt; have := P.hρ; have := P.hκ
  unfold qOf
  have : 0 ≤ ψ * P.a + (1 - ψ) * P.ah := by
    have : 0 ≤ 1 - ψ := by linarith
    have : 0 ≤ P.a := by linarith
    positivity
  positivity

theorem qOf_strictMono : StrictMono P.qOf := by
  intro x y hxy
  have := P.hlt; have := P.hρ; have := P.hκ
  unfold qOf
  apply div_lt_div_of_pos_right _ (by positivity)
  have : P.κ * (x * (P.a - P.ah)) < P.κ * (y * (P.a - P.ah)) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hxy (by linarith)) P.hκ
  nlinarith

/-- **The capital price is pinned down by the experts' capital share.** -/
theorem q_eq {U : Set ℝ} {q ψ σq ση : ℝ → ℝ} (h : P.IsMarkovEq U q ψ σq ση) {η : ℝ}
    (hη : η ∈ U) : q η = P.qOf (ψ η) := by
  obtain ⟨-, -, hg, -⟩ := h.2 η hη
  have := P.hρ; have hκ := P.hκ
  unfold qOf
  rw [eq_div_iff (by positivity)]
  have hk : (q η - 1) / P.κ * P.κ = q η - 1 := div_mul_cancel₀ _ hκ.ne'
  linear_combination P.κ * hg - hk

theorem q_pos {U : Set ℝ} {q ψ σq ση : ℝ → ℝ} (h : P.IsMarkovEq U q ψ σq ση) {η : ℝ}
    (hη : η ∈ U) : 0 < q η := by
  rw [P.q_eq h hη]
  exact P.qOf_pos (h.2 η hη).1 (h.2 η hη).2.1

/-- **Fire sales:** the capital price is below its first-best level `q̄(1)`
exactly when households hold some capital. -/
theorem fire_sale {U : Set ℝ} {q ψ σq ση : ℝ → ℝ} (h : P.IsMarkovEq U q ψ σq ση) {η : ℝ}
    (hη : η ∈ U) : q η < P.qOf 1 ↔ ψ η < 1 := by
  rw [P.q_eq h hη]
  exact P.qOf_strictMono.lt_iff_lt

/-- **The loss-spiral identity:** `(σ + σ^q)(1 − (ψ − η) q'/q) = σ`. -/
theorem spiral_identity {U : Set ℝ} {q ψ σq ση : ℝ → ℝ} (h : P.IsMarkovEq U q ψ σq ση)
    {η : ℝ} (hη : η ∈ U) :
    (P.σ + σq η) * (1 - (ψ η - η) * deriv q η / q η) = P.σ := by
  obtain ⟨-, -, -, -, hito, hση, -⟩ := h.2 η hη
  have hq := P.q_pos h hη
  have hη0 : 0 < η := (h.1 hη).1
  rw [hση] at hito
  have key : (P.σ + σq η) * (ψ η - η) * deriv q η = σq η * q η := by
    rw [hito]; field_simp
  rw [mul_sub, mul_one, show (P.σ + σq η) * ((ψ η - η) * deriv q η / q η) =
    (P.σ + σq η) * (ψ η - η) * deriv q η / q η by ring, key, mul_div_cancel_right₀ _ hq.ne']
  ring

/-- **Experts hold at least their wealth share of capital**; in the crisis
region their capital share is `η + η(1 − η)(a − a_h)/(q (σ + σ^q)²) > η`. -/
theorem psi_crisis {U : Set ℝ} {q ψ σq ση : ℝ → ℝ} (h : P.IsMarkovEq U q ψ σq ση) {η : ℝ}
    (hη : η ∈ U) (hψ : ψ η < 1) :
    ψ η = η + η * (1 - η) * (P.a - P.ah) / (q η * (P.σ + σq η) ^ 2) ∧ η < ψ η := by
  obtain ⟨-, -, -, -, -, -, hs, hc, -⟩ := h.2 η hη
  have hq := P.q_pos h hη
  have ⟨h0, h1⟩ := h.1 hη
  have hc := hc hψ
  have h1' : 0 < 1 - η := by linarith
  have hlt := P.hlt
  have e : ψ η = η + η * (1 - η) * (P.a - P.ah) / (q η * (P.σ + σq η) ^ 2) := by
    field_simp at hc ⊢
    linear_combination -hc
  refine ⟨e, ?_⟩
  rw [e]
  have : 0 < η * (1 - η) * (P.a - P.ah) / (q η * (P.σ + σq η) ^ 2) := by
    have : 0 < P.a - P.ah := by linarith
    positivity
  linarith

theorem eta_le_psi {U : Set ℝ} {q ψ σq ση : ℝ → ℝ} (h : P.IsMarkovEq U q ψ σq ση) {η : ℝ}
    (hη : η ∈ U) : η ≤ ψ η := by
  rcases lt_or_eq_of_le (h.2 η hη).2.1 with hψ | hψ
  · exact (P.psi_crisis h hη hψ).2.le
  · rw [hψ]; exact (h.1 hη).2.le

/-- **Amplification.** Total capital-return volatility is
`σ / (1 − (ψ − η) q'/q)`, with a denominator that is positive because
`σ + σ^q > 0` is part of `IsMarkovEq`. With `q' ≥ 0` it is at
least `σ`, and strictly more when `q' > 0` and experts are levered. -/
theorem amplification {U : Set ℝ} {q ψ σq ση : ℝ → ℝ} (h : P.IsMarkovEq U q ψ σq ση)
    {η : ℝ} (hη : η ∈ U) :
    0 < 1 - (ψ η - η) * deriv q η / q η ∧
      P.σ + σq η = P.σ / (1 - (ψ η - η) * deriv q η / q η) ∧
      (0 ≤ deriv q η → P.σ ≤ P.σ + σq η) ∧
      (0 < deriv q η → η < ψ η → P.σ < P.σ + σq η) := by
  have hid := P.spiral_identity h hη
  have hs := (h.2 η hη).2.2.2.2.2.2.1
  have hσ := P.hσ
  have hq := P.q_pos h hη
  have hle := P.eta_le_psi h hη
  set D := 1 - (ψ η - η) * deriv q η / q η with hD
  have hDpos : 0 < D := by
    by_contra hneg
    have : (P.σ + σq η) * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le (not_lt.mp hneg)
    linarith
  refine ⟨hDpos, by rw [eq_div_iff hDpos.ne']; exact hid, fun hq' => ?_, fun hq' hψ => ?_⟩
  · have : D ≤ 1 := by
      have : 0 ≤ (ψ η - η) * deriv q η / q η := by
        have : 0 ≤ ψ η - η := by linarith
        positivity
      linarith
    nlinarith
  · have : D < 1 := by
      have : 0 < (ψ η - η) * deriv q η / q η := by
        have : 0 < ψ η - η := by linarith
        positivity
      linarith
    nlinarith

/-- **The crisis region near `η = 0`.** At any state below
`η* = σ² q̄(1)/(a − a_h)` where the capital price is nondecreasing, households
hold capital (`ψ < 1`) and capital trades at a fire-sale discount. -/
theorem crisis_near_zero {U : Set ℝ} {q ψ σq ση : ℝ → ℝ} (h : P.IsMarkovEq U q ψ σq ση)
    {η : ℝ} (hη : η ∈ U) (hq' : 0 ≤ deriv q η) (hlow : η < P.etaStar) :
    ψ η < 1 ∧ q η < P.qOf 1 := by
  have hψ : ψ η < 1 := by
    rcases lt_or_eq_of_le (h.2 η hη).2.1 with hψ | hψ
    · exact hψ
    · exfalso
      obtain ⟨-, -, -, -, -, -, -, -, hcorner⟩ := h.2 η hη
      have hc := hcorner hψ
      have hge := (P.amplification h hη).2.2.1 hq'
      have hqe : q η = P.qOf 1 := by rw [P.q_eq h hη, hψ]
      have hη0 := (h.1 hη).1
      have hσ := P.hσ
      have hgap : 0 < P.a - P.ah := by linarith [P.hlt]
      have hq := P.q_pos h hη
      rw [hqe] at hc hq
      have h1 : P.σ ^ 2 ≤ (P.σ + σq η) ^ 2 := by nlinarith
      have h2 : P.σ ^ 2 / η ≤ (P.a - P.ah) / P.qOf 1 :=
        (div_le_div_of_nonneg_right h1 hη0.le).trans hc
      rw [div_le_div_iff₀ hη0 hq] at h2
      unfold etaStar at hlow
      rw [lt_div_iff₀ hgap] at hlow
      nlinarith
  exact ⟨hψ, (P.fire_sale h hη).2 hψ⟩

/-- **Normal times:** where experts hold all capital on a neighborhood of `η`,
the capital price is locally constant, so `σ^q = 0` and there is no
amplification. -/
theorem normal_times {U : Set ℝ} {q ψ σq ση : ℝ → ℝ} (h : P.IsMarkovEq U q ψ σq ση)
    {η : ℝ} (hη : η ∈ U) (hloc : ∀ᶠ e in 𝓝 η, e ∈ U ∧ ψ e = 1) :
    σq η = 0 ∧ P.σ + σq η = P.σ := by
  have hconst : q =ᶠ[𝓝 η] fun _ => P.qOf 1 := by
    filter_upwards [hloc] with e he
    rw [P.q_eq h he.1, he.2]
  have hd : deriv q η = 0 := by
    rw [hconst.deriv_eq]; simp
  obtain ⟨-, -, -, -, hito, -⟩ := h.2 η hη
  have hq := P.q_pos h hη
  rw [hd, zero_mul, zero_mul] at hito
  have : σq η = 0 := by
    rcases mul_eq_zero.mp hito with h0 | h0
    · exact h0
    · exact absurd h0 hq.ne'
  exact ⟨this, by rw [this, add_zero]⟩

/-- **Non-vacuity: the normal-times corner.** If `η* < 1`, experts holding
all capital at the constant price `q̄(1)`, with `σ^q = 0` and
`σ^η = (1/η − 1)σ`, satisfies the Markov-equilibrium conditions on the
nonempty set `[η*, 1)`. (In the global solution the normal region is
typically a proper subset of it.) -/
theorem corner_isMarkovEq (hstar : P.etaStar < 1) :
    (Ico P.etaStar 1).Nonempty ∧ P.IsMarkovEq (Ico P.etaStar 1) (fun _ => P.qOf 1) (fun _ => 1) (fun _ => 0)
      (fun η => (1 / η - 1) * P.σ) := by
  have hσ := P.hσ; have hρ := P.hρ; have hκ := P.hκ
  have hgap : 0 < P.a - P.ah := by linarith [P.hlt]
  have hq : 0 < P.qOf 1 := P.qOf_pos zero_le_one le_rfl
  have hs0 : 0 < P.etaStar := by unfold etaStar; positivity
  refine ⟨⟨P.etaStar, le_rfl, hstar⟩, fun η hη => ⟨hs0.trans_le hη.1, hη.2⟩, fun η hη => ?_⟩
  have hη0 : 0 < η := hs0.trans_le hη.1
  refine ⟨zero_le_one, le_rfl, ?_, differentiableAt_const _, by simp, by ring, by simpa using hσ,
    fun h => absurd h (lt_irrefl 1), fun _ => ?_⟩
  · unfold qOf
    field_simp
    ring
  · simp only [add_zero]
    rw [div_le_div_iff₀ hη0 hq]
    have h1 := hη.1
    unfold etaStar at h1
    rw [div_le_iff₀ hgap] at h1
    linarith

/-- **Non-vacuity: the crisis branch.** There is a state `η₀` and a Markov
equilibrium at `η₀` in which households hold capital (`ψ < 1`), experts are
levered (`ψ > η₀`), the capital price is strictly increasing in `η`, and the
loss spiral is active (`σ^q > 0`). -/
theorem crisis_witness : ∃ (η₀ : ℝ) (q ψ σq ση : ℝ → ℝ), P.IsMarkovEq {η₀} q ψ σq ση ∧
    ψ η₀ < 1 ∧ η₀ < ψ η₀ ∧ 0 < deriv q η₀ ∧ 0 < σq η₀ := by
  have hσ := P.hσ; have hρ := P.hρ; have hκ := P.hκ; have hah := P.hah
  have hA : 0 < P.a - P.ah := by linarith [P.hlt]
  set Q := P.qOf 1 with hQ
  have hQpos : 0 < Q := P.qOf_pos zero_le_one le_rfl
  have hstar : 0 < P.etaStar := by unfold etaStar; positivity
  set η₀ := min (1 / 2) P.etaStar / 2 with hη₀
  have hη0 : 0 < η₀ := by
    have : 0 < min (1 / 2 : ℝ) P.etaStar := lt_min (by norm_num) hstar
    simp only [hη₀]; positivity
  have hη14 : η₀ ≤ 1 / 4 := by
    have := min_le_left (1 / 2 : ℝ) P.etaStar; simp only [hη₀]; linarith
  have hηs : η₀ ≤ P.etaStar / 2 := by
    have := min_le_right (1 / 2 : ℝ) P.etaStar; simp only [hη₀]; linarith
  set d := η₀ * (1 - η₀) * (P.a - P.ah) / (4 * P.σ ^ 2 * Q) with hd
  have hdpos : 0 < d := by
    have : 0 < 1 - η₀ := by linarith
    simp only [hd]; positivity
  have hd8 : d ≤ 1 / 8 := by
    -- d ≤ η₀ (a − a_h)/(4σ²Q) = η₀/(4η*) ≤ 1/8
    have h1 : d ≤ η₀ * (P.a - P.ah) / (4 * P.σ ^ 2 * Q) := by
      simp only [hd]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : η₀ * (1 - η₀) ≤ η₀ := by nlinarith
      nlinarith
    have h2 : η₀ * (P.a - P.ah) / (4 * P.σ ^ 2 * Q) = η₀ / (4 * P.etaStar) := by
      unfold etaStar; rw [← hQ]; field_simp
    rw [h2] at h1
    have : η₀ / (4 * P.etaStar) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  set ψ₀ := η₀ + d with hψ₀
  have hψ1 : ψ₀ < 1 := by simp only [hψ₀]; linarith
  have hψ0 : 0 ≤ ψ₀ := by simp only [hψ₀]; linarith
  set q₀ := P.qOf ψ₀ with hq₀
  have hq0 : 0 < q₀ := P.qOf_pos hψ0 hψ1.le
  have hqQ : q₀ < Q := P.qOf_strictMono hψ1
  set r := Real.sqrt (Q / q₀) with hr
  have hr1 : 1 < r := by
    rw [hr, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one (by rw [one_lt_div hq0]; exact hqQ)
  have hr2 : r ^ 2 = Q / q₀ := Real.sq_sqrt (by positivity)
  set s := 2 * P.σ * r with hs
  have hspos : 0 < s := by simp only [hs]; positivity
  have hsσ : P.σ < s := by simp only [hs]; nlinarith
  have hs2 : s ^ 2 = 4 * P.σ ^ 2 * Q / q₀ := by
    simp only [hs]; rw [mul_pow, hr2]; ring
  set k := q₀ * (1 - P.σ / s) / d with hk
  have hkpos : 0 < k := by
    have : 0 < 1 - P.σ / s := by rw [sub_pos, div_lt_one hspos]; exact hsσ
    simp only [hk]; positivity
  have hderiv : HasDerivAt (fun e : ℝ => q₀ + k * (e - η₀)) k η₀ := by
    simpa using (((hasDerivAt_id η₀).sub_const η₀).const_mul k).const_add q₀
  refine ⟨η₀, fun e => q₀ + k * (e - η₀), fun _ => ψ₀, fun _ => s - P.σ,
    fun _ => (ψ₀ / η₀ - 1) * s, ⟨?_, ?_⟩, hψ1, by simp only [hψ₀]; linarith,
    by rw [hderiv.deriv]; exact hkpos, by simp only; linarith⟩
  · intro e he
    rw [mem_singleton_iff.mp he]
    exact ⟨hη0, by linarith⟩
  · intro e he
    rw [mem_singleton_iff.mp he]
    simp only [sub_self, mul_zero, add_zero]
    refine ⟨hψ0, hψ1.le, ?_, hderiv.differentiableAt, ?_, by ring, by linarith,
      fun _ => ?_, fun h => absurd h hψ1.ne⟩
    · simp only [hq₀, qOf]; field_simp; ring
    · rw [hderiv.deriv]
      have hdne : d ≠ 0 := hdpos.ne'
      have e1 : ψ₀ / η₀ - 1 = d / η₀ := by simp only [hψ₀]; field_simp; ring
      rw [e1]; simp only [hk]
      field_simp
    · have h1 : 0 < 1 - η₀ := by linarith
      rw [add_sub_cancel, hs2]
      have e1 : ψ₀ / η₀ - (1 - ψ₀) / (1 - η₀) = d / (η₀ * (1 - η₀)) := by
        simp only [hψ₀]; field_simp; ring
      rw [e1]; simp only [hd]
      field_simp

end Params
end BruSan
end Econ
