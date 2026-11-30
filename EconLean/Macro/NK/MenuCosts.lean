/-
# Small menu costs, large welfare effects

Mankiw (1985), "Small Menu Costs and Large Business Cycles: A
Macroeconomic Model of Monopoly", QJE; Akerlof and Yellen (1985), QJE;
Romer, *Advanced Macroeconomics* (menu-cost chapter).

**Setting.** A monopolist faces real demand `q = 1 − p/m`, which depends
only on its relative price `r = p/m`, where `m > 0` is nominal money
(aggregate nominal demand). Nominal marginal cost is proportional to
money, `c = κ m` with `0 ≤ κ < 1` (e.g. wages move with money). Real
profit is `(r − κ)(1 − r)`, and real social surplus (consumer plus
producer surplus) is `w(r) = (1 − r)²/2 + (r − κ)(1 − r)`. With flexible
prices the firm sets `r* = (1 + κ)/2`, so `p*(m) = r* m`; its markup is
`μ = r* − κ = (1 − κ)/2`.

The firm starts at `p₀ = p*(m₀)`. Money then falls to `m ∈ [r* m₀, m₀]`
(a contraction small enough that sticky-price demand stays nonnegative).
If the firm keeps `p₀`, its relative price is `r* + η(m)` with
`η(m) = r* (m₀/m − 1) ∈ [0, μ]`. Changing the price costs a real menu cost
`z > 0`; the firm adjusts iff its real profit gain exceeds `z`
(`Adjusts`).

**Results.**
* `flex_neutral`: given demand homogeneous in `p/m` and cost
  proportional to `m`, flexible-price output `1 − r*` does not depend on
  `m`: money is neutral absent the menu cost.
* `profit_gap`: the private loss from a relative price `r` is `(r − r*)²`
  (second order, by the envelope theorem); `private_gain`: after the
  shock the gain from adjusting is `η²`.
* `social_gain`: the social gain from adjusting is `μ η + η²/2`, first
  order in `η`, because price exceeds marginal cost; `output_gap`: sticky
  output falls `η` below the (unchanged) flexible level.
* `ratio_tendsto`: as `m → m₀⁻` the ratio of social to private gain tends
  to infinity.
* `paym`: for any `K`, every small enough menu cost `z` admits a
  contraction after which the firm strictly prefers not to adjust while
  the social loss exceeds `K z` (gross of `z`; the net comparison follows
  by replacing `K` with `K + 1`).

**Deviations.** Partial equilibrium with a single firm and linear demand;
nominal marginal cost moving one-for-one with money is assumed; the
aggregate demand externality of Blanchard–Kiyotaki (1987) is not
modelled. The menu cost and welfare are in real units (divided by `m`).
Only contractions are considered: for a monetary expansion a sticky
monopoly price moves output toward the efficient level.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace Econ
namespace MenuCosts

open Filter Topology Real Set

structure Params where
  m0 : ℝ
  κ : ℝ
  hm0 : 0 < m0
  hκ0 : 0 ≤ κ
  hκ1 : κ < 1

namespace Params
variable (P : Params)

/-- Real profit at relative price `r`. -/
def profit (r : ℝ) : ℝ := (r - P.κ) * (1 - r)

/-- Real social surplus at relative price `r`. -/
def w (r : ℝ) : ℝ := (1 - r) ^ 2 / 2 + P.profit r

/-- Real output at relative price `r`. -/
def output (r : ℝ) : ℝ := 1 - r

/-- The flexible-price relative price. -/
def rstar : ℝ := (1 + P.κ) / 2

/-- The flexible-price nominal price. -/
def pstar (m : ℝ) : ℝ := P.rstar * m

/-- The markup. -/
def μ : ℝ := P.rstar - P.κ

theorem μ_eq : P.μ = (1 - P.κ) / 2 := by unfold μ rstar; ring

theorem μ_pos : 0 < P.μ := by rw [μ_eq]; linarith [P.hκ1]

theorem rstar_pos : 0 < P.rstar := by unfold rstar; linarith [P.hκ0]

/-- **Money is neutral with flexible prices.** -/
theorem flex_neutral {m : ℝ} (hm : 0 < m) : output (P.pstar m / m) = 1 - P.rstar := by
  unfold output pstar; rw [mul_div_assoc, div_self hm.ne', mul_one]

/-- **The private loss is quadratic** in the relative-price error. -/
theorem profit_gap (r : ℝ) : P.profit P.rstar - P.profit r = (r - P.rstar) ^ 2 := by
  unfold profit rstar; ring

theorem rstar_unique (r : ℝ) (h : r ≠ P.rstar) : P.profit r < P.profit P.rstar := by
  have := P.profit_gap r
  have : 0 < (r - P.rstar) ^ 2 := by positivity [sub_ne_zero.2 h]
  linarith

/-- The sticky relative price after money moves to `m`. -/
def rel (m : ℝ) : ℝ := P.pstar P.m0 / m

/-- The relative-price distortion `η(m) = r* (m₀/m − 1)`. -/
def η (m : ℝ) : ℝ := P.rel m - P.rstar

theorem η_eq {m : ℝ} (hm : 0 < m) : P.η m = P.rstar * (P.m0 / m - 1) := by
  unfold η rel pstar; field_simp

/-- The admissible contractions. -/
def Contraction (m : ℝ) : Prop := m ∈ Icc (P.rstar * P.m0) P.m0

theorem η_mem {m : ℝ} (h : P.Contraction m) : 0 ≤ P.η m ∧ P.η m ≤ P.μ := by
  obtain ⟨h1, h2⟩ := h
  have hm : 0 < m := lt_of_lt_of_le (mul_pos P.rstar_pos P.hm0) h1
  rw [P.η_eq hm]
  have hr := P.rstar_pos
  constructor
  · have : 1 ≤ P.m0 / m := by rw [le_div_iff₀ hm]; linarith
    nlinarith
  · have e : P.μ = 1 - P.rstar := by unfold μ rstar; ring
    rw [e]
    have : P.rstar * (P.m0 / m) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hm]; exact h1
    nlinarith

/-- The real private gain from adjusting after money moves to `m`. -/
def privateGain (m : ℝ) : ℝ := P.profit P.rstar - P.profit (P.rel m)

/-- The real social gain from adjusting after money moves to `m`. -/
def socialGain (m : ℝ) : ℝ := P.w P.rstar - P.w (P.rel m)

/-- The firm adjusts iff the private gain exceeds the menu cost. -/
def Adjusts (z m : ℝ) : Prop := z < P.privateGain m

theorem private_gain (m : ℝ) : P.privateGain m = P.η m ^ 2 := by
  unfold privateGain η; rw [P.profit_gap]

theorem social_gain (m : ℝ) : P.socialGain m = P.μ * P.η m + P.η m ^ 2 / 2 := by
  unfold socialGain η w profit μ rstar; ring

theorem sticky_iff (z m : ℝ) : ¬ P.Adjusts z m ↔ P.η m ^ 2 ≤ z := by
  unfold Adjusts; rw [P.private_gain, not_lt]

/-- **Output falls** by `η` below its (money-invariant) flexible level. -/
theorem output_gap (m : ℝ) : (1 - P.rstar) - output (P.rel m) = P.η m := by
  unfold output η; ring

theorem η_pos {m : ℝ} (hm : 0 < m) (hlt : m < P.m0) : 0 < P.η m := by
  rw [P.η_eq hm]
  have : 1 < P.m0 / m := by rw [lt_div_iff₀ hm]; linarith
  nlinarith [P.rstar_pos]

theorem tendsto_η : Tendsto P.η (𝓝[<] P.m0) (𝓝[>] 0) := by
  have hc : ContinuousAt (fun m => P.rstar * (P.m0 / m - 1)) P.m0 :=
    continuousAt_const.mul
      ((continuousAt_const.div continuousAt_id P.hm0.ne').sub continuousAt_const)
  have h0 : P.rstar * (P.m0 / P.m0 - 1) = 0 := by
    simp [div_self P.hm0.ne']
  have hev : ∀ᶠ m in 𝓝[<] P.m0, 0 < m ∧ m < P.m0 := by
    filter_upwards [Ioo_mem_nhdsLT P.hm0] with m hm using hm
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio P.m0)))
    rw [h0] at this
    refine this.congr' ?_
    filter_upwards [hev] with m hm using (P.η_eq hm.1).symm
  · filter_upwards [hev] with m hm using P.η_pos hm.1 hm.2

/-- **Social gains are first order, private gains second order.** -/
theorem ratio_tendsto :
    Tendsto (fun m => P.socialGain m / P.privateGain m) (𝓝[<] P.m0) atTop := by
  have hμ := P.μ_pos
  have hinv : Tendsto (fun m => (P.η m)⁻¹) (𝓝[<] P.m0) atTop :=
    tendsto_inv_nhdsGT_zero.comp P.tendsto_η
  have := (hinv.const_mul_atTop hμ).atTop_add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  refine this.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT P.hm0] with m hm
  have hη := (P.η_pos hm.1 hm.2).ne'
  rw [P.social_gain, P.private_gain]; field_simp

/-- The contraction that produces distortion `e`. -/
def mOf (e : ℝ) : ℝ := P.rstar * P.m0 / (P.rstar + e)

theorem η_mOf {e : ℝ} (he : 0 ≤ e) : P.η (P.mOf e) = e := by
  have hr := P.rstar_pos
  have hm : 0 < P.mOf e := div_pos (mul_pos hr P.hm0) (by linarith)
  rw [P.η_eq hm]; unfold mOf
  have : P.rstar + e ≠ 0 := by linarith
  have := P.hm0.ne'
  field_simp; ring

theorem mOf_contraction {e : ℝ} (he : 0 ≤ e) (he' : e ≤ P.μ) : P.Contraction (P.mOf e) := by
  have hr := P.rstar_pos
  have hpos : 0 < P.rstar + e := by linarith
  have hsum : P.rstar + P.μ = 1 := by unfold μ rstar; ring
  have hle : P.rstar + e ≤ 1 := by linarith
  have hrm := mul_pos hr P.hm0
  unfold Contraction mOf
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith [mul_le_mul_of_nonneg_left hle hrm.le]
  · rw [div_le_iff₀ hpos]; nlinarith [P.hm0]

/-- **Small menu costs, large welfare losses** (Mankiw 1985): for any `K`,
every small enough menu cost `z` admits an admissible monetary contraction
after which the firm strictly prefers not to adjust, while the social gain
from adjusting exceeds `K z`. -/
theorem paym (K : ℝ) : ∃ z0 > 0, ∀ z, 0 < z → z < z0 →
    ∃ m, P.Contraction m ∧ m < P.m0 ∧ P.privateGain m < z ∧ K * z < P.socialGain m := by
  have hμ := P.μ_pos
  set K' := max K 1
  have hK' : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨min ((P.μ / (2 * K')) ^ 2) (P.μ ^ 2), by positivity, fun z hz hz0 => ?_⟩
  set e := √z / 2
  have hs : 0 < √z := sqrt_pos.2 hz
  have hss := sq_sqrt hz.le
  have he : 0 < e := by positivity
  have hzμ : √z < P.μ := by
    rw [← sqrt_sq hμ.le]; exact sqrt_lt_sqrt hz.le (lt_of_lt_of_le hz0 (min_le_right _ _))
  have hzK : √z < P.μ / (2 * K') := by
    rw [← sqrt_sq (by positivity : 0 ≤ P.μ / (2 * K'))]
    exact sqrt_lt_sqrt hz.le (lt_of_lt_of_le hz0 (min_le_left _ _))
  have he' : e ≤ P.μ := by simp only [e]; linarith
  refine ⟨P.mOf e, P.mOf_contraction he.le he', ?_, ?_, ?_⟩
  · have := P.η_pos (m := P.mOf e)
    have hm : 0 < P.mOf e := div_pos (mul_pos P.rstar_pos P.hm0) (by linarith [P.rstar_pos])
    by_contra hc; push Not at hc
    have h2 := (P.mOf_contraction he.le he').2
    have : P.mOf e = P.m0 := le_antisymm h2 hc
    have h3 := P.η_mOf he.le; rw [this] at h3
    have : P.η P.m0 = 0 := by rw [P.η_eq P.hm0, div_self P.hm0.ne']; ring
    linarith
  · rw [P.private_gain, P.η_mOf he.le]; simp only [e]; nlinarith
  · rw [P.social_gain, P.η_mOf he.le]
    have : K * z ≤ K' * z := mul_le_mul_of_nonneg_right (le_max_left _ _) hz.le
    rw [lt_div_iff₀ (by positivity)] at hzK
    simp only [e]
    nlinarith

end Params
end MenuCosts
end Econ

end
