/-
# Indivisible labor and employment lotteries

Rogerson (1988), "Indivisible Labor, Lotteries and Equilibrium", JME 21;
Hansen (1985), "Indivisible Labor and the Business Cycle", JME 16;
Ljungqvist–Sargent, *Recursive Macroeconomic Theory*, ch. on
indivisible labor.

**Setting.** A unit mass of identical agents each either works a fixed
shift `h₀ > 0` or not at all, with utility `log c − v(h)`, `v(0) = 0`,
`v(h₀) = v₀ > 0`. Agents trade employment lotteries: each works with
probability `π ∈ [0, 1]` and is fully insured, so consumption `c` does not
depend on the draw. Expected utility is `log c − π v₀` and aggregate hours
are `H = π h₀`.

**Results.**
* `rep_agent`: aggregation. The ex-ante utility of the individual
  lottery (`EUlot`: work `h₀` with probability `π`, otherwise `0`, with
  insured consumption and `v(0) = 0`) equals `log c − B H` with
  `B = v(h₀)/h₀` and `H = π h₀`: the stand-in household has utility
  *linear* in hours. `aggregate_depends_only_on_v0`: individual
  disutilities that agree at `0` and `h₀` give the same stand-in
  preferences, however they differ elsewhere; `divisible_contrast`: for a
  strictly convex `v` the individual disutility of `H ∈ (0, h₀)` hours is
  strictly below the stand-in's `B H`.
* `labor_supply`: facing wage `w` and marginal utility of wealth `λ > 0`,
  the stand-in household's optimal hours on `[0, h₀]` are all of
  `[0, h₀]` when `λ w = B`, only `h₀` when `λ w > B`, and only `0` when
  `λ w < B`: aggregate labor supply is perfectly elastic at
  `w = B/λ` (infinite aggregate Frisch elasticity).
* Planner with linear technology `c = A H`, `A > 0`:
  `planner_opt`: if `v₀ ≥ 1` the unique optimal employment probability
  on `(0, 1]` is `π* = 1/v₀`; `planner_corner`: if `v₀ ≤ 1` everyone
  works; `lottery_beats_full_employment`: if `v₀ > 1` the lottery
  allocation is strictly better than having everybody work.
  `π = 0` is excluded because Lean's `log 0 = 0` is a junk value
  (economically welfare is `−∞` there).
* `CE_iff`: decentralization. With wage `w = A` and the multiplier
  `λ = 1/c` implied by the budget `c = A H`, the competitive equilibrium
  is unique and equals the planner's choice `H = h₀/max(v₀, 1)`.

With a continuum of agents, a deterministic allocation in which a
fraction `π` works and consumption is equalized attains the same
utilitarian welfare as the lottery; lotteries deliver ex-ante equal
treatment and convexify the consumption set for competitive equilibrium.

**Deviations.** One period; log consumption utility; full consumption
insurance across lottery outcomes is imposed (it is optimal with
separable utility, by Jensen, but that is not proved here); linear
technology in the planner problem.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.Function

@[expose] public section

noncomputable section

namespace Econ
namespace Rogerson

open Real Set

structure Params where
  h0 : ℝ
  v0 : ℝ
  hh0 : 0 < h0
  hv0 : 0 < v0

namespace Params
variable (P : Params)

/-- Expected utility of employment probability `π` with insured
consumption `c`. -/
def EU (π c : ℝ) : ℝ := log c - π * P.v0

/-- Disutility weight of the stand-in household. -/
def B : ℝ := P.v0 / P.h0

/-- Ex-ante utility of the individual lottery with disutility `v`: work
`h₀` with probability `π`, otherwise `0`, consumption `c` in both cases. -/
def EUlot (v : ℝ → ℝ) (π c : ℝ) : ℝ :=
  π * (log c - v P.h0) + (1 - π) * (log c - v 0)

/-- **Aggregation**: with `v(0) = 0` and `v(h₀) = v₀`, the lottery's
ex-ante utility is `log c − B H` with `H = π h₀`. -/
theorem rep_agent (v : ℝ → ℝ) (hv0 : v 0 = 0) (hvh : v P.h0 = P.v0) (π c : ℝ) :
    P.EUlot v π c = log c - P.B * (π * P.h0) ∧ P.EUlot v π c = P.EU π c := by
  unfold EUlot EU B
  rw [hv0, hvh]
  constructor
  · field_simp [P.hh0.ne']; ring
  · ring

/-- **Only `v(0)` and `v(h₀)` matter**: individual disutilities that agree
at `0` and `h₀` induce the same stand-in preferences. -/
theorem aggregate_depends_only_on_v0 (v v' : ℝ → ℝ) (h0 : v 0 = v' 0)
    (hh : v P.h0 = v' P.h0) : P.EUlot v = P.EUlot v' := by
  funext π c; unfold EUlot; rw [h0, hh]

/-- **Contrast with divisible labor**: for strictly convex `v` with
`v(0) = 0`, the individual disutility of `H ∈ (0, h₀)` is strictly below
the stand-in's linear disutility `B H`. -/
theorem divisible_contrast (v : ℝ → ℝ) (hconv : StrictConvexOn ℝ (Icc 0 P.h0) v)
    (hv0 : v 0 = 0) (hvh : v P.h0 = P.v0) {H : ℝ} (hH : H ∈ Ioo 0 P.h0) :
    v H < P.B * H := by
  have hh := P.hh0
  have ht : 0 < H / P.h0 := div_pos hH.1 hh
  have ht1 : 0 < 1 - H / P.h0 := by rw [sub_pos, div_lt_one hh]; exact hH.2
  have := hconv.2 (x := P.h0) (y := 0) ⟨hh.le, le_rfl⟩ ⟨le_rfl, hh.le⟩ hh.ne' ht ht1
    (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, hv0, hvh] at this
  have e : H / P.h0 * P.h0 = H := by field_simp
  rw [e] at this
  unfold B
  calc v H < H / P.h0 * P.v0 := this
    _ = P.v0 / P.h0 * H := by ring

/-- Stand-in household's labor-income problem on `[0, h₀]`. -/
def LaborOpt (lam w H : ℝ) : Prop :=
  H ∈ Icc 0 P.h0 ∧ ∀ H' ∈ Icc 0 P.h0, lam * w * H' - P.B * H' ≤ lam * w * H - P.B * H

/-- **Perfectly elastic aggregate labor supply.** -/
theorem labor_supply (lam w : ℝ) :
    (lam * w = P.B → {H | P.LaborOpt lam w H} = Icc 0 P.h0) ∧
    (P.B < lam * w → {H | P.LaborOpt lam w H} = {P.h0}) ∧
    (lam * w < P.B → {H | P.LaborOpt lam w H} = {0}) := by
  have hh := P.hh0
  refine ⟨fun he => ?_, fun hgt => ?_, fun hlt => ?_⟩
  · ext H; simp only [LaborOpt, mem_ofPred_eq]
    refine ⟨fun h => h.1, fun hH => ⟨hH, fun H' _ => ?_⟩⟩
    rw [he]; simp
  · ext H; simp only [LaborOpt, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hH, hopt⟩
      have := hopt P.h0 ⟨hh.le, le_rfl⟩
      by_contra hne
      have hlt' : H < P.h0 := lt_of_le_of_ne hH.2 hne
      nlinarith
    · rintro rfl
      refine ⟨⟨hh.le, le_rfl⟩, fun H' hH' => ?_⟩
      nlinarith [hH'.2]
  · ext H; simp only [LaborOpt, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hH, hopt⟩
      have := hopt 0 ⟨le_rfl, hh.le⟩
      by_contra hne
      have hpos : 0 < H := lt_of_le_of_ne hH.1 (Ne.symm hne)
      nlinarith
    · rintro rfl
      refine ⟨⟨le_rfl, hh.le⟩, fun H' hH' => ?_⟩
      nlinarith [hH'.1]

/-- Planner's welfare with linear technology `c = A π h₀`. -/
def W (A π : ℝ) : ℝ := P.EU π (A * (π * P.h0))

/-- **Planner optimum** `π* = 1/v₀` when `v₀ ≥ 1`: it is feasible and
strictly better than every other `π ∈ (0, 1]`. -/
theorem planner_opt {A : ℝ} (hA : 0 < A) (hv1 : 1 ≤ P.v0) :
    1 / P.v0 ∈ Ioc 0 1 ∧ ∀ π ∈ Ioc (0 : ℝ) 1, π ≠ 1 / P.v0 → P.W A π < P.W A (1 / P.v0) := by
  have hv := P.hv0
  have hh := P.hh0
  refine ⟨⟨by positivity, by rw [div_le_one hv]; exact hv1⟩, fun π hπ hne => ?_⟩
  have hπ0 := hπ.1
  unfold W EU
  have hx : 0 < π * P.v0 := mul_pos hπ0 hv
  have hx1 : π * P.v0 ≠ 1 := by
    intro h; apply hne; field_simp; linarith
  have key := log_lt_sub_one_of_pos hx hx1
  have e : log (A * (π * P.h0)) = log (A * (1 / P.v0 * P.h0)) + log (π * P.v0) := by
    rw [← log_mul (by positivity) hx.ne']
    congr 1; field_simp
  rw [e]
  have : 1 / P.v0 * P.v0 = 1 := by field_simp
  nlinarith

/-- **Lotteries beat full employment** when `v₀ > 1`. -/
theorem lottery_beats_full_employment {A : ℝ} (hA : 0 < A) (hv1 : 1 < P.v0) :
    P.W A 1 < P.W A (1 / P.v0) := by
  refine (P.planner_opt hA hv1.le).2 1 ⟨one_pos, le_rfl⟩ ?_
  intro h
  rw [eq_div_iff P.hv0.ne', one_mul] at h
  linarith

/-- **Corner**: if `v₀ ≤ 1` everybody works. -/
theorem planner_corner {A : ℝ} (hA : 0 < A) (hv1 : P.v0 ≤ 1) :
    ∀ π ∈ Ioo (0 : ℝ) 1, P.W A π < P.W A 1 := by
  intro π hπ
  have hh := P.hh0
  unfold W EU
  have key := log_lt_sub_one_of_pos hπ.1 hπ.2.ne
  have e : log (A * (π * P.h0)) = log (A * (1 * P.h0)) + log π := by
    rw [← log_mul (by positivity) hπ.1.ne']; congr 1; ring
  rw [e]
  nlinarith [hπ.2, P.hv0]

/-- A competitive equilibrium with wage `w = A` (the marginal product):
positive hours `H` that are an optimal labor supply at the multiplier
`λ = 1/c` implied by the budget `c = A H`. -/
def IsCE (A H : ℝ) : Prop := 0 < H ∧ P.LaborOpt (1 / (A * H)) A H

/-- **Decentralization**: the competitive equilibrium is unique and equals
the planner's choice, `H = h₀/max(v₀, 1)` (`π* = 1/v₀` if `v₀ ≥ 1`,
everybody works otherwise). -/
theorem CE_iff {A : ℝ} (hA : 0 < A) (H : ℝ) : P.IsCE A H ↔ H = P.h0 / max P.v0 1 := by
  have hh := P.hh0
  have hv := P.hv0
  constructor
  · rintro ⟨hH, hopt⟩
    have hlam : 1 / (A * H) * A = 1 / H := by field_simp
    rcases lt_trichotomy (1 / (A * H) * A) P.B with hlt | heq | hgt
    · have := (P.labor_supply (1 / (A * H)) A).2.2 hlt
      have hm : H ∈ {H' | P.LaborOpt (1 / (A * H)) A H'} := hopt
      rw [this] at hm; exact absurd hm hH.ne'
    · rw [hlam] at heq; unfold B at heq
      have hHv : H = P.h0 / P.v0 := by
        field_simp at heq; field_simp; linarith
      have hle : H ≤ P.h0 := hopt.1.2
      have hv1 : 1 ≤ P.v0 := by
        rw [hHv, div_le_iff₀ hv] at hle; nlinarith
      rw [max_eq_left hv1, hHv]
    · have := (P.labor_supply (1 / (A * H)) A).2.1 hgt
      have hm : H ∈ {H' | P.LaborOpt (1 / (A * H)) A H'} := hopt
      rw [this] at hm
      have hHh : H = P.h0 := hm
      rw [hlam, hHh] at hgt; unfold B at hgt
      have hv1 : P.v0 < 1 := by rw [div_lt_div_iff_of_pos_right hh] at hgt; exact hgt
      rw [max_eq_right hv1.le, div_one, hHh]
  · intro hH
    rcases le_total 1 P.v0 with hv1 | hv1
    · rw [max_eq_left hv1] at hH
      subst hH
      have hlam : 1 / (A * (P.h0 / P.v0)) * A = P.B := by unfold B; field_simp
      refine ⟨by positivity, ?_⟩
      have := (P.labor_supply (1 / (A * (P.h0 / P.v0))) A).1 hlam
      have hmem : P.h0 / P.v0 ∈ Icc 0 P.h0 :=
        ⟨by positivity, by rw [div_le_iff₀ hv]; nlinarith⟩
      rw [← this] at hmem
      exact hmem
    · rw [max_eq_right hv1, div_one] at hH
      subst hH
      refine ⟨hh, ⟨hh.le, le_rfl⟩, fun H' hH' => ?_⟩
      have hlam : 1 / (A * P.h0) * A = 1 / P.h0 := by field_simp
      have hB : P.B ≤ 1 / P.h0 := by unfold B; exact div_le_div_of_nonneg_right hv1 hh.le
      rw [hlam]
      nlinarith [hH'.2, hH'.1]

end Params
end Rogerson
end Econ

end
