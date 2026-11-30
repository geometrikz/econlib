/-
# Price dispersion under Calvo pricing

Yun (1996), "Nominal Price Rigidity, Money Supply Endogeneity, and Business
Cycles", JME; Schmitt-Grohé and Uribe (2007); Galí, *Monetary Policy,
Inflation, and the Business Cycle*, 2nd ed., §3.4 and §4.1.

**Setting.** A finite set of price groups `i` with population weights `w i`
(nonnegative, summing to one) and relative prices `p i > 0` (relative to the
aggregate price level). Demand is CES with elasticity `ε > 1`, so the price
index normalization is `Σ wᵢ pᵢ^{1−ε} = 1` (`IsNormalized`), and the
dispersion index is `Δ = Σ wᵢ pᵢ^{−ε}` (`disp`).

**Results.**
* `one_le_disp`: price dispersion is at least one (Jensen with the
  strictly convex map `q ↦ q^{ε/(ε−1)}` applied to `q = p^{1−ε}`);
  `disp_eq_one_iff`: it equals one **iff** all groups with positive weight
  charge the same price.
* `aggregate_output`, `output_le`: with linear technology `yᵢ = A nᵢ` and
  CES demand `yᵢ = pᵢ^{−ε} Y`, aggregate output is `Y = A N / Δ ≤ A N`:
  dispersion is a resource cost, strictly so when prices differ
  (`output_lt`). (`Y` is pinned by the demand schedules; one can check that it
  equals the CES aggregate under `IsNormalized`, not formalized here.)
* `calvo_normalized`, `calvo_disp`: Calvo updating. With gross inflation `G > 0` (written `Π` in the literature),
  a share `1 − θ` resets to the relative price `x`, and the rest keep their
  nominal price, so their relative price becomes `pᵢ/G`. If
  `(1 − θ) x^{1−ε} + θ G^{ε−1} = 1`, the new distribution is normalized and
  dispersion follows Yun's law `Δ' = (1 − θ) x^{−ε} + θ G^{ε} Δ`.
* `resetPrice_spec`: if `θ G^{ε−1} < 1`, the reset condition has the
  unique positive solution `x = ((1 − θ G^{ε−1})/(1 − θ))^{1/(1−ε)}`.
* `calvoPath_realized`: each `Δ_t` on the path below is the dispersion of an
  actual normalized `(t + 1)`-group distribution.
* `calvo_path_one_le`, `tendsto_calvo_path`: under constant inflation with
  `θ G^ε < 1`, starting from no dispersion, every period's dispersion is at
  least one and converges (`tendsto_calvo_path`, which needs only
  `θ G^ε < 1`; it is meaningful together with the reset condition) to `Δ* = (1 − θ) x^{−ε}/(1 − θ G^ε)`.
* `steady_one_le`: so `Δ* ≥ 1`. `steady_eq_one_of_zero_inflation`: with
  `G = 1` the reset condition forces `x = 1` (`reset_eq_one`) and `Δ* = 1`. `one_lt_steady`: with `G ≠ 1`, `Δ* > 1`. Trend inflation
  carries a permanent efficiency cost.

**Deviations.** Finitely many price groups at each date (the Calvo
distribution after `t` periods of updating has `t + 1` groups, which is
exactly what `calvoPath` tracks); exact (nonlinear) law, no approximation.
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section

namespace Econ
namespace PriceDispersion

open Finset Filter Topology

variable {ι : Type*} [Fintype ι]

/-- The price index normalization `Σ wᵢ pᵢ^{1−ε} = 1`. -/
def IsNormalized (ε : ℝ) (w p : ι → ℝ) : Prop := ∑ i, w i * p i ^ (1 - ε) = 1

/-- The price dispersion index `Δ = Σ wᵢ pᵢ^{−ε}`. -/
def disp (ε : ℝ) (w p : ι → ℝ) : ℝ := ∑ i, w i * p i ^ (-ε)

lemma rpow_eq {ε x : ℝ} (hε : 1 < ε) (hx : 0 < x) :
    (x ^ (1 - ε)) ^ (ε / (ε - 1)) = x ^ (-ε) := by
  rw [← Real.rpow_mul hx.le]
  congr 1
  have : ε - 1 ≠ 0 := by linarith
  field_simp; ring

lemma jensen_setup {ε : ℝ} (hε : 1 < ε) {w p : ι → ℝ} (hp : ∀ i, 0 < p i) (hN : IsNormalized ε w p) :
    (∑ i, w i • p i ^ (1 - ε)) ^ (ε / (ε - 1)) = 1 ∧
      disp ε w p = ∑ i, w i • (fun q : ℝ => q ^ (ε / (ε - 1))) (p i ^ (1 - ε)) := by
  refine ⟨?_, ?_⟩
  · simp only [smul_eq_mul]; rw [hN, Real.one_rpow]
  · simp only [disp, smul_eq_mul, rpow_eq hε (hp _)]

lemma strictConvex {ε : ℝ} (hε : 1 < ε) :
    StrictConvexOn ℝ (Set.Ici 0) fun q : ℝ => q ^ (ε / (ε - 1)) :=
  strictConvexOn_rpow (by rw [lt_div_iff₀ (by linarith)]; linarith)

/-- **Price dispersion is at least one.** -/
theorem one_le_disp {ε : ℝ} (hε : 1 < ε) {w p : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (hp : ∀ i, 0 < p i) (hN : IsNormalized ε w p) : 1 ≤ disp ε w p := by
  obtain ⟨h1, h2⟩ := jensen_setup hε hp hN
  have key := (strictConvex hε).convexOn.map_sum_le (t := univ) (fun i _ => hw i) hsum
    (fun i _ => Set.mem_Ici.2 (Real.rpow_nonneg (hp i).le (1 - ε)))
  rw [h2]; exact h1.symm.le.trans key

/-- **Dispersion is one iff prices are equal** across groups with positive weight. -/
theorem disp_eq_one_iff {ε : ℝ} (hε : 1 < ε) {w p : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (hp : ∀ i, 0 < p i) (hN : IsNormalized ε w p) :
    disp ε w p = 1 ↔ ∀ j k, w j ≠ 0 → w k ≠ 0 → p j = p k := by
  obtain ⟨h1, h2⟩ := jensen_setup hε hp hN
  have key := (strictConvex hε).map_sum_eq_iff_of_nonneg (t := univ) (fun i _ => hw i) hsum
    (fun i _ => Set.mem_Ici.2 (Real.rpow_nonneg (hp i).le (1 - ε)))
  rw [h1] at key
  rw [h2, eq_comm, key]
  have hne : (1 - ε) ≠ 0 := by linarith
  have inj : ∀ j k, p j ^ (1 - ε) = p k ^ (1 - ε) ↔ p j = p k := fun j k => by
    constructor
    · intro h
      have := congrArg (fun q : ℝ => q ^ (1 - ε)⁻¹) h
      simpa [Real.rpow_rpow_inv (hp j).le hne, Real.rpow_rpow_inv (hp k).le hne] using this
    · intro h; rw [h]
  constructor
  · intro h j k hj hk; exact (inj j k).1 (h (mem_univ _) hj (mem_univ _) hk)
  · intro h j _ hj k _ hk; exact (inj j k).2 (h j k hj hk)

/-- **Aggregate output.** With `yᵢ = A nᵢ`, CES demand `yᵢ = pᵢ^{−ε} Y` and
aggregate labor `N = Σ wᵢ nᵢ`, output is `Y = A N / Δ`. -/
theorem aggregate_output {ε A Y N : ℝ} {w p n : ι → ℝ} 
    (hn : ∀ i, A * n i = p i ^ (-ε) * Y) (hN : N = ∑ i, w i * n i) (hΔ : disp ε w p ≠ 0) :
    Y = A * N / disp ε w p := by
  rw [eq_div_iff hΔ, hN, mul_sum]
  unfold disp; rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have := hn i
  calc Y * (w i * p i ^ (-ε)) = w i * (p i ^ (-ε) * Y) := by ring
    _ = w i * (A * n i) := by rw [this]
    _ = A * (w i * n i) := by ring

/-- **Dispersion is a resource cost**: `Y ≤ A N`. -/
theorem output_le {ε A Y N : ℝ} (hε : 1 < ε) {w p n : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (hp : ∀ i, 0 < p i) (hnorm : IsNormalized ε w p)
    (hY : 0 ≤ Y) (hn : ∀ i, A * n i = p i ^ (-ε) * Y) (hN : N = ∑ i, w i * n i) :
    Y ≤ A * N := by
  have h1 := one_le_disp hε hw hsum hp hnorm
  have hY' := aggregate_output hn hN (by linarith)
  have hAN : 0 ≤ A * N := by
    rw [hY'] at hY
    exact (div_nonneg_iff.1 hY).elim (fun h => h.1) (fun h => by linarith [h.2])
  rw [hY']; exact div_le_self hAN h1

/-- **Strict output loss** when prices differ across groups with positive weight. -/
theorem output_lt {ε A Y N : ℝ} (hε : 1 < ε) {w p n : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (hp : ∀ i, 0 < p i) (hnorm : IsNormalized ε w p)
    (hY : 0 < Y) (hn : ∀ i, A * n i = p i ^ (-ε) * Y) (hN : N = ∑ i, w i * n i)
    (hdiff : ∃ j k, w j ≠ 0 ∧ w k ≠ 0 ∧ p j ≠ p k) : Y < A * N := by
  have h1 := one_le_disp hε hw hsum hp hnorm
  have hne : disp ε w p ≠ 1 := by
    rw [Ne, disp_eq_one_iff hε hw hsum hp hnorm]
    obtain ⟨j, k, hj, hk, hjk⟩ := hdiff
    exact fun h => hjk (h j k hj hk)
  have hgt : 1 < disp ε w p := lt_of_le_of_ne h1 (Ne.symm hne)
  have hY' := aggregate_output hn hN (by linarith)
  have hAN : A * N = Y * disp ε w p := by
    rw [hY']; field_simp
  rw [hAN]; nlinarith

/-! ### Calvo updating -/

/-- New weights: `none` = resetters (share `1 − θ`), `some i` = non-resetters. -/
def calvoW (θ : ℝ) (w : ι → ℝ) : Option ι → ℝ
  | none => 1 - θ
  | some i => θ * w i

/-- New relative prices: resetters at `x`, non-resetters at `pᵢ/G`. -/
def calvoP (x G : ℝ) (p : ι → ℝ) : Option ι → ℝ
  | none => x
  | some i => p i / G

omit [Fintype ι] in
theorem calvoW_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∀ o, 0 ≤ calvoW θ w o
  | none => by simp [calvoW]; linarith
  | some i => mul_nonneg hθ0 (hw i)

theorem calvoW_sum (θ : ℝ) {w : ι → ℝ} (hsum : ∑ i, w i = 1) : ∑ o, calvoW θ w o = 1 := by
  rw [Fintype.sum_option]; simp only [calvoW]; rw [← mul_sum, hsum]; ring

omit [Fintype ι] in
theorem calvoP_pos {x G : ℝ} (hx : 0 < x) (hG : 0 < G) {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    ∀ o, 0 < calvoP x G p o
  | none => hx
  | some i => div_pos (hp i) hG

/-- **The reset condition keeps the distribution normalized.** -/
theorem calvo_normalized {ε θ x G : ℝ} (hG : 0 < G) {w p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hN : IsNormalized ε w p) (hreset : (1 - θ) * x ^ (1 - ε) + θ * G ^ (ε - 1) = 1) :
    IsNormalized ε (calvoW θ w) (calvoP x G p) := by
  unfold IsNormalized at *
  rw [Fintype.sum_option]; simp only [calvoW, calvoP]
  have : ∀ i, θ * w i * (p i / G) ^ (1 - ε) = θ * G ^ (ε - 1) * (w i * p i ^ (1 - ε)) := by
    intro i
    rw [Real.div_rpow (hp i).le hG.le, show (1 - ε) = -(ε - 1) by ring, Real.rpow_neg hG.le]
    field_simp
  simp_rw [this, ← mul_sum, hN]; linarith

/-- **Yun's law of motion for dispersion.** -/
theorem calvo_disp {ε θ x G : ℝ} (hG : 0 < G) {w p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    disp ε (calvoW θ w) (calvoP x G p) = (1 - θ) * x ^ (-ε) + θ * G ^ ε * disp ε w p := by
  unfold disp
  rw [Fintype.sum_option]; simp only [calvoW, calvoP]
  have : ∀ i, θ * w i * (p i / G) ^ (-ε) = θ * G ^ ε * (w i * p i ^ (-ε)) := by
    intro i
    rw [Real.div_rpow (hp i).le hG.le, Real.rpow_neg hG.le, Real.rpow_neg (hp i).le]
    field_simp
  simp_rw [this, ← mul_sum]

/-- The dispersion path under constant inflation, from `Δ₀ = 1`. -/
def calvoPath (ε θ x G : ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => (1 - θ) * x ^ (-ε) + θ * G ^ ε * calvoPath ε θ x G t

/-- Each `calvoPath t` is the dispersion of an actual normalized finite
distribution of relative prices. -/
theorem calvoPath_realized {ε θ x G : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hx : 0 < x) (hG : 0 < G)
    (hreset : (1 - θ) * x ^ (1 - ε) + θ * G ^ (ε - 1) = 1) (t : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (w p : κ → ℝ), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      (∀ i, 0 < p i) ∧ IsNormalized ε w p ∧ disp ε w p = calvoPath ε θ x G t := by
  induction t with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, fun _ => zero_le_one, by simp,
      fun _ => one_pos, by simp [IsNormalized], by simp [disp, calvoPath]⟩
  | succ t ih =>
    obtain ⟨κ, hκ, w, p, hw, hs, hp, hN, hd⟩ := ih
    refine ⟨Option κ, inferInstance, calvoW θ w, calvoP x G p, calvoW_nonneg hθ0 hθ1 hw,
      calvoW_sum θ hs, calvoP_pos hx hG hp, calvo_normalized hG hp hN hreset, ?_⟩
    rw [calvo_disp hG hp, hd]; rfl

/-- **Dispersion is at least one along the Calvo path.** -/
theorem calvo_path_one_le {ε θ x G : ℝ} (hε : 1 < ε) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hx : 0 < x)
    (hG : 0 < G) (hreset : (1 - θ) * x ^ (1 - ε) + θ * G ^ (ε - 1) = 1) (t : ℕ) :
    1 ≤ calvoPath ε θ x G t := by
  obtain ⟨κ, hκ, w, p, hw, hs, hp, hN, hd⟩ := calvoPath_realized hθ0 hθ1 hx hG hreset t
  rw [← hd]; exact one_le_disp hε hw hs hp hN

/-- Steady-state dispersion. -/
def steady (ε θ x G : ℝ) : ℝ := (1 - θ) * x ^ (-ε) / (1 - θ * G ^ ε)

theorem calvoPath_sub {ε θ x G : ℝ} (hb : θ * G ^ ε ≠ 1) (t : ℕ) :
    calvoPath ε θ x G t - steady ε θ x G = (θ * G ^ ε) ^ t * (1 - steady ε θ x G) := by
  have h : 1 - θ * G ^ ε ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
  induction t with
  | zero => simp [calvoPath]
  | succ t ih =>
    have e : calvoPath ε θ x G (t + 1) - steady ε θ x G =
        θ * G ^ ε * (calvoPath ε θ x G t - steady ε θ x G) := by
      simp only [calvoPath, steady]; field_simp; ring
    rw [e, ih]; ring

/-- **Convergence to the steady state** when `θ G^ε < 1`. -/
theorem tendsto_calvo_path {ε θ x G : ℝ} (hθ0 : 0 ≤ θ) (hG : 0 < G) (hb : θ * G ^ ε < 1) :
    Tendsto (calvoPath ε θ x G) atTop (𝓝 (steady ε θ x G)) := by
  have h0 : 0 ≤ θ * G ^ ε := mul_nonneg hθ0 (Real.rpow_nonneg hG.le _)
  have hlim : Tendsto (fun t => (θ * G ^ ε) ^ t * (1 - steady ε θ x G)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hb).mul_const (1 - steady ε θ x G)
  have := hlim.add_const (steady ε θ x G)
  rw [zero_add] at this
  refine this.congr fun t => ?_
  rw [← calvoPath_sub hb.ne t]; ring

/-- **Steady-state dispersion is at least one.** -/
theorem steady_one_le {ε θ x G : ℝ} (hε : 1 < ε) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hx : 0 < x)
    (hG : 0 < G) (hreset : (1 - θ) * x ^ (1 - ε) + θ * G ^ (ε - 1) = 1)
    (hb : θ * G ^ ε < 1) : 1 ≤ steady ε θ x G :=
  ge_of_tendsto' (tendsto_calvo_path hθ0 hG hb) (calvo_path_one_le hε hθ0 hθ1 hx hG hreset)

/-- With `G = 1` the reset condition forces `x = 1`. -/
theorem reset_eq_one {ε θ x : ℝ} (hε : 1 < ε) (hθ1 : θ < 1) (hx : 0 < x)
    (hreset : (1 - θ) * x ^ (1 - ε) + θ * (1 : ℝ) ^ (ε - 1) = 1) : x = 1 := by
  have h1 : x ^ (1 - ε) = 1 := by
    rw [Real.one_rpow] at hreset
    have : (1 - θ) * (x ^ (1 - ε) - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hne : (1 - ε) ≠ 0 := by linarith
  have := congrArg (fun q : ℝ => q ^ (1 - ε)⁻¹) h1
  simpa [Real.rpow_rpow_inv hx.le hne] using this

/-- **Zero inflation**: no steady-state dispersion. -/
theorem steady_eq_one_of_zero_inflation {ε θ x : ℝ} (hε : 1 < ε) (hθ1 : θ < 1) (hx : 0 < x)
    (hreset : (1 - θ) * x ^ (1 - ε) + θ * (1 : ℝ) ^ (ε - 1) = 1) : steady ε θ x 1 = 1 := by
  rw [reset_eq_one hε hθ1 hx hreset]
  have : 1 - θ ≠ 0 := by linarith
  simp [steady, this]

/-- The reset price as a function of inflation. -/
def resetPrice (ε θ G : ℝ) : ℝ := ((1 - θ * G ^ (ε - 1)) / (1 - θ)) ^ (1 / (1 - ε))

/-- **The reset price exists and is unique**: when `θ G^{ε−1} < 1`, `x = resetPrice` is the unique positive solution of the
reset condition. -/
theorem resetPrice_spec {ε θ G : ℝ} (hε : 1 < ε) (hθ1 : θ < 1) (hb : θ * G ^ (ε - 1) < 1) :
    0 < resetPrice ε θ G ∧
      (1 - θ) * resetPrice ε θ G ^ (1 - ε) + θ * G ^ (ε - 1) = 1 ∧
      ∀ x, 0 < x → (1 - θ) * x ^ (1 - ε) + θ * G ^ (ε - 1) = 1 → x = resetPrice ε θ G := by
  have h1 : 0 < 1 - θ := by linarith
  have hbase : 0 < (1 - θ * G ^ (ε - 1)) / (1 - θ) := div_pos (by linarith) h1
  have hne : (1 - ε) ≠ 0 := by linarith
  have hpow : resetPrice ε θ G ^ (1 - ε) = (1 - θ * G ^ (ε - 1)) / (1 - θ) := by
    unfold resetPrice
    rw [← Real.rpow_mul hbase.le, one_div, inv_mul_cancel₀ hne, Real.rpow_one]
  refine ⟨Real.rpow_pos_of_pos hbase _, ?_, fun x hx h => ?_⟩
  · rw [hpow]; field_simp; ring
  · have hx' : x ^ (1 - ε) = resetPrice ε θ G ^ (1 - ε) := by
      rw [hpow, eq_div_iff h1.ne']; linarith
    have := congrArg (fun q : ℝ => q ^ (1 - ε)⁻¹) hx'
    rwa [Real.rpow_rpow_inv hx.le hne,
      Real.rpow_rpow_inv (show (0:ℝ) ≤ resetPrice ε θ G from
        (Real.rpow_pos_of_pos hbase _).le) hne] at this

/-- **Trend inflation creates permanent dispersion**: with `G ≠ 1`, `Δ* > 1`. -/
theorem one_lt_steady {ε θ x G : ℝ} (hε : 1 < ε) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hx : 0 < x)
    (hG : 0 < G) (hG1 : G ≠ 1) (hreset : (1 - θ) * x ^ (1 - ε) + θ * G ^ (ε - 1) = 1)
    (hb : θ * G ^ ε < 1) : 1 < steady ε θ x G := by
  -- one period of updating from Δ₀ = 1 already gives Δ₁ > 1
  have h1 : 1 < calvoPath ε θ x G 1 := by
    have hN : IsNormalized ε (fun _ : Unit => (1 : ℝ)) (fun _ => 1) := by simp [IsNormalized]
    have hp : ∀ _ : Unit, (0 : ℝ) < 1 := fun _ => one_pos
    have hd := calvo_disp (ε := ε) (θ := θ) (x := x) hG hp (w := fun _ => (1 : ℝ))
    have hle := one_le_disp hε (calvoW_nonneg hθ0.le hθ1.le (fun _ : Unit => zero_le_one))
      (calvoW_sum θ (by simp)) (calvoP_pos hx hG hp) (calvo_normalized hG hp hN hreset)
    have hne : disp ε (calvoW θ fun _ : Unit => (1 : ℝ)) (calvoP x G fun _ => 1) ≠ 1 := by
      rw [Ne, disp_eq_one_iff hε (calvoW_nonneg hθ0.le hθ1.le (fun _ : Unit => zero_le_one))
        (calvoW_sum θ (by simp)) (calvoP_pos hx hG hp) (calvo_normalized hG hp hN hreset)]
      intro h
      have hxG : x = 1 / G := h none (some ()) (by simp [calvoW]; linarith)
        (by simp [calvoW]; exact hθ0.ne')
      -- then the reset condition gives G^{ε−1} = 1
      apply hG1
      rw [hxG, Real.div_rpow zero_le_one hG.le, Real.one_rpow,
        show (1 - ε) = -(ε - 1) by ring, Real.rpow_neg hG.le, one_div, inv_inv] at hreset
      have hq : G ^ (ε - 1) = 1 := by linarith
      have hne : (ε - 1) ≠ 0 := by linarith
      have := congrArg (fun q : ℝ => q ^ (ε - 1)⁻¹) hq
      simpa [Real.rpow_rpow_inv hG.le hne] using this
    have : calvoPath ε θ x G 1 = disp ε (calvoW θ fun _ : Unit => (1 : ℝ)) (calvoP x G fun _ => 1) := by
      rw [hd]; simp [calvoPath, disp]
    rw [this]; exact lt_of_le_of_ne hle (Ne.symm hne)
  -- the path is increasing, so its limit exceeds Δ₁
  have hmono : ∀ t, calvoPath ε θ x G 1 ≤ calvoPath ε θ x G (t + 1) := by
    have h0 : 0 ≤ θ * G ^ ε := mul_nonneg hθ0.le (Real.rpow_nonneg hG.le _)
    have step : ∀ t, calvoPath ε θ x G t ≤ calvoPath ε θ x G (t + 1) := by
      intro t
      induction t with
      | zero => exact h1.le
      | succ t ih =>
        show (1 - θ) * x ^ (-ε) + θ * G ^ ε * calvoPath ε θ x G t ≤
          (1 - θ) * x ^ (-ε) + θ * G ^ ε * calvoPath ε θ x G (t + 1)
        nlinarith
    intro t
    induction t with
    | zero => exact le_refl _
    | succ t ih => exact ih.trans (step _)
  have hlim := (tendsto_calvo_path (x := x) hθ0.le hG hb).comp (tendsto_add_atTop_nat 1)
  exact lt_of_lt_of_le h1 (ge_of_tendsto' hlim fun t => hmono t)

end PriceDispersion
end Econ

end
