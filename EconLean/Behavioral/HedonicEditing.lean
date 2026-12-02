/-
# Mental accounting: Thaler's hedonic editing rules

References. R. H. Thaler (1985), "Mental Accounting and Consumer Choice", *Marketing
Science* 4(3); D. Kahneman and A. Tversky (1979), "Prospect Theory", *Econometrica* 47(2)
(cited descriptively; result numbers not checked).

**Setting.** A prospect-theory value function `v : ℝ → ℝ` over gains and losses relative
to a reference point, with `v 0 = 0`, concave over gains (`ConcaveOn ℝ (Set.Ici 0) v`) and
convex over losses (`ConvexOn ℝ (Set.Iic 0) v`). Outcomes can be *segregated* (each is
evaluated separately and the values are added) or *integrated* (evaluated as one total).

**Results** (Thaler's principles; "better" means a weakly higher total value).
* `segregate_gains`: two gains `x, y ≥ 0` are better segregated:
  `v (x + y) ≤ v x + v y`.
* `integrate_losses`: two losses are better integrated: `v (-x) + v (-y) ≤ v (-(x + y))`.
* `integrate_mixed_gain`: a net gain (gain `x` with a smaller loss `y ≤ x`) is better
  integrated, if `v` is also loss averse (`v (-y) ≤ -v y` for `y ≥ 0`):
  `v x + v (-y) ≤ v (x - y)`.
* `silver_lining`: for a large loss with a small gain, segregation ("the silver lining")
  can be strictly better: an explicit piecewise-linear (not strictly concave/convex) `v`
  that is zero at `0`, strictly
  increasing, concave over gains, convex over losses and loss averse, with outcomes
  `y = 3`, `x = 1/2` and `v (x - y) < v x + v (-y)`. (No general sufficient condition for
  the silver lining is stated.)
* Helpers: `scale_gain`, `scale_loss` (Jensen anchored at `0`), `vEx_gain`, `vEx_loss`.

The three general rules are weak inequalities (indifference is possible, e.g. for linear
`v`); `integrate_mixed_gain` does not use convexity over losses.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Econ

namespace HedonicEditing

open Set

/-- Concave with `v 0 = 0` on gains gives `t v z ≤ v (t z)`. -/
theorem scale_gain {v : ℝ → ℝ} (hc : ConcaveOn ℝ (Ici 0) v) (h0 : v 0 = 0) {t z : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz : 0 ≤ z) : t * v z ≤ v (t * z) := by
  have := hc.2 (mem_Ici.mpr hz) (mem_Ici.mpr le_rfl) ht0 (by linarith : 0 ≤ 1 - t)
    (by ring)
  simpa [h0] using this

/-- Convex with `v 0 = 0` on losses gives `v (t z) ≤ t v z`. -/
theorem scale_loss {v : ℝ → ℝ} (hc : ConvexOn ℝ (Iic 0) v) (h0 : v 0 = 0) {t z : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz : z ≤ 0) : v (t * z) ≤ t * v z := by
  have := hc.2 (mem_Iic.mpr hz) (mem_Iic.mpr le_rfl) ht0 (by linarith : 0 ≤ 1 - t)
    (by ring)
  simpa [h0] using this

/-- **Segregate gains.** -/
theorem segregate_gains {v : ℝ → ℝ} (hc : ConcaveOn ℝ (Ici 0) v) (h0 : v 0 = 0) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : v (x + y) ≤ v x + v y := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0; subst hy0; simp [h0]
  · have h1 := scale_gain hc h0 (div_nonneg hx h.le) (div_le_one_of_le₀ (by linarith) h.le)
      (add_nonneg hx hy)
    have h2 := scale_gain hc h0 (div_nonneg hy h.le) (div_le_one_of_le₀ (by linarith) h.le)
      (add_nonneg hx hy)
    rw [div_mul_cancel₀ _ h.ne'] at h1 h2
    have : x / (x + y) * v (x + y) + y / (x + y) * v (x + y) = v (x + y) := by
      field_simp
    linarith

/-- **Integrate losses.** -/
theorem integrate_losses {v : ℝ → ℝ} (hc : ConvexOn ℝ (Iic 0) v) (h0 : v 0 = 0) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : v (-x) + v (-y) ≤ v (-(x + y)) := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0; subst hy0; simp [h0]
  · have hz : -(x + y) ≤ 0 := by linarith
    have h1 := scale_loss hc h0 (div_nonneg hx h.le) (div_le_one_of_le₀ (by linarith) h.le) hz
    have h2 := scale_loss hc h0 (div_nonneg hy h.le) (div_le_one_of_le₀ (by linarith) h.le) hz
    have e1 : x / (x + y) * -(x + y) = -x := by field_simp
    have e2 : y / (x + y) * -(x + y) = -y := by field_simp
    rw [e1] at h1
    rw [e2] at h2
    have : x / (x + y) * v (-(x + y)) + y / (x + y) * v (-(x + y)) = v (-(x + y)) := by
      field_simp
    linarith

/-- **Integrate a mixed outcome with a net gain** (under loss aversion). -/
theorem integrate_mixed_gain {v : ℝ → ℝ} (hc : ConcaveOn ℝ (Ici 0) v) (h0 : v 0 = 0)
    (hla : ∀ y, 0 ≤ y → v (-y) ≤ -v y) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    v x + v (-y) ≤ v (x - y) := by
  have h1 := segregate_gains hc h0 (by linarith : 0 ≤ x - y) hy
  rw [sub_add_cancel] at h1
  have h2 := hla y hy
  linarith

/-- A piecewise-linear prospect-theory value function: slope `2` then `1` over gains, slope
`4` then `3/2` over losses (kinks at `±1`). -/
noncomputable def vEx (z : ℝ) : ℝ :=
  if 0 ≤ z then min (2 * z) (z + 1) else max (4 * z) (3 / 2 * z - 5 / 2)

theorem vEx_gain {z : ℝ} (hz : 0 ≤ z) : vEx z = min (2 * z) (z + 1) := by simp [vEx, hz]

theorem vEx_loss {z : ℝ} (hz : z ≤ 0) : vEx z = max (4 * z) (3 / 2 * z - 5 / 2) := by
  by_cases h : 0 ≤ z
  · have : z = 0 := le_antisymm hz h
    subst this; norm_num [vEx]
  · simp [vEx, h]

/-- **The silver lining.** `vEx` is a legitimate prospect-theory value function (zero at
the reference point, strictly increasing, concave over gains, convex over losses, loss
averse), yet a gain of `1/2` is strictly better segregated from a loss of `3`. -/
theorem silver_lining :
    vEx 0 = 0 ∧ StrictMono vEx ∧ ConcaveOn ℝ (Ici 0) vEx ∧ ConvexOn ℝ (Iic 0) vEx ∧
      (∀ y, 0 ≤ y → vEx (-y) ≤ -vEx y) ∧ vEx (1 / 2 - 3) < vEx (1 / 2) + vEx (-3) := by
  refine ⟨by norm_num [vEx], ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    unfold vEx
    split_ifs with ha hb hb <;> simp only [min_def, max_def] <;> split_ifs <;> linarith
  · have e : EqOn vEx (fun z => min ((2 : ℝ) • id z) (id z + (1 : ℝ))) (Ici 0) := fun z hz => by
      simp [vEx_gain (mem_Ici.mp hz)]
    refine ConcaveOn.congr ?_ e.symm
    exact ((concaveOn_id (convex_Ici 0)).smul (by norm_num : (0 : ℝ) ≤ 2)).inf
      ((concaveOn_id (convex_Ici 0)).add (concaveOn_const 1 (convex_Ici 0)))
  · have e : EqOn vEx (fun z => max ((4 : ℝ) • id z) ((3 / 2 : ℝ) • id z + (-5 / 2)))
        (Iic 0) := fun z hz => by
      simp only [vEx_loss (mem_Iic.mp hz), smul_eq_mul, id]
      ring_nf
    refine ConvexOn.congr ?_ e.symm
    exact ((convexOn_id (convex_Iic 0)).smul (by norm_num : (0 : ℝ) ≤ 4)).sup
      (((convexOn_id (convex_Iic 0)).smul (by norm_num : (0 : ℝ) ≤ 3 / 2)).add
        (convexOn_const (-5 / 2) (convex_Iic 0)))
  · intro y hy
    rw [vEx_loss (by linarith), vEx_gain hy]
    simp only [min_def, max_def]
    split_ifs <;> linarith
  · rw [vEx_loss (by norm_num), vEx_gain (by norm_num), vEx_loss (by norm_num)]
    norm_num

end HedonicEditing

end Econ
