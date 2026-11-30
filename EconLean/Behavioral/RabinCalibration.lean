/-
# Rabin's calibration theorem

Reference. M. Rabin (2000), "Risk Aversion and Expected-Utility Theory: A
Calibration Theorem", *Econometrica* 68(5), Theorem 1 and Table I.

**Setting.** An expected-utility maximizer with increasing concave utility of
wealth `u : ℝ → ℝ`. She *rejects* the 50-50 bet "lose `ℓ`, gain `g`" at wealth
`w` (`Rejects u w ℓ g`) if `½u(w − ℓ) + ½u(w + g) ≤ u(w)` (weakly prefers not
to take it). Rabin assumes strict rejection and strictly increasing utility;
the weak forms used here (weak rejection, `Monotone u`) are weaker
hypotheses, so the result is slightly more general.

**Result** (`calibration`). If `0 < ℓ < g` and she rejects "lose `ℓ`, gain `g`"
at *every* wealth level, then at every wealth level she rejects
"lose `L`, gain `G`" for every gain `G`, however large, as soon as
`L ≥ 2gℓ/(g − ℓ) + ℓ`. For example, rejecting "lose 100, gain 110" everywhere
forces rejecting "lose 2300, gain any amount" (`calibration_100_110`).
Modest risk aversion over small stakes thus implies absurd risk aversion over
large stakes under expected utility: Rabin's critique.

The constant is cruder than Rabin's (his Table I gives `L = 1000` for this
example; his argument tracks marginal utility more finely), and the `+ ℓ` only
comes from counting losses in whole steps of `ℓ`, so `2300` is not tight; the
qualitative conclusion, a finite `L` that rejects every gain, is the same.
Rabin also treats (Theorem 1 / Table II) rejection only on a bounded wealth
range; that version is not formalized.

**Proof idea.** Let `h = ℓ + g` and `A_k = u(w + kh + ℓ) − u(w + kh)`.
Rejection at `w + kh + ℓ` plus concavity give `g A_{k+1} ≤ ℓ A_k`: utility
increments shrink geometrically, at rate `ℓ/g`, every `h` dollars. Summing,
`(g − ℓ)(u(w + nh) − u(w)) ≤ 2gA_0` for all `n`, while concavity gives
`u(w) − u(w − mℓ) ≥ mA_0`. Non-vacuity: CARA utility `−e^{−x}` rejects
"lose 1, gain 2" at every wealth (`cara_rejects`), and `−e^{−x/100}` rejects
"lose 100, gain 110" at every wealth, so it rejects "lose 2300, gain any
amount" (`cara100_rejects`, `cara100_calibrates`).
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

namespace Econ

namespace RabinCalibration

/-- Rejecting the 50-50 bet "lose `ℓ`, gain `g`" at wealth `w`. -/
def Rejects (u : ℝ → ℝ) (w ℓ g : ℝ) : Prop := u (w - ℓ) / 2 + u (w + g) / 2 ≤ u w

/-- Three-point concavity inequality: for `a ≤ b ≤ c`,
`(c − a) u(b) ≥ (c − b) u(a) + (b − a) u(c)`. -/
theorem three_point {u : ℝ → ℝ} (hc : ConcaveOn ℝ Set.univ u) {a b c : ℝ} (hab : a ≤ b)
    (hbc : b ≤ c) : (c - b) * u a + (b - a) * u c ≤ (c - a) * u b := by
  rcases eq_or_lt_of_le (hab.trans hbc) with hac | hac
  · have h1 : b = a := le_antisymm (hac ▸ hbc) hab
    subst hac; subst h1; ring_nf; rfl
  have hpos : 0 < c - a := sub_pos.2 hac
  have key := hc.2 (Set.mem_univ a) (Set.mem_univ c) (div_nonneg (sub_nonneg.2 hbc) hpos.le)
    (div_nonneg (sub_nonneg.2 hab) hpos.le)
    (by rw [← add_div]; exact (div_eq_one_iff_eq hpos.ne').2 (by ring))
  have hb : ((c - b) / (c - a)) • a + ((b - a) / (c - a)) • c = b := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [hb] at key
  simp only [smul_eq_mul] at key
  have := mul_le_mul_of_nonneg_left key hpos.le
  calc (c - b) * u a + (b - a) * u c
      = (c - a) * ((c - b) / (c - a) * u a + (b - a) / (c - a) * u c) := by field_simp
    _ ≤ (c - a) * u b := this

/-- Increments of a concave function over intervals of equal length decrease. -/
theorem incr_anti {u : ℝ → ℝ} (hc : ConcaveOn ℝ Set.univ u) {x y d : ℝ} (hxy : x ≤ y)
    (hd : 0 ≤ d) : u (y + d) - u y ≤ u (x + d) - u x := by
  have h1 := three_point hc (a := x) (b := x + d) (c := y + d) (by linarith) (by linarith)
  have h2 := three_point hc (a := x) (b := y) (c := y + d) hxy (by linarith)
  rcases eq_or_lt_of_le (show 0 ≤ y + d - x by linarith) with h0 | h0
  · have : d = 0 := by linarith
    have : y = x := by linarith
    subst_vars; simp
  · have : (y + d - x) * (u (y + d) - u y) ≤ (y + d - x) * (u (x + d) - u x) := by
      nlinarith
    exact le_of_mul_le_mul_left this h0

/-- **Rabin's calibration theorem.** An expected-utility maximizer with
increasing concave utility who rejects "lose `ℓ`, gain `g`" (`0 < ℓ < g`) at
every wealth level rejects "lose `L`, gain `G`" at every wealth level, for every
`G`, whenever `L ≥ 2gℓ/(g − ℓ) + ℓ`. -/
theorem calibration {u : ℝ → ℝ} (hc : ConcaveOn ℝ Set.univ u) (hm : Monotone u) {ℓ g : ℝ}
    (hℓ : 0 < ℓ) (hg : ℓ < g) (hrej : ∀ w, Rejects u w ℓ g) {L : ℝ}
    (hL : 2 * g * ℓ / (g - ℓ) + ℓ ≤ L) (w G : ℝ) : Rejects u w L G := by
  set h := ℓ + g with hh
  have hgpos : 0 < g := hℓ.trans hg
  have hgl : 0 < g - ℓ := sub_pos.2 hg
  set A : ℕ → ℝ := fun k => u (w + k * h + ℓ) - u (w + k * h) with hA
  have hA0 : ∀ k, 0 ≤ A k := fun k => sub_nonneg.2 (hm (by linarith))
  -- one rejection plus concavity: increments shrink by `ℓ/g` every `h` dollars
  have hstep : ∀ k : ℕ, g * A (k + 1) ≤ ℓ * A k ∧
      u (w + (k + 1 : ℕ) * h) - u (w + k * h) ≤ 2 * A k := by
    intro k
    set v := w + k * h + ℓ
    have hr := hrej v
    unfold Rejects at hr
    have hv1 : v - ℓ = w + k * h := by simp [v]
    have hv2 : v + g = w + (k + 1 : ℕ) * h := by push_cast; simp only [v, hh]; ring
    have hv3 : v + g + ℓ = w + (k + 1 : ℕ) * h + ℓ := by rw [hv2]
    have h3 := three_point hc (a := v) (b := v + g) (c := v + g + ℓ) (by linarith) (by linarith)
    rw [hv1] at hr
    simp only [hA]
    rw [← hv3, ← hv2]
    constructor
    · nlinarith
    · have : u v - u (w + k * h) = A k := by simp [hA, v]
      linarith
  -- total gain over `n` blocks
  have hgain : ∀ n : ℕ, (g - ℓ) * (u (w + n * h) - u w) ≤ 2 * g * (A 0 - A n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨h1, h2⟩ := hstep n
      nlinarith [hA0 n]
  -- total loss over `m` steps of `ℓ`
  have hloss : ∀ m : ℕ, m * A 0 ≤ u w - u (w - m * ℓ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have := incr_anti hc (x := w - (m + 1 : ℕ) * ℓ) (y := w) (d := ℓ)
        (by push_cast; nlinarith) hℓ.le
      have e : w - (m + 1 : ℕ) * ℓ + ℓ = w - m * ℓ := by push_cast; ring
      rw [e] at this
      push_cast at this
      have e0 : A 0 = u (w + ℓ) - u w := by simp [hA]
      push_cast at ih ⊢
      nlinarith
  -- choose `n` with `G ≤ nh` and `m = ⌈2g/(g − ℓ)⌉`
  obtain ⟨n, hn⟩ := exists_nat_ge (G / h)
  have hhpos : 0 < h := by linarith
  have hGn : w + G ≤ w + n * h := by
    have := (div_le_iff₀ hhpos).1 hn
    linarith
  set m := ⌈2 * g / (g - ℓ)⌉₊ with hmdef
  have hm1 : 2 * g / (g - ℓ) ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < 2 * g / (g - ℓ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmL : w - L ≤ w - m * ℓ := by
    have : (m : ℝ) * ℓ ≤ 2 * g * ℓ / (g - ℓ) + ℓ := by
      have : (m : ℝ) * ℓ ≤ (2 * g / (g - ℓ) + 1) * ℓ := mul_le_mul_of_nonneg_right hm2.le hℓ.le
      calc (m : ℝ) * ℓ ≤ (2 * g / (g - ℓ) + 1) * ℓ := this
        _ = 2 * g * ℓ / (g - ℓ) + ℓ := by field_simp
    linarith
  have hgainG : (g - ℓ) * (u (w + G) - u w) ≤ 2 * g * A 0 := by
    have := hgain n
    have := hm hGn
    nlinarith [hA0 n]
  have hlossL : (g - ℓ) * (m * A 0) ≤ (g - ℓ) * (u w - u (w - L)) := by
    have := hloss m
    have := hm hmL
    exact mul_le_mul_of_nonneg_left (by linarith) hgl.le
  have hmA : 2 * g * A 0 ≤ (g - ℓ) * (m * A 0) := by
    have : 2 * g ≤ (g - ℓ) * m := by
      have := (div_le_iff₀ hgl).1 hm1
      linarith
    nlinarith [hA0 0]
  unfold Rejects
  have : u (w + G) - u w ≤ u w - u (w - L) := by
    have := hgainG.trans (hmA.trans hlossL)
    exact le_of_mul_le_mul_left this hgl
  linarith

/-- **Rabin's example**: rejecting "lose 100, gain 110" at every wealth level
forces rejecting "lose 2300, gain `G`" for every `G`. -/
theorem calibration_100_110 {u : ℝ → ℝ} (hc : ConcaveOn ℝ Set.univ u) (hm : Monotone u)
    (hrej : ∀ w, Rejects u w 100 110) (w G : ℝ) : Rejects u w 2300 G :=
  calibration hc hm (by norm_num) (by norm_num) hrej (by norm_num) w G

/-- Non-vacuity: CARA utility `u(x) = −e^{−x}` is increasing and concave. -/
theorem cara_concave : ConcaveOn ℝ Set.univ (fun x : ℝ => -Real.exp (-x)) := by
  have h : ConvexOn ℝ Set.univ (fun x : ℝ => Real.exp (-x)) := by
    have hc := convexOn_exp.comp_affineMap (AffineMap.lineMap (0 : ℝ) (-1 : ℝ))
    convert hc using 1
    · simp
    · funext x; simp [AffineMap.lineMap_apply]
  exact h.neg

theorem cara_monotone : Monotone (fun x : ℝ => -Real.exp (-x)) := fun a b hab => by
  simp only [neg_le_neg_iff]
  exact Real.exp_le_exp.2 (by linarith)

/-- Non-vacuity: CARA utility `−e^{−x}` rejects "lose 1, gain 2" at every wealth
level, so `calibration` applies to it. -/
theorem cara_rejects (w : ℝ) : Rejects (fun x : ℝ => -Real.exp (-x)) w 1 2 := by
  unfold Rejects
  show -Real.exp (-(w - 1)) / 2 + -Real.exp (-(w + 2)) / 2 ≤ -Real.exp (-w)
  have e1 : Real.exp (-(w - 1)) = Real.exp (-w) * Real.exp 1 := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-(w + 2)) = Real.exp (-w) * Real.exp (-2) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1, e2]
  have h1 : 2 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have h2 : 0 < Real.exp (-2) := Real.exp_pos _
  have h3 : 0 < Real.exp (-w) := Real.exp_pos _
  nlinarith

/-- Non-vacuity for the headline example: `−e^{−x/100}` is concave. -/
theorem cara100_concave : ConcaveOn ℝ Set.univ (fun x : ℝ => -Real.exp (-(x / 100))) := by
  have h : ConvexOn ℝ Set.univ (fun x : ℝ => Real.exp (-(x / 100))) := by
    have hc := convexOn_exp.comp_affineMap (AffineMap.lineMap (0 : ℝ) (-(1 / 100) : ℝ))
    convert hc using 1
    · simp
    · funext x; simp [AffineMap.lineMap_apply]; ring_nf
  exact h.neg

theorem cara100_monotone : Monotone (fun x : ℝ => -Real.exp (-(x / 100))) := fun a b hab => by
  simp only [neg_le_neg_iff]
  exact Real.exp_le_exp.2 (by linarith)

/-- `−e^{−x/100}` rejects "lose 100, gain 110" at every wealth level. -/
theorem cara100_rejects (w : ℝ) : Rejects (fun x : ℝ => -Real.exp (-(x / 100))) w 100 110 := by
  unfold Rejects
  show -Real.exp (-((w - 100) / 100)) / 2 + -Real.exp (-((w + 110) / 100)) / 2 ≤
    -Real.exp (-(w / 100))
  have e1 : Real.exp (-((w - 100) / 100)) = Real.exp (-(w / 100)) * Real.exp 1 := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-((w + 110) / 100)) = Real.exp (-(w / 100)) * Real.exp (-(11 / 10)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1, e2]
  have h1 : 2 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have h2 : 0 < Real.exp (-(11 / 10)) := Real.exp_pos _
  have h3 : 0 < Real.exp (-(w / 100)) := Real.exp_pos _
  nlinarith

/-- Hence `−e^{−x/100}` rejects "lose 2300, gain `G`" for every `G`. -/
theorem cara100_calibrates (w G : ℝ) : Rejects (fun x : ℝ => -Real.exp (-(x / 100))) w 2300 G :=
  calibration_100_110 cara100_concave cara100_monotone cara100_rejects w G

end RabinCalibration

end Econ
