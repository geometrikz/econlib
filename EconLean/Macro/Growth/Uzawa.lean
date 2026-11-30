/-
# Uzawa's steady-state growth theorem

Uzawa (1961), "Neutral Inventions and the Stability of Growth
Equilibrium", RES; Jones and Scrimgeour (2008), "A New Proof of Uzawa's
Steady-State Growth Theorem", REStat; Acemoglu, *Introduction to Modern
Economic Growth*, Theorem 2.6.

**Setting.** Aggregate output `Y_t = F(K_t, L_t, t)` from an arbitrary
time-varying technology `F`, labor `L_t = L₀ e^{n t}`, and capital
accumulation `K̇ = Y − C − δ K`. A **balanced growth path** has
`K_t = K₀ e^{g_K t}`, `Y_t = Y₀ e^{g_Y t}`, `C_t = C₀ e^{g_C t}` with
`K₀, L₀, C₀ > 0` and `0 < C_t < Y_t` for `t ≥ 0` (`IsBGP`; the
accumulation equation is required for `t > 0`).

**Results.**
* `growth_rates_equal`: along a BGP, `g_Y = g_K = g_C`.
* `uzawa`: along a BGP with common growth rate `g`, there is a technology
  level `A` with `A(0) = 1` and `Ȧ/A = g − n` such that output is produced
  with a **time-invariant** technology and purely labor-augmenting
  technical change: `Y_t = F̃(K_t, A_t L_t)` with `F̃ = F(·, ·, 0)`,
  provided `F(·, ·, 0)` has constant returns on the positive orthant.
  So technical change consistent with balanced growth acts, along the path,
  as if it were Harrod-neutral (the Jones–Scrimgeour reading).

**Deviations.** The representation holds along the BGP, as in
Jones–Scrimgeour: the content is `F(·,·,0)` evaluated on the ray through
`(K₀, L₀)`; we do not claim `F(K, L, t) = F̃(K, A_t L)` off the path, and
Uzawa's global version (Harrod neutrality for all initial conditions) is
not formalized. The BGP is required from date `0` on. A BGP from some date `T` is
handled by shifting time; `F̃` is then the date-`T` technology
`F(·,·,T)`, which must have constant returns (Acemoglu's Theorem 2.6 has
this from-`T` form). Constant returns are only needed for the date-0 technology; we do
not impose that `F` is neoclassical in other respects.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

noncomputable section

namespace Econ
namespace Uzawa

open Real

/-- A balanced growth path from date `0` on. -/
structure IsBGP (F : ℝ → ℝ → ℝ → ℝ) (δ n L0 K0 Y0 C0 gK gY gC : ℝ) : Prop where
  hK0 : 0 < K0
  hL0 : 0 < L0
  hC0 : 0 < C0
  hCY : ∀ t, 0 ≤ t → C0 * exp (gC * t) < Y0 * exp (gY * t)
  output : ∀ t, 0 ≤ t → Y0 * exp (gY * t) = F (K0 * exp (gK * t)) (L0 * exp (n * t)) t
  accum : ∀ t, 0 < t → HasDerivAt (fun s => K0 * exp (gK * s))
    (Y0 * exp (gY * t) - C0 * exp (gC * t) - δ * (K0 * exp (gK * t))) t

/-- Auxiliary rigidity lemma: if `a xᵏ − c yᵏ` takes the same value at
`k = 0, 1, 2` with `a > c > 0`, then `x = y = 1`. -/
theorem two_point_exp_rigidity {a c x y : ℝ} (hc : 0 < c) (hac : c < a)
    (h1 : a * x - c * y = a - c) (h2 : a * x ^ 2 - c * y ^ 2 = a - c) : x = 1 ∧ y = 1 := by
  have ha : 0 < a := hc.trans hac
  have e1 : a * (x - 1) = c * (y - 1) := by linarith
  have e2 : a * (x - 1) * (x + 1) = c * (y - 1) * (y + 1) := by linear_combination h2
  have hxy : x = y := by
    by_cases hx : x = 1
    · subst hx
      have : c * (y - 1) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hc.ne'; linarith
    · have hne : a * (x - 1) ≠ 0 := mul_ne_zero ha.ne' (sub_ne_zero.2 hx)
      rw [e1] at e2 hne
      have := mul_left_cancel₀ hne e2; linarith
  subst hxy
  have : (a - c) * (x - 1) = 0 := by linarith
  have hx := (mul_eq_zero.1 this).resolve_left (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- **Along a BGP all growth rates coincide.** -/
theorem growth_rates_equal {F : ℝ → ℝ → ℝ → ℝ} {δ n L0 K0 Y0 C0 gK gY gC : ℝ}
    (h : IsBGP F δ n L0 K0 Y0 C0 gK gY gC) : gY = gK ∧ gC = gK := by
  -- the accumulation equation divided by `K`
  have hrate : ∀ t, 0 < t →
      gK + δ = (Y0 / K0) * exp ((gY - gK) * t) - (C0 / K0) * exp ((gC - gK) * t) := by
    intro t ht
    have hd : HasDerivAt (fun s => K0 * exp (gK * s)) (K0 * (exp (gK * t) * gK)) t := by
      have := ((hasDerivAt_id t).const_mul gK).exp.const_mul K0
      simpa using this
    have := (h.accum t ht).unique hd
    have hK := h.hK0.ne'
    have he : exp (gK * t) ≠ 0 := (exp_pos _).ne'
    rw [show (gY - gK) * t = gY * t - gK * t by ring, show (gC - gK) * t = gC * t - gK * t by ring,
      exp_sub, exp_sub]
    field_simp
    ring_nf at this ⊢
    linarith
  have hpow : ∀ (g : ℝ) (k : ℕ), exp (g * k) = exp g ^ k := by
    intro g k; rw [← exp_nat_mul]; ring_nf
  have h1 := hrate 1 one_pos; have h2 := hrate 2 two_pos; have h3 := hrate 3 (by norm_num)
  have e2 := hpow (gY - gK) 2; have e2' := hpow (gC - gK) 2
  have e3 := hpow (gY - gK) 3; have e3' := hpow (gC - gK) 3
  push_cast at e2 e2' e3 e3'
  simp only [mul_one] at h1
  rw [e2, e2'] at h2; rw [e3, e3'] at h3
  have hc1 : 0 < C0 / K0 * exp (gC - gK) := mul_pos (div_pos h.hC0 h.hK0) (exp_pos _)
  have hac1 : C0 / K0 * exp (gC - gK) < Y0 / K0 * exp (gY - gK) := by
    have := h.hCY 1 zero_le_one
    simp only [mul_one] at this
    have hk : 0 < K0 * exp gK := mul_pos h.hK0 (exp_pos _)
    have eC : C0 / K0 * exp (gC - gK) = C0 * exp gC / (K0 * exp gK) := by
      rw [exp_sub]; field_simp
    have eY : Y0 / K0 * exp (gY - gK) = Y0 * exp gY / (K0 * exp gK) := by
      rw [exp_sub]; field_simp
    rw [eC, eY]; exact div_lt_div_of_pos_right this hk
  obtain ⟨hx, hy⟩ := two_point_exp_rigidity (x := exp (gY - gK)) (y := exp (gC - gK)) hc1 hac1
    (by linear_combination h1 - h2) (by linear_combination h1 - h3)
  have := exp_eq_one_iff (gY - gK) |>.1 hx
  have := exp_eq_one_iff (gC - gK) |>.1 hy
  constructor <;> linarith

/-- **Uzawa's theorem**: along a BGP, with constant returns in the date-0
technology on the positive orthant, there is a labor-augmenting technology
level `A` with `A(0) = 1` growing at rate `g_Y − n` such that output is
produced by the time-invariant technology `F(·,·,0)` from `K_t` and
`A_t L_t`. -/
theorem uzawa {F : ℝ → ℝ → ℝ → ℝ} {δ n L0 K0 Y0 C0 gK gY gC : ℝ}
    (h : IsBGP F δ n L0 K0 Y0 C0 gK gY gC)
    (hcrs : ∀ lam K L, 0 < lam → 0 < K → 0 < L → F (lam * K) (lam * L) 0 = lam * F K L 0) :
    ∃ A : ℝ → ℝ, A 0 = 1 ∧ (∀ t, HasDerivAt A ((gY - n) * A t) t) ∧
      ∀ t, 0 ≤ t → Y0 * exp (gY * t) = F (K0 * exp (gK * t)) (A t * (L0 * exp (n * t))) 0 := by
  obtain ⟨hY, -⟩ := growth_rates_equal h
  refine ⟨fun s => exp ((gY - n) * s), by simp, fun t => ?_, fun t ht => ?_⟩
  · have := ((hasDerivAt_id t).const_mul (gY - n)).exp
    simpa [mul_comm] using this
  · have h0 := h.output 0 le_rfl
    simp only [mul_zero, exp_zero, mul_one] at h0
    have hl : exp ((gY - n) * t) * (L0 * exp (n * t)) = exp (gK * t) * L0 := by
      rw [← mul_assoc, mul_comm _ L0, mul_assoc, ← exp_add, hY]; ring_nf
    rw [hl, hY, mul_comm K0, hcrs _ _ _ (exp_pos _) h.hK0 h.hL0, ← h0]; ring

/-- A BGP exists (non-vacuity). -/
example : IsBGP (fun K _ _ => 2 * K) 0 0 1 1 2 1 1 1 1 := by
  refine ⟨one_pos, one_pos, one_pos, fun t _ => by nlinarith [exp_pos (1 * t)],
    fun t _ => by simp, fun t _ => ?_⟩
  have := ((hasDerivAt_id t).const_mul (1 : ℝ)).exp.const_mul (1 : ℝ)
  convert this using 1 <;> simp; ring

end Uzawa
end Econ

end
