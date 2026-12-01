/-
# Frozen statements: Werning's as-if result with positive liquidity

Headline statements of `Bridges/Representative/WerningLiquidity.lean`, copied
verbatim after the context-isolated adversarial review (record in
`Audit/REVIEW-werning-liquidity.md`). Each statement is closed by the library
theorem, so this file stops compiling if a library statement is ever changed.
The definition pins guarantee only that the frozen statements unfold to the
same terms as the library's.
-/
module

public import EconLean.Bridges.Representative.WerningLiquidity

@[expose] public section

namespace Econ.Audit

open Finset Real Econ.WerningLiq

variable {E : Type*}

/-- Pins the definitions. -/
theorem frozen_wlq_defs [Fintype E] (β : ℕ → ℝ) (σ : ℝ) (s : E → ℝ) (T : E → E → ℝ)
    (Y φ B R : ℕ → ℝ) (c : ℕ → ℝ → E → ℝ) (μ : ℕ → (ℝ × E) →₀ ℝ) (t : ℕ) (a y : ℝ) (e : E)
    (ν : (ℝ × E) →₀ ℝ) (f : ℝ × E → ℝ) (x : ℝ × E) (cs : ℝ → E → ℝ) (βs φs Bs Rs : ℝ) :
    saving Y s c t a e = a + Y t * s e - c t a e ∧
    integral ν f = ν.sum (fun x w => w * f x) ∧
    (IsEulerEq β σ s T Y φ B R c μ ↔
      (∀ t a e, 0 < c t a e) ∧
      (∀ t a e, -φ t < a + Y t * s e → -φ t ≤ saving Y s c t a e) ∧
      (∀ t a e, -φ t < a + Y t * s e → β t * R t * ∑ e', T e e' * c (t + 1) (R t * saving Y s c t a e) e' ^ (-σ)
        ≤ c t a e ^ (-σ)) ∧
      (∀ t a e, -φ t < a + Y t * s e → -φ t < saving Y s c t a e →
        c t a e ^ (-σ) = β t * R t * ∑ e', T e e' * c (t + 1) (R t * saving Y s c t a e) e' ^ (-σ)) ∧
      (∀ t, integral (μ t) (fun x => saving Y s c t x.1 x.2) = B t) ∧
      (∀ t (f : ℝ × E → ℝ), integral (μ (t + 1)) f =
        integral (μ t) (fun x => ∑ e', T x.2 e' * f (R t * saving Y s c t x.1 x.2, e'))) ∧
      (∀ t a e e', -φ t < a + Y t * s e → T e e' ≠ 0 →
        -φ (t + 1) < R t * saving Y s c t a e + Y (t + 1) * s e') ∧
      (∀ t x, x ∈ (μ t).support → -φ t < x.1 + Y t * s x.2)) ∧
    aggC c μ t = integral (μ t) (fun x => c t x.1 x.2) ∧
    scaleMap y x = (y * x.1, x.2) ∧
    scalePolicy Y c t a e = Y t * c t (a / Y t) e ∧
    scaleDist Y μ t = Finsupp.mapDomain (scaleMap (Y t)) (μ t) ∧
    (IsStationary βs σ s T φs Bs Rs cs ν ↔
      IsEulerEq (fun _ => βs) σ s T (fun _ => 1) (fun _ => φs) (fun _ => Bs) (fun _ => Rs)
        (fun _ => cs) (fun _ => ν)) ∧
    witnessC y a () = if -(1 / (y - 1)) < a + 1 then (y - 1) * a / y + 1 else 1 :=
  ⟨rfl, rfl, ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2⟩⟩,
    rfl, rfl, rfl, rfl, Iff.rfl, rfl⟩

theorem frozen_wlq_scaleMap_injective {y : ℝ} (hy : y ≠ 0) : Function.Injective (scaleMap (E := E) y) :=
  Econ.WerningLiq.scaleMap_injective hy

theorem frozen_wlq_integral_scaleDist {Y : ℕ → ℝ} (hY : ∀ t, 0 < Y t) (ν : ℕ → (ℝ × E) →₀ ℝ) (t : ℕ)
    (f : ℝ × E → ℝ) :
    integral (scaleDist Y ν t) f = integral (ν t) (fun x => f (Y t * x.1, x.2)) :=
  Econ.WerningLiq.integral_scaleDist hY ν t f

theorem frozen_wlq_saving_scale {Y : ℕ → ℝ} (hY : ∀ t, 0 < Y t) (s : E → ℝ) (cn : ℕ → ℝ → E → ℝ)
    (t : ℕ) (a : ℝ) (e : E) :
    saving Y s (scalePolicy Y cn) t a e = Y t * saving (fun _ => 1) s cn t (a / Y t) e :=
  Econ.WerningLiq.saving_scale hY s cn t a e

theorem frozen_wlq_scale_isEulerEq [Fintype E] {β σ : ℝ} {s : E → ℝ} {T : E → E → ℝ} {Y φn Bn Rn βn R : ℕ → ℝ}
    {cn : ℕ → ℝ → E → ℝ} {ν : ℕ → (ℝ × E) →₀ ℝ} (hY : ∀ t, 0 < Y t)
    (h : IsEulerEq βn σ s T (fun _ => 1) φn Bn Rn cn ν)
    (hR : ∀ t, R t = Rn t * (Y (t + 1) / Y t))
    (hβ : ∀ t, βn t = β * (Y (t + 1) / Y t) ^ (1 - σ)) :
    IsEulerEq (fun _ => β) σ s T Y (fun t => Y t * φn t) (fun t => Y t * Bn t) R
      (scalePolicy Y cn) (scaleDist Y ν) :=
  Econ.WerningLiq.scale_isEulerEq hY h hR hβ

theorem frozen_wlq_aggC_scale {Y : ℕ → ℝ} (hY : ∀ t, 0 < Y t) (cn : ℕ → ℝ → E → ℝ)
    (ν : ℕ → (ℝ × E) →₀ ℝ) (t : ℕ) :
    aggC (scalePolicy Y cn) (scaleDist Y ν) t = Y t * aggC cn ν t :=
  Econ.WerningLiq.aggC_scale hY cn ν t

theorem frozen_wlq_witness_saving {R a : ℝ} (hR : 1 < R) (hd : -(1 / (R - 1)) < a + 1) :
    saving (fun _ => 1) (fun _ : Unit => 1) (fun _ => witnessC R) 0 a () = a / R :=
  Econ.WerningLiq.witness_saving hR hd

theorem frozen_wlq_exists_stationary {σ R a₀ : ℝ} (hR : 1 < R) (ha : 0 < a₀) :
    IsStationary (1 / R) σ (fun _ : Unit => 1) (fun _ _ => 1) (1 / (R - 1)) (a₀ / R) R
        (witnessC R) (Finsupp.single (a₀, ()) 1) ∧
      0 < aggC (fun _ => witnessC R) (fun _ => Finsupp.single (a₀, ()) 1) 0 :=
  Econ.WerningLiq.exists_stationary hR ha

theorem frozen_wlq_as_if_log [Fintype E] {β : ℝ} {s : E → ℝ} {T : E → E → ℝ} {φn Bn Rb : ℝ} {cn : ℝ → E → ℝ}
    {ν : (ℝ × E) →₀ ℝ} {Y : ℕ → ℝ} (hY : ∀ t, 0 < Y t)
    (h : IsStationary β 1 s T φn Bn Rb cn ν) (hRb : 0 < Rb) (hC : aggC (fun _ => cn) (fun _ => ν) 0 ≠ 0) :
    IsEulerEq (fun _ => β) 1 s T Y (fun t => Y t * φn) (fun t => Y t * Bn)
        (fun t => Rb * (Y (t + 1) / Y t)) (scalePolicy Y fun _ => cn) (scaleDist Y fun _ => ν) ∧
      ∀ t, aggC (scalePolicy Y fun _ => cn) (scaleDist Y fun _ => ν) (t + 1) /
          aggC (scalePolicy Y fun _ => cn) (scaleDist Y fun _ => ν) t
        = 1 / Rb * (Rb * (Y (t + 1) / Y t)) :=
  Econ.WerningLiq.as_if_log hY h hRb hC

theorem frozen_wlq_as_if_const_growth [Fintype E] {β σ γ : ℝ} {s : E → ℝ} {T : E → E → ℝ} {φn Bn Rb : ℝ}
    {cn : ℝ → E → ℝ} {ν : (ℝ × E) →₀ ℝ} {Y : ℕ → ℝ} (hY : ∀ t, 0 < Y t)
    (hg : ∀ t, Y (t + 1) = γ * Y t)
    (h : IsStationary (β * γ ^ (1 - σ)) σ s T φn Bn Rb cn ν) :
    IsEulerEq (fun _ => β) σ s T Y (fun t => Y t * φn) (fun t => Y t * Bn)
      (fun _ => Rb * γ) (scalePolicy Y fun _ => cn) (scaleDist Y fun _ => ν) :=
  Econ.WerningLiq.as_if_const_growth hY hg h

theorem frozen_wlq_normDiscount_const_iff {β σ γ₁ γ₂ : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 1) (h₁ : 0 < γ₁)
    (h₂ : 0 < γ₂) : β * γ₁ ^ (1 - σ) = β * γ₂ ^ (1 - σ) ↔ γ₁ = γ₂ :=
  Econ.WerningLiq.normDiscount_const_iff hβ hσ h₁ h₂

end Econ.Audit
