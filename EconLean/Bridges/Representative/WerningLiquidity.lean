/-
# Werning's as-if result with positive liquidity

Werning, "Incomplete Markets and Aggregate Demand", NBER WP 21448 (2015);
the zero-liquidity case is `Bridges/Representative/Werning`.

**The economy.** Time is discrete and the aggregate income path `Y t > 0` is
deterministic (perfect foresight over aggregates, as in Werning's main
analysis). A household in idiosyncratic state `e` earns `Y t * s e`
(income risk proportional to aggregate income), and `e` follows a Markov
chain `T e e'`. It holds bonds `a`, consumes `c`, and carries
`a + Y t * s e - c` into the next period at gross rate `R t`, subject to the
borrowing limit `a + Y t * s e - c ≥ -φ t`. Bonds are in supply `B t`
(positive liquidity when `B t > 0`). Utility is CRRA, `u'(c) = c^{-σ}`, with
a period discount factor `β t` (constant in the level economy; time-varying
factors appear after normalization).

**Equilibrium conditions (`IsEulerEq`).** A consumption policy `c t a e` and
finitely supported cross-sectional distributions `μ t` over `(a, e)` such
that consumption is positive and, at every `t` and every state on the feasible
domain (cash on hand above the borrowing limit, `-φ t < a + Y t * s e`), the
borrowing limit holds, the Euler inequality `c^{-σ} ≥ β R E[c'^{-σ}]` holds, with equality when the
borrowing limit is slack (the Kuhn–Tucker conditions); the bond market clears;
the distribution moves by the policy and the Markov chain; the distribution
lives on the feasible domain; and feasible states lead, with positive
probability, only to feasible states (so every Euler condition compares
marginal utilities at feasible states).

**Results.**
* `scale_isEulerEq` (**scaling**): let `(ĉ, μ̂)` (Lean: `cn`, `ν`) satisfy the equilibrium
  conditions in the *normalized* economy with income `s e`, borrowing limit
  `φ̂ t`, supply `B̂ t`, rate `R̂ t` and discount `β̂ t`. Put
  `γ t = Y (t+1) / Y t`. If `R t = R̂ t * γ t` and
  `β̂ t = β * (γ t)^{1-σ}`, then scaling consumption, wealth, the borrowing
  limit and supply by `Y t` (`c t a e = Y t * ĉ t (a / Y t) e`, `φ = Y φ̂`,
  `B = Y B̂`) satisfies the equilibrium conditions in the level economy with
  discount `β`.
* `as_if_log` (**Werning's as-if result, log utility**): with `σ = 1` the
  normalized discount is `β` whatever the growth path. So a stationary
  equilibrium of the no-growth economy at rate `R̄` gives an equilibrium of the
  economy with *any* income path, with `R t = R̄ * Y (t+1) / Y t`, aggregate
  consumption `C t = Y t * Ĉ` (`aggC_scale`), and therefore
  `C (t+1) / C t = (1 / R̄) * R t`: the representative-agent Euler equation for
  log utility with discount factor `β̃ = 1 / R̄`. Incomplete markets
  show up only in the level of `β̃`, not in how interest rates respond to
  growth. (In stationary Aiyagari–Huggett equilibria `R̄ < 1/β`, so `β̃ > β`:
  more patience. That inequality is not proved here.)
* `exists_stationary` (non-vacuity): a one-type economy with `R > 1`, discount
  `1/R`, the natural borrowing limit and constant wealth `a₀ > 0` is a
  stationary equilibrium with positive liquidity and positive consumption.
  The witness is degenerate (one type, no risk, `β R = 1`); it shows the
  conditions are consistent, not that they hold in a genuine Aiyagari–Huggett
  economy.
* `as_if_const_growth`: for general `σ`, along a constant-growth path
  `Y (t+1) = γ * Y t`, a stationary equilibrium at the normalized discount
  `β γ^{1-σ}` and rate `R̄` gives an equilibrium with constant rate `R̄ * γ`.
  Here `R̄` itself depends on `γ` (through the normalized discount), so this is
  a balanced-growth statement, not a growth-invariant as-if Euler equation.
* `normDiscount_const_iff`: when `σ ≠ 1`, the normalized discount factor
  `β (γ t)^{1-σ}` is the same in two periods iff growth is. So beyond log
  utility, varying growth makes the normalized problem non-stationary and the
  scaling argument above does not deliver an as-if result. (This does not
  prove that an aggregate Euler equation fails.)

**Scope.** These are equilibrium *conditions* (Kuhn–Tucker conditions for
every feasible state, market clearing and the law of motion), not a proof that the
policy is optimal: transversality and the sufficiency of the Euler equation
are not formalized, and neither is existence of the stationary equilibrium
(see `Macro/HA`). Who pays the interest on liquidity (a government budget
with taxes proportional to income) is not modelled: only bond-market clearing
is imposed, and goods-market clearing `C = Y` is not: aggregate consumption
`Ĉ` is whatever the normalized equilibrium gives (with a proportional tax of
`(R̄ - 1) B̂` per unit of income financing interest and after-tax shares, one
gets `Ĉ = 1`; not formalized). The results construct an equilibrium; they do
not show it is the unique one. Distributions are finitely supported and the conditions do
not require `T` to be stochastic or weights to be nonnegative; these are
not needed for the scaling argument; neither are `β > 0` and `R > 0`. Aggregate shocks are perfect-foresight paths, as in Werning's
main analysis; his results with aggregate uncertainty and cyclical risk are
not covered here (see `Bridges/Representative/Werning` for the zero-liquidity
case with aggregate risk).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finsupp.Basic

@[expose] public section

namespace Econ

namespace WerningLiq

open Finset Real

variable {E : Type*}

/-- End-of-period savings `a + Y t * s e - c t a e`. -/
def saving (Y : ℕ → ℝ) (s : E → ℝ) (c : ℕ → ℝ → E → ℝ) (t : ℕ) (a : ℝ) (e : E) : ℝ :=
  a + Y t * s e - c t a e

/-- Integral of `f` against a finitely supported (signed) distribution. -/
def integral (μ : (ℝ × E) →₀ ℝ) (f : ℝ × E → ℝ) : ℝ := μ.sum fun x w => w * f x

/-- **Equilibrium conditions** of the income-fluctuation economy: positive
consumption; on the feasible domain `-φ t < a + Y t * s e`, the borrowing
limit and the Kuhn–Tucker Euler conditions; bond-market clearing and the law
of motion of the distribution; the domain is closed under the policy and
carries the distribution. -/
structure IsEulerEq [Fintype E] (β : ℕ → ℝ) (σ : ℝ) (s : E → ℝ) (T : E → E → ℝ)
    (Y φ B R : ℕ → ℝ) (c : ℕ → ℝ → E → ℝ) (μ : ℕ → (ℝ × E) →₀ ℝ) : Prop where
  pos : ∀ t a e, 0 < c t a e
  limit : ∀ t a e, -φ t < a + Y t * s e → -φ t ≤ saving Y s c t a e
  euler : ∀ t a e, -φ t < a + Y t * s e → β t * R t * ∑ e', T e e' * c (t + 1) (R t * saving Y s c t a e) e' ^ (-σ)
    ≤ c t a e ^ (-σ)
  slack : ∀ t a e, -φ t < a + Y t * s e → -φ t < saving Y s c t a e →
    c t a e ^ (-σ) = β t * R t * ∑ e', T e e' * c (t + 1) (R t * saving Y s c t a e) e' ^ (-σ)
  clear : ∀ t, integral (μ t) (fun x => saving Y s c t x.1 x.2) = B t
  motion : ∀ t (f : ℝ × E → ℝ), integral (μ (t + 1)) f =
    integral (μ t) (fun x => ∑ e', T x.2 e' * f (R t * saving Y s c t x.1 x.2, e'))
  /-- The feasible domain is closed under the policy: next-period states reached
  with positive probability are feasible. -/
  next : ∀ t a e e', -φ t < a + Y t * s e → T e e' ≠ 0 →
    -φ (t + 1) < R t * saving Y s c t a e + Y (t + 1) * s e'
  /-- The distribution lives on the feasible domain. -/
  supp : ∀ t x, x ∈ (μ t).support → -φ t < x.1 + Y t * s x.2

/-- Aggregate consumption. -/
def aggC (c : ℕ → ℝ → E → ℝ) (μ : ℕ → (ℝ × E) →₀ ℝ) (t : ℕ) : ℝ :=
  integral (μ t) (fun x => c t x.1 x.2)

/-- Scaling wealth by `y`. -/
def scaleMap (y : ℝ) (x : ℝ × E) : ℝ × E := (y * x.1, x.2)

/-- The level economy's policy built from a normalized one. -/
noncomputable def scalePolicy (Y : ℕ → ℝ) (cn : ℕ → ℝ → E → ℝ) (t : ℕ) (a : ℝ) (e : E) : ℝ :=
  Y t * cn t (a / Y t) e

/-- The level economy's distribution built from a normalized one. -/
noncomputable def scaleDist (Y : ℕ → ℝ) (ν : ℕ → (ℝ × E) →₀ ℝ) (t : ℕ) : (ℝ × E) →₀ ℝ :=
  Finsupp.mapDomain (scaleMap (Y t)) (ν t)

theorem scaleMap_injective {y : ℝ} (hy : y ≠ 0) : Function.Injective (scaleMap (E := E) y) := by
  rintro ⟨a, e⟩ ⟨b, e'⟩ h
  simp only [scaleMap, Prod.mk.injEq] at h
  exact Prod.ext (mul_left_cancel₀ hy h.1) h.2

theorem integral_scaleDist {Y : ℕ → ℝ} (hY : ∀ t, 0 < Y t) (ν : ℕ → (ℝ × E) →₀ ℝ) (t : ℕ)
    (f : ℝ × E → ℝ) :
    integral (scaleDist Y ν t) f = integral (ν t) (fun x => f (Y t * x.1, x.2)) := by
  unfold integral scaleDist
  rw [Finsupp.sum_mapDomain_index_inj (scaleMap_injective (hY t).ne')]
  rfl

theorem saving_scale {Y : ℕ → ℝ} (hY : ∀ t, 0 < Y t) (s : E → ℝ) (cn : ℕ → ℝ → E → ℝ)
    (t : ℕ) (a : ℝ) (e : E) :
    saving Y s (scalePolicy Y cn) t a e = Y t * saving (fun _ => 1) s cn t (a / Y t) e := by
  have := (hY t).ne'
  simp only [saving, scalePolicy]
  field_simp

/-- **Scaling.** A normalized equilibrium scales up to an equilibrium of the
economy with income path `Y`, when the normalized rate and discount absorb
growth: `R t = Rn t * γ t` and `βn t = β * γ t ^ (1 - σ)`, `γ t = Y (t+1) / Y t`. -/
theorem scale_isEulerEq [Fintype E] {β σ : ℝ} {s : E → ℝ} {T : E → E → ℝ} {Y φn Bn Rn βn R : ℕ → ℝ}
    {cn : ℕ → ℝ → E → ℝ} {ν : ℕ → (ℝ × E) →₀ ℝ} (hY : ∀ t, 0 < Y t)
    (h : IsEulerEq βn σ s T (fun _ => 1) φn Bn Rn cn ν)
    (hR : ∀ t, R t = Rn t * (Y (t + 1) / Y t))
    (hβ : ∀ t, βn t = β * (Y (t + 1) / Y t) ^ (1 - σ)) :
    IsEulerEq (fun _ => β) σ s T Y (fun t => Y t * φn t) (fun t => Y t * Bn t) R
      (scalePolicy Y cn) (scaleDist Y ν) := by
  -- next-period normalized wealth
  have hnext : ∀ t a e, R t * saving Y s (scalePolicy Y cn) t a e / Y (t + 1)
      = Rn t * saving (fun _ => 1) s cn t (a / Y t) e := by
    intro t a e
    have h0 := (hY t).ne'; have h1 := (hY (t + 1)).ne'
    rw [saving_scale hY, hR]
    field_simp
  -- marginal utility scales
  have hmu : ∀ t a e, scalePolicy Y cn t a e ^ (-σ) = Y t ^ (-σ) * cn t (a / Y t) e ^ (-σ) := by
    intro t a e
    exact mul_rpow (hY t).le (h.pos _ _ _).le
  -- the Euler right-hand side scales
  have hrhs : ∀ t a e, β * R t * ∑ e', T e e' *
        scalePolicy Y cn (t + 1) (R t * saving Y s (scalePolicy Y cn) t a e) e' ^ (-σ)
      = Y t ^ (-σ) * (βn t * Rn t * ∑ e', T e e' *
        cn (t + 1) (Rn t * saving (fun _ => 1) s cn t (a / Y t) e) e' ^ (-σ)) := by
    intro t a e
    simp_rw [hmu, hnext]
    have hγ : 0 < Y (t + 1) / Y t := div_pos (hY _) (hY _)
    have hYt : Y (t + 1) ^ (-σ) = Y t ^ (-σ) * (Y (t + 1) / Y t) ^ (-σ) := by
      rw [← mul_rpow (hY t).le hγ.le]
      congr 1
      field_simp [(hY t).ne']
    have hpow : (Y (t + 1) / Y t) ^ (1 - σ) = (Y (t + 1) / Y t) * (Y (t + 1) / Y t) ^ (-σ) := by
      rw [sub_eq_add_neg, rpow_add hγ, rpow_one]
    rw [hβ, hR, hpow, hYt]
    simp_rw [mul_left_comm (T e _) (Y t ^ (-σ) * _)]
    rw [← mul_sum]
    ring
  have hYpos : ∀ t, 0 < Y t ^ (-σ) := fun t => rpow_pos_of_pos (hY t) _
  have hdom : ∀ t a e, -(Y t * φn t) < a + Y t * s e → -φn t < a / Y t + 1 * s e := by
    intro t a e hd
    have h0 := hY t
    rw [one_mul, ← sub_lt_iff_lt_add, lt_div_iff₀ h0]
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t a e
    exact mul_pos (hY t) (h.pos _ _ _)
  · intro t a e hd
    rw [saving_scale hY]
    have := h.limit t (a / Y t) e (hdom t a e hd)
    nlinarith [hY t]
  · intro t a e hd
    rw [hrhs t a e, hmu t a e]
    exact mul_le_mul_of_nonneg_left (h.euler _ _ _ (hdom t a e hd)) (hYpos t).le
  · intro t a e hd hs
    rw [hrhs t a e, hmu t a e]
    rw [saving_scale hY] at hs
    have : -φn t < saving (fun _ => 1) s cn t (a / Y t) e := by
      by_contra hc
      push Not at hc
      nlinarith [hY t]
    rw [h.slack _ _ _ (hdom t a e hd) this]
  · intro t
    rw [integral_scaleDist hY]
    simp_rw [saving_scale hY]
    have hc := h.clear t
    unfold integral at hc ⊢
    rw [← hc, Finsupp.mul_sum]
    apply Finsupp.sum_congr
    intro x _
    simp only [mul_div_cancel_left₀ _ (hY t).ne']
    ring
  · intro t f
    rw [integral_scaleDist hY, integral_scaleDist hY,
      h.motion t (fun x => f (Y (t + 1) * x.1, x.2))]
    unfold integral
    apply Finsupp.sum_congr
    intro x _
    congr 1
    apply sum_congr rfl
    intro e' _
    congr 3
    simp only
    have h1 := (hY (t + 1)).ne'
    have := hnext t (Y t * x.1) x.2
    rw [mul_div_cancel_left₀ _ (hY t).ne'] at this
    rw [← this]
    field_simp
  · intro t a e e' hd hT
    have h0 := hY t
    have h1 := hY (t + 1)
    have hn := h.next t (a / Y t) e e' (hdom t a e hd) hT
    have := hnext t a e
    rw [div_eq_iff h1.ne'] at this
    rw [this]
    simp only [one_mul] at hn ⊢
    nlinarith
  · intro t x hx
    classical
    have hx' := Finsupp.mapDomain_support hx
    simp only [Finset.mem_image] at hx'
    obtain ⟨y, hy, rfl⟩ := hx'
    have := h.supp t y hy
    simp only [scaleMap, one_mul] at this ⊢
    nlinarith [hY t]

/-- Aggregate consumption scales with income. -/
theorem aggC_scale {Y : ℕ → ℝ} (hY : ∀ t, 0 < Y t) (cn : ℕ → ℝ → E → ℝ)
    (ν : ℕ → (ℝ × E) →₀ ℝ) (t : ℕ) :
    aggC (scalePolicy Y cn) (scaleDist Y ν) t = Y t * aggC cn ν t := by
  unfold aggC
  rw [integral_scaleDist hY]
  unfold integral
  rw [Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro x _
  simp only [scalePolicy]
  rw [mul_div_cancel_left₀ _ (hY t).ne']
  ring

/-- A **stationary** equilibrium of the no-growth economy: constant rate `Rb`,
policy and distribution independent of time. -/
def IsStationary [Fintype E] (β σ : ℝ) (s : E → ℝ) (T : E → E → ℝ) (φn Bn Rb : ℝ) (cn : ℝ → E → ℝ)
    (ν : (ℝ × E) →₀ ℝ) : Prop :=
  IsEulerEq (fun _ => β) σ s T (fun _ => 1) (fun _ => φn) (fun _ => Bn) (fun _ => Rb)
    (fun _ => cn) (fun _ => ν)

/-- The witness policy: on the feasible domain, consume the annuity value
`(R - 1) a / R + 1` of wealth plus income (so wealth stays constant);
off the domain, consume `1` (any positive value). -/
noncomputable def witnessC (R a : ℝ) (_ : Unit) : ℝ :=
  if -(1 / (R - 1)) < a + 1 then (R - 1) * a / R + 1 else 1

theorem witness_saving {R a : ℝ} (hR : 1 < R) (hd : -(1 / (R - 1)) < a + 1) :
    saving (fun _ => 1) (fun _ : Unit => 1) (fun _ => witnessC R) 0 a () = a / R := by
  simp only [saving, witnessC, hd, ↓reduceIte]
  have : R ≠ 0 := by linarith
  field_simp
  ring

/-- **Non-vacuity.** For any `σ`, `R > 1` and `a₀ > 0`, a one-type economy
(no idiosyncratic risk, income `1`, discount `1/R`, natural borrowing limit
`1/(R-1)`) with all households holding `a₀` is a stationary equilibrium with
liquidity `a₀/R > 0` and positive aggregate consumption. -/
theorem exists_stationary {σ R a₀ : ℝ} (hR : 1 < R) (ha : 0 < a₀) :
    IsStationary (1 / R) σ (fun _ : Unit => 1) (fun _ _ => 1) (1 / (R - 1)) (a₀ / R) R
        (witnessC R) (Finsupp.single (a₀, ()) 1) ∧
      0 < aggC (fun _ => witnessC R) (fun _ => Finsupp.single (a₀, ()) 1) 0 := by
  have hR0 : 0 < R := by linarith
  have hR1 : 0 < R - 1 := by linarith
  have hsav : ∀ t a, -(1 / (R - 1)) < a + 1 →
      saving (fun _ => 1) (fun _ : Unit => 1) (fun _ => witnessC R) t a () = a / R :=
    fun _ a hd => witness_saving hR hd
  have hpos : ∀ a, 0 < witnessC R a () := by
    intro a
    unfold witnessC
    split_ifs with hd
    · have : -1 < (R - 1) * (a + 1) := by
        have := (div_lt_iff₀ hR1).1 (by rw [neg_div]; exact hd)
        linarith
      have : 0 < (R - 1) * a + R := by nlinarith
      have : (R - 1) * a / R + 1 = ((R - 1) * a + R) / R := by field_simp
      rw [this]; positivity
    · exact one_pos
  have hdom0 : -(1 / (R - 1)) < a₀ + 1 := by
    have : 0 < 1 / (R - 1) := by positivity
    linarith
  have hlim : ∀ a, -(1 / (R - 1)) < a + 1 → -(1 / (R - 1)) ≤ a / R := by
    intro a hd
    rw [le_div_iff₀ hR0]
    have h2 : -1 < (R - 1) * (a + 1) := by
      have := (div_lt_iff₀ hR1).1 (by rw [neg_div]; exact hd)
      linarith
    have : -(1 / (R - 1)) * R = -R / (R - 1) := by ring
    rw [this, div_le_iff₀ hR1]
    nlinarith
  have heul : ∀ a, -(1 / (R - 1)) < a + 1 →
      witnessC R a () ^ (-σ) = 1 / R * R * ∑ e' : Unit, (1 : ℝ) *
        witnessC R (R * (a / R)) e' ^ (-σ) := by
    intro a hd
    rw [mul_div_cancel₀ _ hR0.ne', one_div_mul_cancel hR0.ne']
    simp
  refine ⟨⟨fun _ a e => hpos a, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro t a ⟨⟩ hd
    simp only [one_mul] at hd
    rw [hsav t a hd]; exact hlim a hd
  · rintro t a ⟨⟩ hd
    simp only [one_mul] at hd
    rw [hsav t a hd, ← heul a hd]
  · rintro t a ⟨⟩ hd -
    simp only [one_mul] at hd
    rw [hsav t a hd, ← heul a hd]
  · intro t
    simp only [integral, Finsupp.sum_single_index, zero_mul, one_mul]
    exact hsav t a₀ (by simpa using hdom0)
  · intro t f
    simp only [integral, Finsupp.sum_single_index, zero_mul, one_mul]
    rw [hsav t a₀ hdom0, mul_div_cancel₀ _ hR0.ne']
    simp
  · rintro t a ⟨⟩ ⟨⟩ hd -
    simp only [one_mul] at hd ⊢
    rw [hsav t a hd, mul_div_cancel₀ _ hR0.ne']
    exact hd
  · rintro t x hx
    have := Finsupp.support_single_subset hx
    rw [Finset.mem_singleton] at this
    subst this
    simpa using hdom0
  · simp only [aggC, integral, Finsupp.sum_single_index, zero_mul, one_mul]
    exact hpos a₀

/-- **Werning's as-if result with positive liquidity, log utility.** A
stationary equilibrium of the no-growth economy (rate `Rb`, liquidity `Bn`)
gives an equilibrium for any income path, with liquidity and the borrowing
limit proportional to income, `R t = Rb * Y (t+1) / Y t`, and aggregate
consumption satisfying the representative-agent log Euler equation
`C (t+1) / C t = (1 / Rb) * R t`. -/
theorem as_if_log [Fintype E] {β : ℝ} {s : E → ℝ} {T : E → E → ℝ} {φn Bn Rb : ℝ} {cn : ℝ → E → ℝ}
    {ν : (ℝ × E) →₀ ℝ} {Y : ℕ → ℝ} (hY : ∀ t, 0 < Y t)
    (h : IsStationary β 1 s T φn Bn Rb cn ν) (hRb : 0 < Rb) (hC : aggC (fun _ => cn) (fun _ => ν) 0 ≠ 0) :
    IsEulerEq (fun _ => β) 1 s T Y (fun t => Y t * φn) (fun t => Y t * Bn)
        (fun t => Rb * (Y (t + 1) / Y t)) (scalePolicy Y fun _ => cn) (scaleDist Y fun _ => ν) ∧
      ∀ t, aggC (scalePolicy Y fun _ => cn) (scaleDist Y fun _ => ν) (t + 1) /
          aggC (scalePolicy Y fun _ => cn) (scaleDist Y fun _ => ν) t
        = 1 / Rb * (Rb * (Y (t + 1) / Y t)) := by
  refine ⟨scale_isEulerEq hY h (fun _ => rfl) (fun t => by simp), fun t => ?_⟩
  rw [aggC_scale hY, aggC_scale hY]
  have hC' : ∀ t, aggC (fun _ => cn) (fun _ => ν) t = aggC (fun _ => cn) (fun _ => ν) 0 :=
    fun _ => rfl
  rw [hC' (t + 1), hC' t]
  have := (hY t).ne'
  field_simp

/-- **As-if along constant growth, any `σ`.** With `Y (t+1) = γ * Y t`, a
stationary equilibrium at the normalized discount `β * γ ^ (1 - σ)` and rate `Rb`
gives an equilibrium of the level economy with discount `β` and constant rate
`Rb * γ`. -/
theorem as_if_const_growth [Fintype E] {β σ γ : ℝ} {s : E → ℝ} {T : E → E → ℝ} {φn Bn Rb : ℝ}
    {cn : ℝ → E → ℝ} {ν : (ℝ × E) →₀ ℝ} {Y : ℕ → ℝ} (hY : ∀ t, 0 < Y t)
    (hg : ∀ t, Y (t + 1) = γ * Y t)
    (h : IsStationary (β * γ ^ (1 - σ)) σ s T φn Bn Rb cn ν) :
    IsEulerEq (fun _ => β) σ s T Y (fun t => Y t * φn) (fun t => Y t * Bn)
      (fun _ => Rb * γ) (scalePolicy Y fun _ => cn) (scaleDist Y fun _ => ν) := by
  have hγ : ∀ t, Y (t + 1) / Y t = γ := fun t => by
    rw [hg, mul_div_cancel_right₀ _ (hY t).ne']
  exact scale_isEulerEq hY h (fun t => by rw [hγ]) (fun t => by rw [hγ])

/-- Beyond log utility the normalized discount factor moves with growth: for
`σ ≠ 1` and `β ≠ 0`, `β γ₁^{1-σ} = β γ₂^{1-σ}` iff `γ₁ = γ₂` (positive growth
factors). -/
theorem normDiscount_const_iff {β σ γ₁ γ₂ : ℝ} (hβ : β ≠ 0) (hσ : σ ≠ 1) (h₁ : 0 < γ₁)
    (h₂ : 0 < γ₂) : β * γ₁ ^ (1 - σ) = β * γ₂ ^ (1 - σ) ↔ γ₁ = γ₂ := by
  rw [mul_right_inj' hβ]
  constructor
  · intro h
    have hs : (1 - σ) ≠ 0 := sub_ne_zero.2 (Ne.symm hσ)
    have := congrArg (fun x => x ^ (1 - σ)⁻¹) h
    rwa [← rpow_mul h₁.le, ← rpow_mul h₂.le, mul_inv_cancel₀ hs, rpow_one, rpow_one] at this
  · rintro rfl; rfl

end WerningLiq

end Econ
