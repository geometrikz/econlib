/-
# Mundell–Fleming: policy effectiveness under fixed and floating rates

Mundell (1963); Fleming (1962); Obstfeld and Rogoff, *Foundations*, §9.1;
Krugman, Obstfeld and Melitz, ch. 17–18.

**Setting.** Small open economy, linear, perfect capital mobility, fixed
prices. Goods market `y = −a i + b e + g` (`b > 0`; `e` is the nominal
exchange rate, a rise is a depreciation, `g` is fiscal policy); money market
`m = y − c i`; perfect capital mobility pins `i = i*`
(`IsEq`).

* Floating rates: `m` is set by the central bank, `e` is endogenous.
* Fixed rates: `e = ē` is set; `m` is endogenous (the central bank
  accommodates money demand to defend the peg).

**Results.**
* `floating_iff`: under floating rates the equilibrium is unique, with
  `y = m + c i*` and `e = (m + (a + c) i* − g)/b`.
  `floating_fiscal_ineffective`: fiscal policy does not move output (full
  crowding out through appreciation); `floating_monetary`: a money
  increase raises output one-for-one and depreciates the currency.
* `fixed_iff`: under a peg, `y = −a i* + b ē + g` and `m = y − c i*`.
  `fixed_fiscal`: fiscal policy raises output one-for-one;
  `peg_credit_offset`: with `m = d + R` (credit plus reserves), an
  open-market credit expansion leaves output unchanged and is fully offset
  by a reserve loss.
* `floating_fiscal_appreciates`, `floating_monetary_depreciates`: the signs.

**Deviations.** Static, fixed prices normalized `p = p* = 1` (so `e` is
also the real exchange rate), `b > 0` is the Marshall–Lerner condition, no
expectations of exchange-rate changes (static expectations), linear
functional forms. Both regimes share the predicate `IsEq`; the regime is
which variable the theorem holds fixed (`m` under floating, `e = ē` under a
peg). `a, c > 0` are interpretive assumptions, not used by the proofs.
Under the peg, reserves are the residual `R = m − d` by assumption: there
is no explicit sterilisation or balance-of-payments equation.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace Econ
namespace MundellFleming

/-- Equilibrium given policy `(g, m, ē?)` and world rate `i*`. -/
def IsEq (a b c istar g m y i e : ℝ) : Prop :=
  y = -a * i + b * e + g ∧ m = y - c * i ∧ i = istar

/-- **Floating rates**: the unique equilibrium. -/
theorem floating_iff {a b c istar g m y i e : ℝ} (hb : 0 < b) :
    IsEq a b c istar g m y i e ↔
      y = m + c * istar ∧ i = istar ∧ e = (m + (a + c) * istar - g) / b := by
  unfold IsEq
  constructor
  · rintro ⟨h1, h2, h3⟩
    subst h3
    refine ⟨by linarith, rfl, ?_⟩
    rw [eq_div_iff hb.ne']; linarith
  · rintro ⟨h1, h2, h3⟩
    subst h2
    refine ⟨?_, by linarith, rfl⟩
    rw [h3, h1]; field_simp; ring

/-- **Fiscal policy is ineffective under floating rates.** -/
theorem floating_fiscal_ineffective {a b c istar g g' m y y' i i' e e' : ℝ} (hb : 0 < b)
    (h : IsEq a b c istar g m y i e) (h' : IsEq a b c istar g' m y' i' e') :
    y' = y ∧ e' - e = -(g' - g) / b := by
  rw [floating_iff hb] at h h'
  refine ⟨by rw [h.1, h'.1], ?_⟩
  rw [h.2.2, h'.2.2]; field_simp; ring

/-- **Monetary policy works under floating rates.** -/
theorem floating_monetary {a b c istar g m m' y y' i i' e e' : ℝ} (hb : 0 < b)
    (h : IsEq a b c istar g m y i e) (h' : IsEq a b c istar g m' y' i' e') :
    y' - y = m' - m ∧ e' - e = (m' - m) / b := by
  rw [floating_iff hb] at h h'
  refine ⟨by rw [h.1, h'.1]; ring, ?_⟩
  rw [h.2.2, h'.2.2]; field_simp; ring

/-- **Fixed rates**: given the peg `ē`, output and money are determined. -/
theorem fixed_iff {a b c istar g ebar m y i : ℝ} :
    IsEq a b c istar g m y i ebar ↔
      y = -a * istar + b * ebar + g ∧ i = istar ∧ m = y - c * istar := by
  unfold IsEq
  constructor
  · rintro ⟨h1, h2, rfl⟩; exact ⟨h1, rfl, h2⟩
  · rintro ⟨h1, rfl, h3⟩; exact ⟨h1, h3, rfl⟩

/-- **Fiscal policy is fully effective under a peg.** -/
theorem fixed_fiscal {a b c istar g g' ebar m m' y y' i i' : ℝ}
    (h : IsEq a b c istar g m y i ebar) (h' : IsEq a b c istar g' m' y' i' ebar) :
    y' - y = g' - g ∧ m' - m = g' - g := by
  rw [fixed_iff] at h h'
  refine ⟨by rw [h.1, h'.1]; ring, ?_⟩
  rw [h.2.2, h'.2.2, h.1, h'.1]; ring

/-- **Monetary policy is ineffective under a peg.** Write the money stock
as domestic credit plus reserves, `m = d + R`. With `g` and `ē` given, an
open-market expansion of credit `d → d'` leaves output unchanged and is fully
offset by a reserve loss, `R' − R = −(d' − d)`. -/
theorem peg_credit_offset {a b c istar g ebar d d' R R' y y' i i' : ℝ}
    (h : IsEq a b c istar g (d + R) y i ebar) (h' : IsEq a b c istar g (d' + R') y' i' ebar) :
    y' = y ∧ R' - R = -(d' - d) := by
  rw [fixed_iff] at h h'
  refine ⟨by rw [h.1, h'.1], ?_⟩
  have e1 := h.2.2; have e2 := h'.2.2
  rw [h.1] at e1; rw [h'.1] at e2
  linarith

/-- Sign: a fiscal expansion **appreciates** the currency under floating. -/
theorem floating_fiscal_appreciates {a b c istar g g' m y y' i i' e e' : ℝ} (hb : 0 < b)
    (h : IsEq a b c istar g m y i e) (h' : IsEq a b c istar g' m y' i' e') (hg : g < g') :
    e' < e := by
  have := (floating_fiscal_ineffective hb h h').2
  have : -(g' - g) / b < 0 := div_neg_of_neg_of_pos (by linarith) hb
  linarith

/-- Sign: a monetary expansion **depreciates** the currency under floating. -/
theorem floating_monetary_depreciates {a b c istar g m m' y y' i i' e e' : ℝ} (hb : 0 < b)
    (h : IsEq a b c istar g m y i e) (h' : IsEq a b c istar g m' y' i' e') (hm : m < m') :
    e < e' ∧ y < y' := by
  have h2 := floating_monetary hb h h'
  have : 0 < (m' - m) / b := div_pos (by linarith) hb
  constructor <;> linarith [h2.1, h2.2]

end MundellFleming
end Econ

end
