/-
# Krugman's liquidity trap: current money is irrelevant, expected money is not

Krugman (1998), "It's Baaack: Japan's Slump and the Return of the
Liquidity Trap", BPEA; Eggertsson and Woodford (2003), BPEA; Woodford,
*Interest and Prices*, ch. 2.

**Setting.** Two periods, flexible prices, an endowment `Y > 0` today
and `Y* > 0` tomorrow (only `P* Y* = M*` enters, so `Y*` is not a
parameter), log utility with discount factor `β > 0`. Tomorrow the
economy is normal and the price level is `P* = M*/Y*` (quantity theory),
where `M*` is the money supply expected for tomorrow. Today, with money
`M > 0`, an equilibrium is a price level `P > 0` and nominal rate `i ≥ 0`
with
* the Euler equation `1 + i = (Y*/Y)(P*/P)/β`, i.e. `(1 + i) β P Y = M*`;
* money demand `P Y ≤ M` with equality when `i > 0` (cash-in-advance with
  complementary slackness: at `i = 0` households hold excess money).

**Results.**
* `isEq_iff`: the equilibrium is unique: if `M < M*/β` then `P = M/Y` and
  `1 + i = M*/(β M) > 1`; if `M ≥ M*/β` the economy is in a **liquidity
  trap**, `i = 0` and `P = M*/(β Y)`.
* `trap_current_irrelevant`: in the trap, raising current money leaves the
  price level unchanged.
* `expected_money_effective`, `trap_expected_mono`: in the trap the price
  level is `M*/(β Y)`, so raising expected money (within the trap) raises
  it.
* `escape_iff`: the equilibrium has `i > 0` iff expected money exceeds
  `β M` (Krugman's "promise to be irresponsible" in reduced form).
* `trap_const_money`: with constant money `M* = M` the trap occurs iff
  `β ≥ 1`.
* `normal_quantity_theory`: outside the trap current money is neutral in
  the quantity-theory sense, `P ∝ M`.

**Deviations.** Because `P* = M*/Y*`, future output `Y*` cancels from the
threshold, which is `M*/β`; so a low natural rate from weak future output
cannot by itself produce a trap here, and with constant money a trap
exists iff `β ≥ 1` (a non-positive rate of time preference, so the natural
rate `(Y*/Y)/β − 1` is `≤ 0` when `Y* = Y`). Krugman makes the same
flexible-price point: a trap requires the public to expect monetary expansion to be reversed. `M*` is
an exogenous parameter; commitment and credibility (the point of the
"irresponsibility" slogan) are interpretation, not modelled.
Flexible prices (so the slump in output from Krugman's
sticky-price extension is not modelled; the result is about the price
level and the interest rate), two periods with tomorrow's price level
fixed by the quantity theory, and log utility.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace Econ
namespace KrugmanTrap

structure Params where
  β : ℝ
  Y : ℝ
  hβ : 0 < β
  hY : 0 < Y

namespace Params
variable (P : Params)

/-- Equilibrium today, given current money `M` and expected money `Ms`. -/
def IsEq (M Ms p i : ℝ) : Prop :=
  0 < p ∧ 0 ≤ i ∧ p * P.Y ≤ M ∧ i * (M - p * P.Y) = 0 ∧ (1 + i) * P.β * p * P.Y = Ms

/-- **The unique equilibrium**, in and out of the trap. -/
theorem isEq_iff {M Ms : ℝ} (hM : 0 < M) (hMs : 0 < Ms) (p i : ℝ) :
    P.IsEq M Ms p i ↔
      (M < Ms / P.β ∧ p = M / P.Y ∧ 1 + i = Ms / (P.β * M)) ∨
        (Ms / P.β ≤ M ∧ p = Ms / (P.β * P.Y) ∧ i = 0) := by
  have hβ := P.hβ; have hY := P.hY
  constructor
  · rintro ⟨hp, hi, hmd, hcs, heu⟩
    rcases hi.lt_or_eq with hpos | hzero
    · left
      have hm : p * P.Y = M := by
        have := (mul_eq_zero.1 hcs).resolve_left hpos.ne'; linarith
      have hpv : p = M / P.Y := by field_simp; linarith
      have h1 : 1 + i = Ms / (P.β * M) := by
        rw [eq_div_iff (by positivity)]; rw [← hm]; linarith
      refine ⟨?_, hpv, h1⟩
      rw [lt_div_iff₀ hβ]
      have : P.β * M < (1 + i) * P.β * M := by nlinarith [mul_pos hβ hM]
      have e : (1 + i) * P.β * M = Ms := by rw [← hm]; linarith
      linarith
    · right
      subst hzero
      have hpv : p = Ms / (P.β * P.Y) := by
        rw [eq_div_iff (by positivity)]; linarith
      refine ⟨?_, hpv, rfl⟩
      rw [div_le_iff₀ hβ]; nlinarith
  · rintro (⟨hlt, rfl, h1⟩ | ⟨hle, rfl, rfl⟩)
    · have hpY : M / P.Y * P.Y = M := by field_simp
      have hi : i = Ms / (P.β * M) - 1 := by linarith
      have hgt : 1 < Ms / (P.β * M) := by
        rw [lt_div_iff₀ (by positivity)]; rw [lt_div_iff₀ hβ] at hlt; linarith
      refine ⟨div_pos hM hY, by linarith, by rw [hpY], by rw [hpY, sub_self, mul_zero], ?_⟩
      rw [h1]; field_simp
    · refine ⟨by positivity, le_rfl, ?_, by simp, ?_⟩
      · have : Ms / (P.β * P.Y) * P.Y = Ms / P.β := by field_simp
        rw [this]; exact hle
      · field_simp; ring

/-- The trap price level. -/
def pTrap (Ms : ℝ) : ℝ := Ms / (P.β * P.Y)

/-- **In the trap, current money is irrelevant.** -/
theorem trap_current_irrelevant {M M' Ms p p' i i' : ℝ} (hM : 0 < M)
    (hMs : 0 < Ms) (hle : Ms / P.β ≤ M) (hle' : M ≤ M')
    (h : P.IsEq M Ms p i) (h' : P.IsEq M' Ms p' i') : p = p' ∧ i = 0 ∧ i' = 0 := by
  rcases (P.isEq_iff hM hMs p i).1 h with ⟨hlt, -⟩ | ⟨-, hp, hi⟩
  · linarith
  rcases (P.isEq_iff (lt_of_lt_of_le hM hle') hMs p' i').1 h' with ⟨hlt', -⟩ | ⟨-, hp', hi'⟩
  · linarith
  exact ⟨hp.trans hp'.symm, hi, hi'⟩

/-- **In the trap, expected money moves the price level one-for-one.** -/
theorem expected_money_effective {M Ms p i : ℝ} (hM : 0 < M) (hMs : 0 < Ms)
    (h : P.IsEq M Ms p i) (htrap : Ms / P.β ≤ M) : p = P.pTrap Ms ∧ i = 0 := by
  rcases (P.isEq_iff hM hMs p i).1 h with ⟨hlt, -⟩ | ⟨-, hp, hi⟩
  · linarith
  · exact ⟨hp, hi⟩

theorem pTrap_strictMono : StrictMono P.pTrap := by
  intro a b hab
  unfold pTrap
  exact div_lt_div_of_pos_right hab (mul_pos P.hβ P.hY)

/-- **Within the trap, more expected money raises the price level.** -/
theorem trap_expected_mono {M Ms Ms' p p' i i' : ℝ} (hM : 0 < M) (hMs : 0 < Ms)
    (hlt : Ms < Ms') (hle : Ms' / P.β ≤ M) (h : P.IsEq M Ms p i) (h' : P.IsEq M Ms' p' i') :
    p < p' := by
  have hle0 : Ms / P.β ≤ M := le_trans (div_le_div_of_nonneg_right hlt.le P.hβ.le) hle
  rw [(P.expected_money_effective hM hMs h hle0).1,
    (P.expected_money_effective hM (hMs.trans hlt) h' hle).1]
  exact P.pTrap_strictMono hlt

/-- **Escaping the trap**: the equilibrium has `i > 0` iff expected money
exceeds `β M`. -/
theorem escape_iff {M Ms p i : ℝ} (hM : 0 < M) (hMs : 0 < Ms) (h : P.IsEq M Ms p i) :
    0 < i ↔ P.β * M < Ms := by
  have hβ := P.hβ
  rcases (P.isEq_iff hM hMs p i).1 h with ⟨hlt, -, h1⟩ | ⟨hle, -, rfl⟩
  · rw [lt_div_iff₀ hβ] at hlt
    refine ⟨fun _ => by linarith, fun _ => ?_⟩
    have : 1 < Ms / (P.β * M) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  · rw [div_le_iff₀ hβ] at hle
    exact ⟨fun h => absurd h (lt_irrefl 0), fun h => by linarith⟩

/-- **Outside the trap the quantity theory holds.** -/
theorem normal_quantity_theory {M Ms p i : ℝ} (hM : 0 < M) (hMs : 0 < Ms)
    (h : P.IsEq M Ms p i) (hn : M < Ms / P.β) : p = M / P.Y := by
  rcases (P.isEq_iff hM hMs p i).1 h with ⟨-, hp, -⟩ | ⟨hle, -⟩
  · exact hp
  · linarith

/-- **With constant money, a trap iff `β ≥ 1`.** -/
theorem trap_const_money {M : ℝ} (hM : 0 < M) : (∃ p, P.IsEq M M p 0) ↔ 1 ≤ P.β := by
  have hβ := P.hβ
  constructor
  · rintro ⟨p, hp⟩
    rcases (P.isEq_iff hM hM p 0).1 hp with ⟨hlt, -, h1⟩ | ⟨hle, -⟩
    · rw [add_zero, eq_div_iff (by positivity)] at h1
      rw [lt_div_iff₀ hβ] at hlt; nlinarith
    · rw [div_le_iff₀ hβ] at hle; nlinarith
  · intro h1
    exact ⟨M / (P.β * P.Y), (P.isEq_iff hM hM _ _).2
      (Or.inr ⟨by rw [div_le_iff₀ hβ]; nlinarith, rfl, rfl⟩)⟩

/-- An equilibrium exists for all positive `M`, `M*`. -/
theorem exists_eq {M Ms : ℝ} (hM : 0 < M) (hMs : 0 < Ms) : ∃ p i, P.IsEq M Ms p i := by
  by_cases h : M < Ms / P.β
  · exact ⟨M / P.Y, Ms / (P.β * M) - 1, (P.isEq_iff hM hMs _ _).2 (Or.inl ⟨h, rfl, by ring⟩)⟩
  · exact ⟨Ms / (P.β * P.Y), 0, (P.isEq_iff hM hMs _ _).2 (Or.inr ⟨not_lt.1 h, rfl, rfl⟩)⟩

end Params
end KrugmanTrap
end Econ

end
