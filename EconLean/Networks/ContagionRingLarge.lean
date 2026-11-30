/-
# The ring under a large shock: ring and complete are equally fragile

Reference. D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi (2015), "Systemic
Risk and Stability in Financial Networks", *AER* 105(2) (AOT). For small
shocks the complete network is the most resilient and the ring the most
fragile; for large shocks the complete network loses its advantage, and the
complete and ring networks are both among the least stable (cited
descriptively; result numbers not checked).

Same model as `Contagion.lean` and `ContagionLarge.lean`: `n + 2` banks,
each owing `y`, buffer `c₀ > 0`, bank `0` hit by a shock `ε`.

**Results.**
* `ring_large_unique`: in the ring, if `ε > (n + 2) c₀` and `(n + 1) c₀ < y`,
  the clearing vector is **unique**: bank `k` pays `k c₀` (bank `0` pays
  nothing, and each later bank passes on only its own buffer plus what it
  received).
* `ring_large_all_default`: hence every bank defaults.
* `large_shock_equalizes`: with `m ≥ 3` banks and `(m − 1) c₀ < y`, a
  moderate shock `2 c₀ < ε ≤ m c₀` separates the two networks (one default in
  the complete network at its greatest clearing vector, at least two in the
  ring), while after any shock `ε' > m c₀` clearing vectors of both networks
  exist and every clearing vector of *either* network has every bank in
  default.

Fragility is measured here by the number of defaults only (not AOT's
surplus-based resilience measure). Networks that are weakly connected
(AOT's δ-connected networks), which do
better for large shocks, are not formalized.
-/
module

public import EconLean.Networks.ContagionLarge

@[expose] public section

namespace Econ

namespace Contagion

open Finset

/-- Payments in the ring after a large shock: bank `k` pays `k c₀`. -/
noncomputable def ringLargeVec (n : ℕ) (c₀ : ℝ) : Fin (n + 2) → ℝ :=
  fun k => (k : ℕ) * c₀

theorem sum_comp_sub_one {n : ℕ} (x : Fin (n + 2) → ℝ) :
    ∑ i, x (i - 1) = ∑ i, x i :=
  (Equiv.subRight (1 : Fin (n + 2))).sum_comp x

/-- **Large shock, ring: the clearing vector is unique** and bank `k` pays
`k c₀`. -/
theorem ring_large_unique {n : ℕ} {y c₀ ε : ℝ} (hc : 0 < c₀) (hy : (n + 1) * c₀ < y)
    (hε : (n + 2) * c₀ < ε) (x : Fin (n + 2) → ℝ) :
    IsClearing (ring n y) (shocked c₀ ε) x ↔ x = ringLargeVec n c₀ := by
  have hy0 : 0 < y := lt_trans (by positivity) hy
  have hlast : ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) = n + 1 := rfl
  have hm1 : ((0 : Fin (n + 2)) - 1) = Fin.last (n + 1) :=
    Fin.ext (by rw [Fin.coe_sub_one]; simp)
  constructor
  · intro hx
    have hxk : ∀ k, x k = min y (max 0 (shocked c₀ ε k + x (k - 1))) := fun k => by
      conv_lhs => rw [← hx]
      unfold Φ; rw [ring_pbar, ring_inflow n hy0.ne']
    have hx0 : ∀ k, 0 ≤ x k := fun k => by
      rw [hxk k]; exact le_min hy0.le (le_max_left _ _)
    -- bank 0 pays nothing
    have hz : x 0 = 0 := by
      by_contra hne
      have hpos0 : 0 < c₀ - ε + x (0 - 1) := by
        by_contra hle
        push Not at hle
        apply hne
        rw [hxk 0]
        simp only [shocked, ite_true]
        rw [max_eq_left hle, min_eq_right hy0.le]
      have hle : ∀ k, x k ≤ shocked c₀ ε k + x (k - 1) := by
        intro k
        have hposk : 0 ≤ shocked c₀ ε k + x (k - 1) := by
          by_cases hk : k = 0
          · subst hk; simp only [shocked, ite_true]; linarith
          · simp only [shocked, hk, ite_false]; linarith [hx0 (k - 1)]
        exact (le_of_eq (hxk k)).trans ((min_le_right _ _).trans (le_of_eq (max_eq_right hposk)))
      have hsum := sum_le_sum fun k (_ : k ∈ univ) => hle k
      rw [sum_add_distrib, sum_shocked, sum_comp_sub_one] at hsum
      linarith
    -- induction along the ring
    have hind : ∀ m (hm : m < n + 2), x ⟨m, hm⟩ = m * c₀ := by
      intro m
      induction m with
      | zero => intro hm; simpa using hz
      | succ m ih =>
        intro hm
        have hkne : (⟨m + 1, hm⟩ : Fin (n + 2)) ≠ 0 := fun h => by
          have := congrArg Fin.val h; simp at this
        have hprev : (⟨m + 1, hm⟩ : Fin (n + 2)) - 1 = ⟨m, by omega⟩ :=
          Fin.ext (by rw [fin_val_sub_one hkne]; rfl)
        have h1 := hxk ⟨m + 1, hm⟩
        simp only [shocked, hkne, ite_false, hprev] at h1
        rw [h1, ih (by omega)]
        have hle : ((m + 1 : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : m + 1 ≤ n + 1)
        have : ((m + 1 : ℕ) : ℝ) * c₀ < y :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle hc.le) hy
        push_cast at this ⊢
        rw [max_eq_right (by positivity), min_eq_right (by linarith)]
        ring
    funext k
    exact hind k k.2
  · rintro rfl
    funext k
    unfold Φ
    rw [ring_pbar, ring_inflow n hy0.ne']
    by_cases hk : k = 0
    · subst hk
      simp only [shocked, ite_true, ringLargeVec, hm1, hlast, Fin.val_zero, Nat.cast_zero,
        zero_mul]
      push_cast
      rw [max_eq_left (by linarith), min_eq_right hy0.le]
    · simp only [shocked, hk, ite_false, ringLargeVec]
      rw [fin_val_sub_one hk]
      obtain ⟨m, hm⟩ : ∃ m, (k : ℕ) = m + 1 :=
        ⟨(k : ℕ) - 1, by have := Nat.one_le_iff_ne_zero.2 (fun h => hk (Fin.ext h)); omega⟩
      rw [hm, Nat.add_sub_cancel]
      have hle : ((m + 1 : ℕ) : ℝ) ≤ n + 1 := by
        have := k.2; exact_mod_cast (by omega : m + 1 ≤ n + 1)
      have : ((m + 1 : ℕ) : ℝ) * c₀ < y :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle hc.le) hy
      push_cast at this ⊢
      rw [max_eq_right (by positivity), min_eq_right (by linarith)]
      ring

/-- **Large shock: every bank defaults** in the ring. -/
theorem ring_large_all_default {n : ℕ} {y c₀ : ℝ} (hc : 0 < c₀) (hy : (n + 1) * c₀ < y)
    (k : Fin (n + 2)) : ringLargeVec n c₀ k < pbar (ring n y) k := by
  rw [ring_pbar]
  unfold ringLargeVec
  have hle : ((k : ℕ) : ℝ) ≤ n + 1 := by have := k.2; exact_mod_cast (by omega : (k : ℕ) ≤ n + 1)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle hc.le) hy

/-- **Large shocks equalize the ring and the complete network** (AOT). With
`(n + 1) c₀ < y` and `n + 3 ≥ 3` banks: a moderate shock `2 c₀ < ε ≤ (n + 3) c₀`
leaves one default in the complete network but at least two (banks `0` and `1`)
in the ring, at the greatest clearing vectors (the conclusion of
`ring_more_fragile`), while after a shock `ε' > (n + 3) c₀` both networks have
clearing vectors, and every clearing vector of either network has all banks in
default. -/
theorem large_shock_equalizes {n : ℕ} {y c₀ ε ε' : ℝ} (hc : 0 < c₀)
    (hy : ((n + 1 : ℕ) + 1 : ℝ) * c₀ < y) (hε1 : 2 * c₀ < ε)
    (hε2 : ε ≤ ((n + 1 : ℕ) + 2 : ℝ) * c₀) (hε' : ((n + 1 : ℕ) + 2 : ℝ) * c₀ < ε') :
    -- moderate shock: the networks differ (greatest clearing vectors)
    ((IsClearing (complete (n + 1) y) (shocked c₀ ε) (completeVec (n + 1) y (min y (ε - c₀))) ∧
      ∀ x, IsClearing (complete (n + 1) y) (shocked c₀ ε) x →
        x ≤ completeVec (n + 1) y (min y (ε - c₀))) ∧
    (IsClearing (ring (n + 1) y) (shocked c₀ ε) (ringVec (n + 1) y c₀ (min y (ε - c₀))) ∧
      ∀ x, IsClearing (ring (n + 1) y) (shocked c₀ ε) x →
        x ≤ ringVec (n + 1) y c₀ (min y (ε - c₀))) ∧
    (∀ k : Fin (n + 3),
        completeVec (n + 1) y (min y (ε - c₀)) k < pbar (complete (n + 1) y) k ↔ k = 0) ∧
      ringVec (n + 1) y c₀ (min y (ε - c₀)) 0 < pbar (ring (n + 1) y) 0 ∧
      ringVec (n + 1) y c₀ (min y (ε - c₀)) 1 < pbar (ring (n + 1) y) 1) ∧
    -- large shock: both systemic
      IsClearing (complete (n + 1) y) (shocked c₀ ε') (largeVec (n + 1) c₀) ∧
      IsClearing (ring (n + 1) y) (shocked c₀ ε') (ringLargeVec (n + 1) c₀) ∧
      (∀ x, IsClearing (complete (n + 1) y) (shocked c₀ ε') x →
        ∀ k, x k < pbar (complete (n + 1) y) k) ∧
      (∀ x, IsClearing (ring (n + 1) y) (shocked c₀ ε') x →
        ∀ k, x k < pbar (ring (n + 1) y) k) := by
  have hy0 : 0 < y := lt_trans (by positivity) hy
  have hmin : min y (ε - c₀) = ε - c₀ := min_eq_right (by push_cast at hy hε2; linarith)
  have hs : min y (ε - c₀) ≤ ((n + 1 : ℕ) + 1 : ℝ) * c₀ := by
    rw [hmin]; push_cast at hε2 ⊢; linarith
  have hbig : c₀ < min y (ε - c₀) := by rw [hmin]; linarith
  have hε0 : c₀ ≤ ε := by linarith
  refine ⟨ring_more_fragile hy0 hc hε0 (by push_cast at hs ⊢; linarith) hbig,
    (complete_large_unique hc hy hε' _).2 rfl,
    (ring_large_unique hc hy hε' _).2 rfl, fun x hx k => ?_, fun x hx k => ?_⟩
  · rw [(complete_large_unique hc hy hε' x).1 hx]
    exact complete_large_all_default hc hy k
  · rw [(ring_large_unique hc hy hε' x).1 hx]
    exact ring_large_all_default hc hy k

end Contagion

end Econ
