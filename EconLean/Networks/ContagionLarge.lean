/-
# The complete network under a large shock: a phase transition

Reference. D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi (2015), "Systemic
Risk and Stability in Financial Networks", *AER* 105(2) (AOT): dense
interconnections are a shock absorber for small shocks but a shock
propagator for large ones (a "phase transition"; cited descriptively, result
numbers not checked).

Same model as `Contagion.lean` (senior outside liabilities netted into the
buffer, pro-rata interbank payments, limited liability, no liquidation costs):
`n + 2` banks, each owing `y` in total, buffer `c₀ > 0`, bank `0` hit by a
shock `ε`.

**Results.**
* `complete_large_unique`: in the complete network, if the shock is large,
  `ε > (n + 2) c₀` (more than the whole system's buffer), and interbank debts
  are large, `(n + 1) c₀ < y`, the clearing vector is **unique**: bank `0` pays
  nothing and every other bank pays `(n + 1) c₀ < y`.
* `complete_large_all_default`: hence **every** bank defaults.
* `complete_phase_transition`: in the same complete network (`(n + 1) c₀ < y`),
  a shock with `c₀ < ε ≤ (n + 2) c₀` leaves only bank `0` in default
  (greatest clearing vector, from `Contagion.lean`), while after any shock
  `ε' > (n + 2) c₀` the (unique, existing) clearing vector has every bank in
  default. So, within the complete network, the outcome jumps
  discontinuously from one default to systemic default at `ε = (n + 2) c₀`:
  total interbank payments fall from `(n + 2) y − (n + 1) c₀` to
  `(n + 1)² c₀` even without liquidation costs. (At `ε = (n + 2) c₀` exactly,
  the clearing vector is not unique.)

No cross-network comparison for large shocks is formalized: AOT's statements
that for large shocks the complete and ring networks are the least stable and
weakly connected networks do better, and their results over all regular
networks, are not covered.
-/
module

public import EconLean.Networks.Contagion

@[expose] public section

namespace Econ

namespace Contagion

open Finset

/-- Payments after a large shock: bank `0` pays nothing, the others pay
`(n + 1) c₀`. -/
noncomputable def largeVec (n : ℕ) (c₀ : ℝ) : Fin (n + 2) → ℝ :=
  fun i => if i = 0 then 0 else (n + 1) * c₀

theorem sum_largeVec (n : ℕ) (c₀ : ℝ) : ∑ j, largeVec n c₀ j = (n + 1) * ((n + 1) * c₀) := by
  rw [Fin.sum_univ_succ]
  simp only [largeVec, Fin.succ_ne_zero, ite_false, ite_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

theorem sum_shocked (n : ℕ) (c₀ ε : ℝ) :
    ∑ j, (shocked c₀ ε : Fin (n + 2) → ℝ) j = (n + 2) * c₀ - ε := by
  rw [Fin.sum_univ_succ]
  simp only [shocked, Fin.succ_ne_zero, ite_false, ite_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- **Large shock, complete network: the clearing vector is unique** and equals
`largeVec`: bank `0` pays nothing, all others pay `(n + 1) c₀`. -/
theorem complete_large_unique {n : ℕ} {y c₀ ε : ℝ} (hc : 0 < c₀) (hy : (n + 1) * c₀ < y)
    (hε : (n + 2) * c₀ < ε) (x : Fin (n + 2) → ℝ) :
    IsClearing (complete n y) (shocked c₀ ε) x ↔ x = largeVec n c₀ := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hy0 : 0 < y := lt_trans (by positivity) hy
  constructor
  · intro hx
    have hxk : ∀ k, x k = min y (max 0 (shocked c₀ ε k + ((∑ j, x j) - x k) / (n + 1))) :=
      fun k => by
        conv_lhs => rw [← hx]
        unfold Φ; rw [complete_pbar, complete_inflow n hy0.ne']
    have hx0 : ∀ k, 0 ≤ x k := fun k => by
      rw [hxk k]; exact le_min hy0.le (le_max_left _ _)
    have hxy : ∀ k, x k ≤ y := fun k => by rw [hxk k]; exact min_le_left _ _
    set S := ∑ j, x j with hS
    have hSk : ∀ k, x k ≤ S := fun k =>
      single_le_sum (f := x) (fun j _ => hx0 j) (mem_univ k)
    -- bank 0 pays nothing
    have hz : x 0 = 0 := by
      by_contra hne
      have hpos0 : 0 < c₀ - ε + (S - x 0) / (n + 1) := by
        by_contra hle
        push Not at hle
        apply hne
        rw [hxk 0]
        simp only [shocked, ite_true]
        rw [max_eq_left hle, min_eq_right hy0.le]
      have hle : ∀ k, x k ≤ shocked c₀ ε k + (S - x k) / (n + 1) := by
        intro k
        have hposk : 0 ≤ shocked c₀ ε k + (S - x k) / (n + 1) := by
          by_cases hk : k = 0
          · subst hk; simp only [shocked, ite_true]; linarith
          · simp only [shocked, hk, ite_false]
            have : 0 ≤ (S - x k) / (n + 1) := div_nonneg (by linarith [hSk k]) hn.le
            linarith
        exact (le_of_eq (hxk k)).trans ((min_le_right _ _).trans (le_of_eq (max_eq_right hposk)))
      have hsum := sum_le_sum fun k (_ : k ∈ univ) => hle k
      rw [sum_add_distrib, sum_shocked, ← sum_div, sum_sub_distrib, ← hS, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum
      push_cast at hsum
      have : ((n + 2) * S - S) / (n + 1) = S := by field_simp; ring
      linarith
    -- the others: bounds via the largest and smallest payment
    have hSsucc : S = ∑ j : Fin (n + 1), x j.succ := by
      rw [hS, Fin.sum_univ_succ, hz, zero_add]
    have hupper : ∀ j : Fin (n + 1), x j.succ ≤ (n + 1) * c₀ := by
      obtain ⟨jM, -, hjM⟩ := exists_max_image univ (fun j : Fin (n + 1) => x j.succ)
        univ_nonempty
      have hSM : S ≤ (n + 1) * x jM.succ := by
        rw [hSsucc]
        have := sum_le_sum fun j (_ : j ∈ univ) => hjM j (mem_univ j)
        simpa [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using this
      have hM : x jM.succ ≤ c₀ + (S - x jM.succ) / (n + 1) := by
        have h := hxk jM.succ
        simp only [shocked, Fin.succ_ne_zero, ite_false] at h
        refine (le_of_eq h).trans ((min_le_right _ _).trans (max_le (by
          have : 0 ≤ (S - x jM.succ) / (n + 1) := div_nonneg (by linarith [hSk jM.succ]) hn.le
          linarith) le_rfl))
      have : x jM.succ ≤ (n + 1) * c₀ := by
        have h2 : (S - x jM.succ) / (n + 1) ≤ n * x jM.succ / (n + 1) :=
          div_le_div_of_nonneg_right (by linarith) hn.le
        have h3 : x jM.succ - n * x jM.succ / (n + 1) = x jM.succ / (n + 1) := by
          field_simp; ring
        have h4 : x jM.succ / (n + 1) ≤ c₀ := by linarith
        rwa [div_le_iff₀ hn, mul_comm] at h4
      exact fun j => (hjM j (mem_univ j)).trans this
    have hlower : ∀ j : Fin (n + 1), (n + 1) * c₀ ≤ x j.succ := by
      obtain ⟨jm, -, hjm⟩ := exists_min_image univ (fun j : Fin (n + 1) => x j.succ)
        univ_nonempty
      have hSm : (n + 1) * x jm.succ ≤ S := by
        rw [hSsucc]
        have := sum_le_sum fun j (_ : j ∈ univ) => hjm j (mem_univ j)
        simpa [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using this
      have hlt : x jm.succ < y := lt_of_le_of_lt (hupper jm) hy
      have hm : c₀ + (S - x jm.succ) / (n + 1) ≤ x jm.succ := by
        have h := hxk jm.succ
        simp only [shocked, Fin.succ_ne_zero, ite_false] at h
        rcases min_choice y (max 0 (c₀ + (S - x jm.succ) / (n + 1))) with h' | h'
        · exact absurd (h.trans h') hlt.ne
        · exact (le_max_right _ _).trans (le_of_eq (h.trans h').symm)
      have h2 : n * x jm.succ / (n + 1) ≤ (S - x jm.succ) / (n + 1) :=
        div_le_div_of_nonneg_right (by linarith) hn.le
      have h3 : x jm.succ - n * x jm.succ / (n + 1) = x jm.succ / (n + 1) := by
        field_simp; ring
      have h4 : c₀ ≤ x jm.succ / (n + 1) := by linarith
      rw [le_div_iff₀ hn, mul_comm] at h4
      exact fun j => h4.trans (hjm j (mem_univ j))
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [largeVec, hz]
    · simp only [largeVec, Fin.succ_ne_zero, ite_false]
      exact le_antisymm (hupper j) (hlower j)
  · rintro rfl
    funext k
    unfold Φ
    rw [complete_pbar, complete_inflow n hy0.ne', sum_largeVec]
    by_cases hk : k = 0
    · subst hk
      simp only [shocked, largeVec, ite_true, sub_zero]
      have : (n + 1) * ((n + 1) * c₀) / (n + 1) = (n + 1) * c₀ := by field_simp
      rw [this, max_eq_left (by linarith), min_eq_right hy0.le]
    · simp only [shocked, largeVec, hk, ite_false]
      have : ((n + 1) * ((n + 1) * c₀) - (n + 1) * c₀) / (n + 1) = n * c₀ := by
        field_simp; ring
      rw [this, max_eq_right (by positivity), min_eq_right (by linarith)]
      ring

/-- **Large shock: every bank defaults** in the complete network. -/
theorem complete_large_all_default {n : ℕ} {y c₀ : ℝ} (hc : 0 < c₀) (hy : (n + 1) * c₀ < y)
    (k : Fin (n + 2)) : largeVec n c₀ k < pbar (complete n y) k := by
  rw [complete_pbar]
  by_cases hk : k = 0
  · simp only [largeVec, hk, ite_true]; linarith [mul_pos (by positivity : (0 : ℝ) < n + 1) hc]
  · simp only [largeVec, hk, ite_false]; exact hy

/-- **Phase transition in the complete network** (AOT). With `(n + 1) c₀ < y`:
a moderate shock `c₀ < ε ≤ (n + 2) c₀` leaves only bank `0` in default at the
greatest clearing vector, while after a large shock `ε' > (n + 2) c₀` the vector
`largeVec` clears and every clearing vector has all banks in default. -/
theorem complete_phase_transition {n : ℕ} {y c₀ ε ε' : ℝ} (hc : 0 < c₀)
    (hy : (n + 1) * c₀ < y) (hε1 : c₀ < ε) (hε2 : ε ≤ (n + 2) * c₀)
    (hε' : (n + 2) * c₀ < ε') :
    (∀ x, IsClearing (complete n y) (shocked c₀ ε) x →
        x ≤ completeVec n y (min y (ε - c₀))) ∧
      IsClearing (complete n y) (shocked c₀ ε) (completeVec n y (min y (ε - c₀))) ∧
      (∀ k, completeVec n y (min y (ε - c₀)) k < pbar (complete n y) k ↔ k = 0) ∧
      IsClearing (complete n y) (shocked c₀ ε') (largeVec n c₀) ∧
      ∀ x, IsClearing (complete n y) (shocked c₀ ε') x → ∀ k, x k < pbar (complete n y) k := by
  have hy0 : 0 < y := lt_trans (by positivity) hy
  have hmin : min y (ε - c₀) = ε - c₀ := min_eq_right (by linarith)
  have hs : min y (ε - c₀) ≤ (n + 1) * c₀ := by rw [hmin]; linarith
  obtain ⟨hcl, hgr⟩ := complete_greatest hy0 hε1.le hs
  refine ⟨hgr, hcl, fun k => (complete_default_iff k).trans
    (and_iff_left (by rw [hmin]; linarith)),
    (complete_large_unique hc hy hε' _).2 rfl, fun x hx k => ?_⟩
  rw [(complete_large_unique hc hy hε' x).1 hx]
  exact complete_large_all_default hc hy k

end Contagion

end Econ
