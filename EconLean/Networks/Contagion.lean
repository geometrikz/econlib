/-
# Ring versus complete interbank networks under a single shock

Reference. D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi (2015), "Systemic
Risk and Stability in Financial Networks", *AER* 105(2) (AOT), catalog A11.4.
AOT show that for small shocks the complete network is the most resilient
regular network and the ring the most fragile (cited descriptively; result
numbers not checked). This file proves the two extreme cases of that
comparison exactly.

**Setting (AOT without liquidation costs).** Banks `Fin (n + 2)` (at least
two). Bank `i` owes `L i j ≥ 0` to bank `j`, total `pbar i = Σⱼ L i j`, shared
pro rata (`rel j i = L j i / pbar j`). Its *buffer* `c i` is its external
assets net of senior outside liabilities, so it may be negative. Payments
`x` clear when
`x i = min (pbar i) (max 0 (c i + Σⱼ rel j i * x j))`
(senior creditors first, then interbank creditors pro rata, limited
liability). Bank `i` *defaults* when `x i < pbar i`.

Every bank owes `y > 0` in total. Bank `0` is hit by a shock `ε`: its buffer
is `c₀ − ε`, every other bank's is `c₀ > 0`. With `ε ≥ c₀` bank `0` cannot pay
`s₀ = min y (ε − c₀)` of its interbank debt.
* **Complete network** (`complete`): each bank owes `y/(n+1)` to each other
  bank. If `s₀ ≤ (n+1)c₀` (the shortfall spread evenly is absorbed),
  `completeVec` (bank 0 pays `y − s₀`, all others pay `y`) is the greatest
  clearing vector (`complete_greatest`), and in it bank `k` defaults iff
  `k = 0` and `s₀ > 0` (`complete_default_iff`).
* **Ring** (`ring`): bank `k` owes `y` to bank `k + 1` (mod `n + 2`). If
  `s₀ ≤ (n+1)c₀`, `ringVec` (bank `k` pays `y − max 0 (s₀ − k c₀)`) is the
  greatest clearing vector (`ring_greatest`), and bank `k` defaults iff
  `k c₀ < s₀` (`ring_default_iff`): the shortfall travels down the ring, each
  bank absorbing `c₀` (so `⌈s₀/c₀⌉` banks default; the count itself is not
  stated formally).
* `ring_more_fragile`: with `m ≥ 3` banks, if `c₀ < s₀ ≤ (m − 1)c₀`, only
  bank 0 defaults in the complete network, while banks 0 and 1 both default
  in the ring (in the greatest clearing vectors).

We select the **greatest** clearing vector (the creditor-best one); AOT work
under conditions that make the clearing vector unique, and uniqueness is not
formalized here. AOT's general results (optimality of the complete network
among all regular networks for small shocks, the phase transition for large
shocks, liquidation costs) are not formalized.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Econ

namespace Contagion

open Finset

variable {ι : Type*} [Fintype ι]

/-- Total interbank obligations of bank `i`. -/
def pbar (L : ι → ι → ℝ) (i : ι) : ℝ := ∑ j, L i j

/-- Fraction of bank `j`'s interbank payments received by bank `i`. -/
noncomputable def rel (L : ι → ι → ℝ) (j i : ι) : ℝ := L j i / pbar L j

/-- Interbank payments received by bank `i`. -/
noncomputable def inflow (L : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ := ∑ j, rel L j i * x j

/-- Clearing map with senior outside liabilities netted into the buffer `c`. -/
noncomputable def Φ (L : ι → ι → ℝ) (c : ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  min (pbar L i) (max 0 (c i + inflow L x i))

/-- A clearing payment vector. -/
def IsClearing (L : ι → ι → ℝ) (c : ι → ℝ) (x : ι → ℝ) : Prop := Φ L c x = x

/-- Buffers after a shock `ε` to bank `0`. -/
def shocked {n : ℕ} (c₀ ε : ℝ) : Fin (n + 2) → ℝ := fun i => if i = 0 then c₀ - ε else c₀

/-! ### The complete network -/

/-- Complete network: each bank owes `y/(n+1)` to each other bank. -/
noncomputable def complete (n : ℕ) (y : ℝ) : Fin (n + 2) → Fin (n + 2) → ℝ :=
  fun i j => if i = j then 0 else y / (n + 1)

/-- Candidate clearing vector for the complete network. -/
noncomputable def completeVec (n : ℕ) (y s₀ : ℝ) : Fin (n + 2) → ℝ :=
  fun i => if i = 0 then y - s₀ else y

theorem complete_pbar (n : ℕ) (y : ℝ) (i : Fin (n + 2)) : pbar (complete n y) i = y := by
  unfold pbar complete
  have h : ∀ j : Fin (n + 2), (if i = j then (0 : ℝ) else y / (n + 1)) =
      y / (n + 1) - if i = j then y / (n + 1) else 0 := fun j => by split_ifs <;> ring
  simp only [h, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq, mem_univ, ite_true]
  push_cast
  field_simp
  ring

theorem complete_inflow (n : ℕ) {y : ℝ} (hy : y ≠ 0) (x : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    inflow (complete n y) x i = ((∑ j, x j) - x i) / (n + 1) := by
  unfold inflow rel
  simp only [complete_pbar]
  have h : ∀ j : Fin (n + 2), (if j = i then (0 : ℝ) else y / (n + 1)) / y * x j =
      x j / (n + 1) - if j = i then x j / (n + 1) else 0 := fun j => by
    split_ifs <;> field_simp <;> ring
  simp only [complete, h, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, ← Finset.sum_div]
  ring

theorem sum_completeVec (n : ℕ) (y s₀ : ℝ) :
    ∑ j, completeVec n y s₀ j = (n + 2) * y - s₀ := by
  rw [Fin.sum_univ_succ]
  simp only [completeVec, Fin.succ_ne_zero, ite_false, ite_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- **Complete network: the shock is absorbed.** If the shortfall `s₀` of bank
`0` is at most `(n+1)c₀`, the vector in which bank `0` pays `y − s₀` and all
other banks pay in full is the greatest clearing vector. -/
theorem complete_greatest {n : ℕ} {y c₀ ε : ℝ} (hy : 0 < y) (hε : c₀ ≤ ε)
    (hs : min y (ε - c₀) ≤ (n + 1) * c₀) :
    IsClearing (complete n y) (shocked c₀ ε) (completeVec n y (min y (ε - c₀))) ∧
      ∀ x, IsClearing (complete n y) (shocked c₀ ε) x →
        x ≤ completeVec n y (min y (ε - c₀)) := by
  set s₀ := min y (ε - c₀) with hs₀
  have hs0 : 0 ≤ s₀ := le_min hy.le (by linarith)
  have hsy : s₀ ≤ y := min_le_left _ _
  have hn : (0 : ℝ) < n + 1 := by positivity
  constructor
  · funext i
    unfold Φ
    rw [complete_pbar, complete_inflow n hy.ne', sum_completeVec]
    by_cases hi : i = 0
    · subst hi
      simp only [shocked, completeVec, ite_true]
      have : ((n + 2) * y - s₀ - (y - s₀)) / (n + 1) = y := by field_simp; ring
      rw [this]
      have hmax : max 0 (c₀ - ε + y) = y - s₀ := by
        rcases le_total y (ε - c₀) with h | h
        · rw [show s₀ = y from min_eq_left h, max_eq_left (by linarith)]; ring
        · rw [show s₀ = ε - c₀ from min_eq_right h, max_eq_right (by linarith)]; ring
      rw [hmax, min_eq_right (by linarith)]
    · simp only [shocked, completeVec, hi, ite_false]
      have : ((n + 2) * y - s₀ - y) / (n + 1) = y - s₀ / (n + 1) := by field_simp; ring
      rw [this]
      have hle : s₀ / (n + 1) ≤ c₀ := by rw [div_le_iff₀ hn]; linarith
      rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  · intro x hx i
    have hxle : ∀ j, x j ≤ y := fun j => by
      rw [← hx]; unfold Φ; rw [complete_pbar]; exact min_le_left _ _
    by_cases hi : i = 0
    · subst hi
      have hin : inflow (complete n y) x 0 ≤ y := by
        rw [complete_inflow n hy.ne', Fin.sum_univ_succ, div_le_iff₀ hn]
        have : ∑ j : Fin (n + 1), x j.succ ≤ ∑ _j : Fin (n + 1), y :=
          sum_le_sum fun j _ => hxle _
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
        push_cast at this
        linarith
      have h0 := congrFun hx 0
      unfold Φ at h0
      simp only [shocked, ite_true] at h0
      simp only [completeVec, ite_true]
      rw [← h0]
      refine (min_le_right _ _).trans (max_le (by linarith) ?_)
      have : c₀ - ε + inflow (complete n y) x 0 ≤ y - (ε - c₀) := by linarith
      exact this.trans (by linarith [min_le_right y (ε - c₀)])
    · simp only [completeVec, hi, ite_false]; exact hxle i

/-- In the candidate vector of the complete network, bank `k` defaults iff
`k = 0` and `s₀ > 0`. (Meaningful together with `complete_greatest`, which shows
the candidate is the greatest clearing vector.) -/
theorem complete_default_iff {n : ℕ} {y s₀ : ℝ} (k : Fin (n + 2)) :
    completeVec n y s₀ k < pbar (complete n y) k ↔ k = 0 ∧ 0 < s₀ := by
  rw [complete_pbar]
  by_cases hk : k = 0
  · simp [completeVec, hk]
  · simp [completeVec, hk]

/-! ### The ring -/

/-- Ring network: bank `k` owes `y` to bank `k + 1` (mod `n + 2`). -/
noncomputable def ring (n : ℕ) (y : ℝ) : Fin (n + 2) → Fin (n + 2) → ℝ :=
  fun i j => if j = i + 1 then y else 0

/-- Remaining shortfall when it reaches bank `k`. -/
noncomputable def ringShort (c₀ s₀ : ℝ) (k : ℕ) : ℝ := max 0 (s₀ - k * c₀)

/-- Candidate clearing vector for the ring. -/
noncomputable def ringVec (n : ℕ) (y c₀ s₀ : ℝ) : Fin (n + 2) → ℝ :=
  fun k => y - ringShort c₀ s₀ k

theorem ring_pbar (n : ℕ) (y : ℝ) (i : Fin (n + 2)) : pbar (ring n y) i = y := by
  simp [pbar, ring]

theorem ring_inflow (n : ℕ) {y : ℝ} (hy : y ≠ 0) (x : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    inflow (ring n y) x i = x (i - 1) := by
  unfold inflow rel
  simp only [ring_pbar, ring]
  have h : ∀ j : Fin (n + 2), (if i = j + 1 then y else 0) / y * x j =
      if j = i - 1 then x j else 0 := fun j => by
    have hiff : (i = j + 1) ↔ (j = i - 1) := by rw [eq_sub_iff_add_eq, eq_comm]
    split_ifs with h2 h3 h3
    · rw [div_self hy, one_mul]
    · exact absurd (hiff.1 h2) h3
    · exact absurd (hiff.2 h3) h2
    · rw [zero_div, zero_mul]
  simp only [h, sum_ite_eq', mem_univ, ite_true]

theorem ringShort_succ {c₀ s₀ : ℝ} (hc : 0 ≤ c₀) (k : ℕ) :
    ringShort c₀ s₀ (k + 1) = max 0 (ringShort c₀ s₀ k - c₀) := by
  unfold ringShort
  push_cast
  rcases le_total 0 (s₀ - k * c₀) with h | h
  · rw [max_eq_right h]; congr 1; ring
  · rw [max_eq_left h, max_eq_left (by linarith), max_eq_left (by nlinarith)]

theorem ringShort_le {c₀ s₀ y : ℝ} (hc : 0 ≤ c₀) (hsy : s₀ ≤ y) (hy : 0 ≤ y) (k : ℕ) :
    ringShort c₀ s₀ k ≤ y :=
  max_le hy (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])

/-- Paying through one ring step. -/
theorem ring_step {y c₀ s : ℝ} (hc : 0 < c₀) (hsy : s ≤ y) :
    min y (max 0 (c₀ + (y - s))) = y - max 0 (s - c₀) := by
  rcases le_total s c₀ with h | h
  · rw [max_eq_left (by linarith : s - c₀ ≤ 0), max_eq_right (by linarith),
      min_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith : 0 ≤ s - c₀), max_eq_right (by linarith),
      min_eq_right (by linarith)]; ring

theorem fin_val_sub_one {n : ℕ} {k : Fin (n + 2)} (hk : k ≠ 0) :
    ((k - 1 : Fin (n + 2)) : ℕ) = (k : ℕ) - 1 := by
  rw [Fin.coe_sub_one]; simp [hk]

/-- **Ring: the shortfall travels.** If `s₀ ≤ (n+1)c₀`, the vector in which bank
`k` pays `y − max 0 (s₀ − k c₀)` is the greatest clearing vector. -/
theorem ring_greatest {n : ℕ} {y c₀ ε : ℝ} (hy : 0 < y) (hc : 0 < c₀) (hε : c₀ ≤ ε)
    (hs : min y (ε - c₀) ≤ (n + 1) * c₀) :
    IsClearing (ring n y) (shocked c₀ ε) (ringVec n y c₀ (min y (ε - c₀))) ∧
      ∀ x, IsClearing (ring n y) (shocked c₀ ε) x → x ≤ ringVec n y c₀ (min y (ε - c₀)) := by
  set s₀ := min y (ε - c₀) with hs₀
  have hs0 : 0 ≤ s₀ := le_min hy.le (by linarith)
  have hsy : s₀ ≤ y := min_le_left _ _
  have hlast : ringShort c₀ s₀ (n + 1) = 0 := by
    unfold ringShort; push_cast; exact max_eq_left (by linarith)
  have hlastv : ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) = n + 1 := rfl
  have hm1 : ((0 : Fin (n + 2)) - 1) = Fin.last (n + 1) := Fin.ext (by rw [Fin.coe_sub_one]; simp)
  have hshort0 : y - s₀ = max 0 (c₀ - ε + y) := by
    rcases le_total y (ε - c₀) with h | h
    · rw [show s₀ = y from min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [show s₀ = ε - c₀ from min_eq_right h, max_eq_right (by linarith)]; ring
  constructor
  · funext k
    unfold Φ
    rw [ring_pbar, ring_inflow n hy.ne']
    by_cases hk : k = 0
    · subst hk
      simp only [shocked, ite_true, ringVec, hm1, hlastv, hlast, sub_zero]
      simp only [ringShort, Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero]
      rw [← hshort0, max_eq_right hs0, min_eq_right (by linarith)]
    · simp only [shocked, hk, ite_false, ringVec]
      rw [fin_val_sub_one hk]
      have hk1 : 1 ≤ (k : ℕ) := Nat.one_le_iff_ne_zero.2 (fun h => hk (Fin.ext h))
      obtain ⟨m, hm⟩ : ∃ m, (k : ℕ) = m + 1 := ⟨(k : ℕ) - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel, ringShort_succ hc.le]
      exact ring_step hc (ringShort_le hc.le hsy hy.le m)
  · intro x hx
    have hxk : ∀ k, x k = min y (max 0 (shocked c₀ ε k + x (k - 1))) := fun k => by
      conv_lhs => rw [← hx]
      unfold Φ; rw [ring_pbar, ring_inflow n hy.ne']
    have hxle : ∀ k, x k ≤ y := fun k => by rw [hxk k]; exact min_le_left _ _
    -- induction along the ring
    have hind : ∀ m (hm : m < n + 2), x ⟨m, hm⟩ ≤ y - ringShort c₀ s₀ m := by
      intro m
      induction m with
      | zero =>
        intro hm
        have h0 := hxk ⟨0, hm⟩
        have hz : (⟨0, hm⟩ : Fin (n + 2)) = 0 := rfl
        rw [hz] at h0 ⊢
        simp only [shocked, ite_true] at h0
        rw [h0]
        unfold ringShort
        simp only [Nat.cast_zero, zero_mul, sub_zero, max_eq_right hs0]
        refine (min_le_right _ _).trans ?_
        rw [hshort0]
        exact max_le_max le_rfl (by linarith [hxle (0 - 1)])
      | succ m ih =>
        intro hm
        have hkne : (⟨m + 1, hm⟩ : Fin (n + 2)) ≠ 0 := fun h => by
          have := congrArg Fin.val h; simp at this
        have hprev : (⟨m + 1, hm⟩ : Fin (n + 2)) - 1 = ⟨m, by omega⟩ :=
          Fin.ext (by rw [fin_val_sub_one hkne]; rfl)
        have h1 := hxk ⟨m + 1, hm⟩
        simp only [shocked, hkne, ite_false, hprev] at h1
        rw [h1, ringShort_succ hc.le, ← ring_step hc
          (ringShort_le hc.le hsy hy.le m)]
        exact min_le_min le_rfl (max_le_max le_rfl (by linarith [ih (by omega)]))
    intro k
    exact hind k k.2

/-- In the candidate vector of the ring, bank `k` defaults iff `k c₀ < s₀`.
(Meaningful together with `ring_greatest`.) -/
theorem ring_default_iff {n : ℕ} {y c₀ s₀ : ℝ} (k : Fin (n + 2)) :
    ringVec n y c₀ s₀ k < pbar (ring n y) k ↔ (k : ℝ) * c₀ < s₀ := by
  rw [ring_pbar]
  unfold ringVec ringShort
  constructor
  · intro h
    by_contra h'
    push Not at h'
    rw [max_eq_left (by linarith)] at h
    linarith
  · intro h
    rw [max_eq_right (by linarith)]
    linarith

/-- **The ring is more fragile than the complete network** (AOT, small shocks):
with `n + 3 ≥ 3` banks and `c₀ < s₀ ≤ (n+2)c₀`, in the greatest clearing
vectors (shown to clear) only bank `0` defaults in the complete network, while banks `0` and `1`
both default in the ring. -/
theorem ring_more_fragile {n : ℕ} {y c₀ ε : ℝ} (hy : 0 < y) (hc : 0 < c₀) (hε : c₀ ≤ ε)
    (hs : min y (ε - c₀) ≤ (n + 2) * c₀) (hbig : c₀ < min y (ε - c₀)) :
    -- `n + 3` banks
    (IsClearing (complete (n + 1) y) (shocked c₀ ε) (completeVec (n + 1) y (min y (ε - c₀))) ∧
      ∀ x, IsClearing (complete (n + 1) y) (shocked c₀ ε) x →
        x ≤ completeVec (n + 1) y (min y (ε - c₀))) ∧
    (IsClearing (ring (n + 1) y) (shocked c₀ ε) (ringVec (n + 1) y c₀ (min y (ε - c₀))) ∧
      ∀ x, IsClearing (ring (n + 1) y) (shocked c₀ ε) x →
        x ≤ ringVec (n + 1) y c₀ (min y (ε - c₀))) ∧
    (∀ k : Fin (n + 3),
        completeVec (n + 1) y (min y (ε - c₀)) k < pbar (complete (n + 1) y) k ↔ k = 0) ∧
      ringVec (n + 1) y c₀ (min y (ε - c₀)) 0 < pbar (ring (n + 1) y) 0 ∧
      ringVec (n + 1) y c₀ (min y (ε - c₀)) 1 < pbar (ring (n + 1) y) 1 := by
  have hs' : min y (ε - c₀) ≤ ((n + 1 : ℕ) + 1 : ℝ) * c₀ := by push_cast; linarith
  refine ⟨complete_greatest hy hε hs', ring_greatest hy hc hε hs',
    fun k => (complete_default_iff k).trans (and_iff_left (by linarith)), ?_, ?_⟩
  · rw [ring_default_iff]; simp only [Fin.val_zero, Nat.cast_zero, zero_mul]; linarith
  · rw [ring_default_iff]; simpa using hbig

end Contagion

end Econ
