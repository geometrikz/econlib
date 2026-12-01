/-
# Granovetter's threshold model of collective behavior

Reference. M. Granovetter (1978), "Threshold Models of Collective Behavior",
*American Journal of Sociology* 83(6) (cited descriptively; result numbers not checked).

**Setting.** A finite population `I`. Agent `i` joins (a riot, a fad, ...) once at least
`θ i` agents have already joined. Given that `r` agents have joined, the number who
are willing to join is `F θ r = #{i | θ i ≤ r}`. The process starts from nobody and
iterates `F θ`: `path θ 0 = 0`, `path θ (t + 1) = F θ (path θ t)`.

**Results.**
* `F_mono`: `F θ` is monotone; `path_mono`: the number of participants never falls.
* `path_le`: the path stays at or below every `m` with `F θ m ≤ m`.
* `equilibrium`: after `|I|` rounds the process has stopped at the *least* fixed point
  (least post-fixed point) of `F θ`: `F θ (path θ |I|) = path θ |I|`, and
  `path θ |I| ≤ m` whenever `F θ m ≤ m`.
* `uniform_all` and `uniform_perturb` (Granovetter's example): with thresholds
  `0, 1, ..., n - 1` everyone ends up joining; with `n ≥ 3` agents, raising the single
  threshold `1` to `2` leaves only one participant at the equilibrium of `equilibrium`
  (interpretation: nearly identical populations can give very different outcomes).
* Helpers: `F_le_card`, `path_succ` (the defining recursion), `path_mono_succ`,
  `path_const`, `exists_stop`, `F_uniform`, `path_uniform`, `F_perturbed_one`.

Thresholds are head-counts (Granovetter often uses percentages) and updating is
simultaneous; neither affects the equilibrium, the least fixed point of `F θ`.
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Econ

namespace Granovetter

open Finset

variable {I : Type*} [Fintype I]

/-- The number of agents willing to join once `r` agents have joined. -/
def F (θ : I → ℕ) (r : ℕ) : ℕ := (univ.filter fun i => θ i ≤ r).card

/-- The participation path starting from nobody. -/
def path (θ : I → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => F θ (path θ t)

theorem F_mono (θ : I → ℕ) : Monotone (F θ) := by
  intro a b hab
  exact card_le_card fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    omega

theorem F_le_card (θ : I → ℕ) (r : ℕ) : F θ r ≤ Fintype.card I :=
  card_filter_le _ _

theorem path_succ (θ : I → ℕ) (t : ℕ) : path θ (t + 1) = F θ (path θ t) := rfl

theorem path_mono_succ (θ : I → ℕ) (t : ℕ) : path θ t ≤ path θ (t + 1) := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih => exact F_mono θ ih

theorem path_mono (θ : I → ℕ) : Monotone (path θ) :=
  monotone_nat_of_le_succ (path_mono_succ θ)

theorem path_le (θ : I → ℕ) {m : ℕ} (hm : F θ m ≤ m) (t : ℕ) : path θ t ≤ m := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih => exact (F_mono θ ih).trans hm

theorem path_const (θ : I → ℕ) {t : ℕ} (h : path θ (t + 1) = path θ t) (k : ℕ) :
    path θ (t + k) = path θ t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, path_succ, ih, ← path_succ, h]

theorem exists_stop (θ : I → ℕ) : ∃ t ≤ Fintype.card I, path θ (t + 1) = path θ t := by
  by_contra hne
  push Not at hne
  have key : ∀ t ≤ Fintype.card I + 1, t ≤ path θ t := by
    intro t
    induction t with
    | zero => intro _; exact Nat.zero_le _
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := path_mono_succ θ t
      have h3 := hne t (by omega)
      omega
  have := key (Fintype.card I + 1) le_rfl
  have := F_le_card θ (path θ (Fintype.card I))
  rw [← path_succ] at this
  omega

/-- **Granovetter equilibrium.** After `|I|` rounds the process sits at the least
post-fixed point of `F θ`, which is a fixed point. -/
theorem equilibrium (θ : I → ℕ) :
    F θ (path θ (Fintype.card I)) = path θ (Fintype.card I) ∧
      ∀ m, F θ m ≤ m → path θ (Fintype.card I) ≤ m := by
  refine ⟨?_, fun m hm => path_le θ hm _⟩
  obtain ⟨t, ht, hstop⟩ := exists_stop θ
  have e1 := path_const θ hstop (Fintype.card I - t)
  have e2 := path_const θ hstop (Fintype.card I - t + 1)
  rw [Nat.add_sub_cancel' ht] at e1
  rw [← Nat.add_assoc, Nat.add_sub_cancel' ht] at e2
  rw [← path_succ, e1, e2]

/-- Thresholds `0, 1, ..., n - 1`. -/
def uniform (n : ℕ) (i : Fin n) : ℕ := i

/-- The same thresholds with the threshold `1` raised to `2`. -/
def perturbed (n : ℕ) (i : Fin n) : ℕ := if (i : ℕ) = 1 then 2 else i

theorem F_uniform {n r : ℕ} (hr : r < n) : F (uniform n) r = r + 1 := by
  unfold F uniform
  have : (univ.filter fun i : Fin n => (i : ℕ) ≤ r) = Iic ⟨r, hr⟩ := by
    ext i; simp [Fin.le_def]
  rw [this, Fin.card_Iic]

theorem path_uniform {n t : ℕ} (ht : t ≤ n) : path (uniform n) t = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [path_succ, ih (by omega), F_uniform (by omega)]

/-- With thresholds `0, ..., n - 1` everyone joins. -/
theorem uniform_all (n : ℕ) : path (uniform n) (Fintype.card (Fin n)) = n := by
  rw [Fintype.card_fin, path_uniform le_rfl]

theorem F_perturbed_one {n : ℕ} (hn : 3 ≤ n) : F (perturbed n) 1 = 1 := by
  unfold F perturbed
  rw [card_eq_one]
  refine ⟨⟨0, by omega⟩, ?_⟩
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
  split_ifs with h <;> omega

/-- **Fragility.** Raising one threshold from `1` to `2` (with `n ≥ 3` agents) leaves only
one participant. -/
theorem uniform_perturb {n : ℕ} (hn : 3 ≤ n) :
    path (perturbed n) (Fintype.card (Fin n)) = 1 := by
  have h0 : F (perturbed n) 0 = 1 := by
    have h := F_mono (perturbed n) (Nat.zero_le 1)
    rw [F_perturbed_one hn] at h
    have : 1 ≤ F (perturbed n) 0 := by
      unfold F perturbed
      exact card_pos.mpr ⟨⟨0, by omega⟩, by simp⟩
    omega
  have hp : ∀ t, path (perturbed n) (t + 1) = 1 := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih => rw [path_succ, ih, F_perturbed_one hn]
  rw [Fintype.card_fin]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact hp k

end Granovetter

end Econ
