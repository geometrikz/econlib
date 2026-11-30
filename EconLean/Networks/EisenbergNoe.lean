/-
# Clearing in financial networks (Eisenberg–Noe 2001)

Reference. L. Eisenberg and T. H. Noe (2001), "Systemic Risk in Financial
Systems", *Management Science* 47(2). This is the clearing model underlying
catalog item A11.4 (Acemoglu–Ozdaglar–Tahbaz-Salehi 2015, "Systemic Risk and
Stability in Financial Networks"). AOT's model adds senior outside liabilities
and a linear liquidation recovery, so it is not a special case of this file;
their phase-transition results are **not** formalized. There are no default or
bankruptcy costs here (unlike Rogers–Veraart).

**Setting.** Finitely many banks `ι`. Bank `i` owes `L i j ≥ 0` to bank `j`
(with `L i i = 0`) and holds external assets `e i ≥ 0`; all liabilities are
interbank. Its total
obligation is `pbar i = ∑ j, L i j`, and a payment `x j` by bank `j` is shared
among its creditors pro rata, bank `i` receiving the fraction
`rel j i = L j i / pbar j` (zero when `pbar j = 0`). A **clearing payment
vector** is a nonnegative fixed point of
`Φ x i = min (pbar i) (e i + ∑ j, rel j i * x j)`:
each bank pays its debts in full if it can (absolute priority of debt), and
otherwise pays out everything it has (limited liability). (EN's `max 0` is
redundant because `e ≥ 0`.)

**Results.**
* `exists_greatest`, `exists_least` (EN Theorem 1, via Knaster–Tarski proved
  by hand on the box `[0, pbar]`): a greatest and a least clearing vector
  exist; the greatest dominates every `y ≥ 0` with `y ≤ Φ y`, the least is
  dominated by every `y ≥ 0` with `Φ y ≤ y`. Corollaries
  `greatest_clearing`, `least_clearing`.
* `clearing_unique` (EN Theorem 2 together with the sufficient condition
  `e ≫ 0` for regularity): if every bank has strictly positive external
  assets, the clearing vector is unique. (EN's general regularity condition is
  weaker and not formalized.)
* `equity_nonneg`, `equity_eq_zero_of_default`, `total_equity`: at a clearing
  vector equity `e i + inflow − x i` is nonnegative, zero for a defaulting
  bank, and sums to total external assets (interbank payments net out).
* `clearing_le_of_e_le`: raising external assets (same liabilities) can only
  raise payments: every clearing vector of the poorer network is below any
  vector dominating all clearing vectors of the richer one, in particular its
  greatest clearing vector.
* Examples: `mutualDebt` (two banks each owing the other `1`, no external assets):
  every constant vector `t ∈ [0, 1]` clears, so uniqueness fails without
  positive external assets (`mutualDebt_not_unique`). `chain` (bank 0 owes 1 to
  bank 1, which owes 1 to bank 2; `e = (1/2, 1/4, 0)`): the unique clearing
  vector is `(1/2, 3/4, 0)`, and bank 1 defaults although it would have been
  solvent had bank 0 paid in full (`chain_contagion`, stated for every clearing
  vector).
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Econ

namespace EisenbergNoe

open Finset

/-- A financial network: `L i j` is what bank `i` owes bank `j`; `e i` are
bank `i`'s external assets. -/
structure Network (ι : Type*) where
  L : ι → ι → ℝ
  e : ι → ℝ
  L_nonneg : ∀ i j, 0 ≤ L i j
  e_nonneg : ∀ i, 0 ≤ e i
  L_self : ∀ i, L i i = 0

namespace Network

variable {ι : Type*} [Fintype ι] (N : Network ι)

/-- Total obligations of bank `i`. -/
def pbar (i : ι) : ℝ := ∑ j, N.L i j

/-- Fraction of bank `j`'s payments that goes to bank `i`. -/
noncomputable def rel (j i : ι) : ℝ := N.L j i / N.pbar j

/-- Payments received by bank `i` when banks pay `x`. -/
noncomputable def inflow (x : ι → ℝ) (i : ι) : ℝ := ∑ j, N.rel j i * x j

/-- The clearing map: pay in full if possible, otherwise pay everything. -/
noncomputable def Φ (x : ι → ℝ) (i : ι) : ℝ := min (N.pbar i) (N.e i + N.inflow x i)

/-- A clearing payment vector: a nonnegative fixed point of `Φ`. -/
def IsClearing (x : ι → ℝ) : Prop := 0 ≤ x ∧ N.Φ x = x

/-- Equity (net worth) of bank `i` under payments `x`. -/
noncomputable def equity (x : ι → ℝ) (i : ι) : ℝ := N.e i + N.inflow x i - x i

theorem pbar_nonneg (i : ι) : 0 ≤ N.pbar i := sum_nonneg fun j _ => N.L_nonneg i j

theorem rel_nonneg (j i : ι) : 0 ≤ N.rel j i := div_nonneg (N.L_nonneg j i) (N.pbar_nonneg j)

theorem sum_rel_le (j : ι) (s : Finset ι) : ∑ i ∈ s, N.rel j i ≤ 1 := by
  calc ∑ i ∈ s, N.rel j i ≤ ∑ i, N.rel j i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => N.rel_nonneg j i
    _ = N.pbar j / N.pbar j := by unfold rel; rw [← sum_div]; rfl
    _ ≤ 1 := div_self_le_one _

theorem sum_rel_mul {j : ι} {xj : ℝ} (h0 : 0 ≤ xj) (h1 : xj ≤ N.pbar j) :
    ∑ i, N.rel j i * xj = xj := by
  rcases eq_or_lt_of_le (N.pbar_nonneg j) with h | h
  · have : xj = 0 := le_antisymm (h ▸ h1) h0
    simp [this]
  · rw [← sum_mul]
    unfold rel
    rw [← sum_div]
    change N.pbar j / N.pbar j * xj = xj
    rw [div_self h.ne', one_mul]

theorem Φ_mono {x y : ι → ℝ} (h : x ≤ y) : N.Φ x ≤ N.Φ y := fun i => by
  have := sum_le_sum fun j (_ : j ∈ univ) => mul_le_mul_of_nonneg_left (h j) (N.rel_nonneg j i)
  unfold Φ inflow
  exact min_le_min_left _ (by linarith)

theorem Φ_nonneg {x : ι → ℝ} (h : 0 ≤ x) : 0 ≤ N.Φ x := fun i =>
  le_min (N.pbar_nonneg i) (add_nonneg (N.e_nonneg i)
    (sum_nonneg fun j _ => mul_nonneg (N.rel_nonneg j i) (h j)))

theorem Φ_le_pbar (x : ι → ℝ) (i : ι) : N.Φ x i ≤ N.pbar i := min_le_left _ _

/-- **Greatest clearing vector** (Knaster–Tarski): there is a clearing vector
dominating every nonnegative `y` with `y ≤ Φ y`. -/
theorem exists_greatest :
    ∃ x, N.IsClearing x ∧ ∀ y, 0 ≤ y → y ≤ N.Φ y → y ≤ x := by
  set A : Set (ι → ℝ) := {x | 0 ≤ x ∧ x ≤ N.Φ x} with hA
  have h0A : (0 : ι → ℝ) ∈ A := ⟨le_rfl, N.Φ_nonneg le_rfl⟩
  have hbdd : ∀ i, BddAbove ((fun x : ι → ℝ => x i) '' A) := fun i =>
    ⟨N.pbar i, by rintro _ ⟨x, hx, rfl⟩; exact (hx.2 i).trans (N.Φ_le_pbar x i)⟩
  have hne : ∀ i, ((fun x : ι → ℝ => x i) '' A).Nonempty := fun i => ⟨_, 0, h0A, rfl⟩
  set s : ι → ℝ := fun i => sSup ((fun x : ι → ℝ => x i) '' A)
  have hle : ∀ x ∈ A, x ≤ s := fun x hx i => le_csSup (hbdd i) ⟨x, hx, rfl⟩
  have hs : s ≤ N.Φ s := fun i =>
    csSup_le (hne i) (by rintro _ ⟨x, hx, rfl⟩; exact (hx.2 i).trans (N.Φ_mono (hle x hx) i))
  have hs0 : 0 ≤ s := hle 0 h0A
  have hΦs : N.Φ s ∈ A := ⟨N.Φ_nonneg hs0, N.Φ_mono hs⟩
  exact ⟨s, ⟨hs0, le_antisymm (hle _ hΦs) hs⟩, fun y hy hyΦ => hle y ⟨hy, hyΦ⟩⟩

/-- **Least clearing vector**: there is a clearing vector below every
nonnegative `y` with `Φ y ≤ y`. -/
theorem exists_least :
    ∃ x, N.IsClearing x ∧ ∀ y, 0 ≤ y → N.Φ y ≤ y → x ≤ y := by
  set A : Set (ι → ℝ) := {x | 0 ≤ x ∧ N.Φ x ≤ x} with hA
  have hpA : N.pbar ∈ A := ⟨N.pbar_nonneg, fun i => N.Φ_le_pbar _ i⟩
  have hbdd : ∀ i, BddBelow ((fun x : ι → ℝ => x i) '' A) := fun i =>
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hx.1 i⟩
  have hne : ∀ i, ((fun x : ι → ℝ => x i) '' A).Nonempty := fun i => ⟨_, _, hpA, rfl⟩
  set m : ι → ℝ := fun i => sInf ((fun x : ι → ℝ => x i) '' A)
  have hle : ∀ x ∈ A, m ≤ x := fun x hx i => csInf_le (hbdd i) ⟨x, hx, rfl⟩
  have hm0 : 0 ≤ m := fun i => le_csInf (hne i) (by rintro _ ⟨x, hx, rfl⟩; exact hx.1 i)
  have hm : N.Φ m ≤ m := fun i =>
    le_csInf (hne i) (by rintro _ ⟨x, hx, rfl⟩; exact (N.Φ_mono (hle x hx) i).trans (hx.2 i))
  have hΦm : N.Φ m ∈ A := ⟨N.Φ_nonneg hm0, N.Φ_mono hm⟩
  exact ⟨m, ⟨hm0, le_antisymm hm (hle _ hΦm)⟩, fun y hy hyΦ => hle y ⟨hy, hyΦ⟩⟩

/-- A greatest clearing vector exists. -/
theorem greatest_clearing : ∃ x, N.IsClearing x ∧ ∀ y, N.IsClearing y → y ≤ x := by
  obtain ⟨x, hx, h⟩ := N.exists_greatest
  exact ⟨x, hx, fun y hy => h y hy.1 hy.2.ge⟩

/-- A least clearing vector exists. -/
theorem least_clearing : ∃ x, N.IsClearing x ∧ ∀ y, N.IsClearing y → x ≤ y := by
  obtain ⟨x, hx, h⟩ := N.exists_least
  exact ⟨x, hx, fun y hy => h y hy.1 hy.2.le⟩

theorem clearing_le_pbar {x : ι → ℝ} (hx : N.IsClearing x) (i : ι) : x i ≤ N.pbar i := by
  rw [← hx.2]; exact N.Φ_le_pbar x i

theorem clearing_le_assets {x : ι → ℝ} (hx : N.IsClearing x) (i : ι) :
    x i ≤ N.e i + N.inflow x i :=
  calc x i = N.Φ x i := (congrFun hx.2 i).symm
    _ ≤ _ := min_le_right _ _

theorem clearing_eq_of_default {x : ι → ℝ} (hx : N.IsClearing x) {i : ι}
    (hi : x i < N.pbar i) : x i = N.e i + N.inflow x i := by
  have h := congrFun hx.2 i
  simp only [Φ] at h
  rcases min_choice (N.pbar i) (N.e i + N.inflow x i) with h' | h'
  · rw [h'] at h; exact absurd h.symm hi.ne
  · rw [h'] at h; exact h.symm

/-- `∑_{i ∈ D} inflow y i = ∑_j (∑_{i ∈ D} rel j i) y j`. -/
theorem sum_inflow (D : Finset ι) (y : ι → ℝ) :
    ∑ i ∈ D, N.inflow y i = ∑ j, (∑ i ∈ D, N.rel j i) * y j := by
  unfold inflow
  rw [sum_comm]
  exact sum_congr rfl fun j _ => (sum_mul _ _ _).symm

/-- With positive external assets, a clearing vector below another clearing
vector equals it. -/
theorem eq_of_le_of_pos (he : ∀ i, 0 < N.e i) {x g : ι → ℝ} (hx : N.IsClearing x)
    (hg : N.IsClearing g) (hxg : x ≤ g) : x = g := by
  classical
  set D := univ.filter fun i => x i < g i with hD
  by_contra hne
  have hDne : D.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    exact ⟨i, by simp [hD, lt_of_le_of_ne (hxg i) hi]⟩
  set c : ι → ℝ := fun j => ∑ i ∈ D, N.rel j i with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => sum_nonneg fun i _ => N.rel_nonneg j i
  have hc1 : ∀ j, c j ≤ 1 := fun j => N.sum_rel_le j D
  have hout : ∀ j, j ∉ D → g j - x j = 0 := fun j hj => by
    simp only [hD, mem_filter, mem_univ, true_and, not_lt] at hj
    linarith [hxg j]
  -- equations on `D`
  have hxD : ∑ i ∈ D, x i = ∑ i ∈ D, N.e i + ∑ j, c j * x j := by
    rw [← N.sum_inflow, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => N.clearing_eq_of_default hx ?_
    simp only [hD, mem_filter, mem_univ, true_and] at hi
    exact lt_of_lt_of_le hi (N.clearing_le_pbar hg i)
  have hgD : ∑ i ∈ D, g i ≤ ∑ i ∈ D, N.e i + ∑ j, c j * g j := by
    rw [← N.sum_inflow, ← sum_add_distrib]
    exact sum_le_sum fun i _ => N.clearing_le_assets hg i
  -- the gap is carried only by banks in `D`
  have hgap : ∑ j, c j * (g j - x j) = ∑ j ∈ D, c j * (g j - x j) :=
    (sum_subset (subset_univ D) fun j _ hj => by rw [hout j hj, mul_zero]).symm
  have hsum : ∑ j ∈ D, (1 - c j) * (g j - x j) ≤ 0 := by
    have : ∑ j ∈ D, (g j - x j) ≤ ∑ j ∈ D, c j * (g j - x j) := by
      rw [← hgap, sum_sub_distrib]
      simp only [mul_sub, sum_sub_distrib]
      linarith
    simp only [sub_mul, one_mul, sum_sub_distrib] at this ⊢
    linarith
  have hterm : ∀ j ∈ D, (1 - c j) * (g j - x j) = 0 := by
    have hnn : ∀ j ∈ D, 0 ≤ (1 - c j) * (g j - x j) := fun j _ =>
      mul_nonneg (by linarith [hc1 j]) (by linarith [hxg j])
    exact (sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hsum (sum_nonneg hnn))
  have hc_one : ∀ j ∈ D, c j = 1 := fun j hj => by
    have hpos : 0 < g j - x j := by
      simp only [hD, mem_filter, mem_univ, true_and] at hj; linarith
    have := hterm j hj
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  -- hence `∑_D e ≤ 0`
  have hsub : ∑ j ∈ D, c j * x j ≤ ∑ j, c j * x j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ D) fun j _ _ => mul_nonneg (hc0 j) (hx.1 j)
  have hDx : ∑ j ∈ D, c j * x j = ∑ j ∈ D, x j :=
    sum_congr rfl fun j hj => by rw [hc_one j hj, one_mul]
  have hepos : 0 < ∑ i ∈ D, N.e i := sum_pos (fun i _ => he i) hDne
  linarith

/-- **Uniqueness** (Eisenberg–Noe Theorem 2, special case): if every bank has
strictly positive external assets, the clearing vector is unique. -/
theorem clearing_unique (he : ∀ i, 0 < N.e i) {x y : ι → ℝ} (hx : N.IsClearing x)
    (hy : N.IsClearing y) : x = y := by
  obtain ⟨g, hg, hmax⟩ := N.greatest_clearing
  rw [N.eq_of_le_of_pos he hx hg (hmax x hx), N.eq_of_le_of_pos he hy hg (hmax y hy)]

/-- Equity is nonnegative at a clearing vector (limited liability). -/
theorem equity_nonneg {x : ι → ℝ} (hx : N.IsClearing x) (i : ι) : 0 ≤ N.equity x i := by
  unfold equity; linarith [N.clearing_le_assets hx i]

/-- A defaulting bank has zero equity (absolute priority of debt). -/
theorem equity_eq_zero_of_default {x : ι → ℝ} (hx : N.IsClearing x) {i : ι}
    (hi : x i < N.pbar i) : N.equity x i = 0 := by
  unfold equity; rw [← N.clearing_eq_of_default hx hi]; ring

/-- Total equity equals total external assets: interbank payments net out. -/
theorem total_equity {x : ι → ℝ} (hx : N.IsClearing x) :
    ∑ i, N.equity x i = ∑ i, N.e i := by
  have hin : ∑ i, N.inflow x i = ∑ j, x j := by
    unfold inflow
    rw [sum_comm]
    exact sum_congr rfl fun j _ => N.sum_rel_mul (hx.1 j) (N.clearing_le_pbar hx j)
  unfold equity
  rw [sum_sub_distrib, sum_add_distrib, hin]
  ring

/-- **Comparative statics**: with the same liabilities and weakly more external
assets, every clearing vector of the poorer network lies below any vector `x'`
dominating all clearing vectors of the richer one (e.g. its greatest clearing
vector). -/
theorem clearing_le_of_e_le (N' : Network ι) (hL : N.L = N'.L) (he : N.e ≤ N'.e)
    {x x' : ι → ℝ} (hx : N.IsClearing x)
    (hmax : ∀ y, N'.IsClearing y → y ≤ x') : x ≤ x' := by
  obtain ⟨s, hs, hsmax⟩ := N'.exists_greatest
  have hΦ : N.Φ x ≤ N'.Φ x := fun i => by
    simp only [Φ, inflow, rel, pbar, hL]
    exact min_le_min_left _ (by linarith [he i])
  exact (hsmax x hx.1 (hx.2.ge.trans hΦ)).trans (hmax s hs)

end Network

/-! ### Examples -/

/-- Two banks each owing the other `1`, with no external assets. -/
noncomputable def mutualDebt : Network (Fin 2) where
  L := fun i j => if i = j then 0 else 1
  e := fun _ => 0
  L_nonneg := fun i j => by split_ifs <;> norm_num
  e_nonneg := fun _ => le_rfl
  L_self := fun i => by simp

/-- Every constant vector `t ∈ [0, 1]` clears the mutual-debt network. -/
theorem mutualDebt_clearing {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    mutualDebt.IsClearing (fun _ => t) := by
  refine ⟨fun _ => h0, funext fun i => ?_⟩
  fin_cases i <;>
    simp [Network.Φ, Network.inflow, Network.rel, Network.pbar, mutualDebt, Fin.sum_univ_two, h1]

/-- Without positive external assets the clearing vector need not be unique. -/
theorem mutualDebt_not_unique :
    ∃ x y, mutualDebt.IsClearing x ∧ mutualDebt.IsClearing y ∧ x ≠ y :=
  ⟨fun _ => 0, fun _ => 1, mutualDebt_clearing le_rfl zero_le_one,
    mutualDebt_clearing zero_le_one le_rfl, fun h => by simpa using congrFun h 0⟩

/-- A chain: bank 0 owes 1 to bank 1, bank 1 owes 1 to bank 2;
external assets `(1/2, 1/4, 0)`. -/
noncomputable def chain : Network (Fin 3) where
  L := ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
  e := ![1 / 2, 1 / 4, 0]
  L_nonneg := fun i j => by fin_cases i <;> fin_cases j <;> norm_num
  e_nonneg := fun i => by fin_cases i <;> norm_num
  L_self := fun i => by fin_cases i <;> rfl

/-- The chain's clearing vector is exactly `(1/2, 3/4, 0)`. -/
theorem chain_clearing_iff (x : Fin 3 → ℝ) :
    chain.IsClearing x ↔ x = ![1 / 2, 3 / 4, 0] := by
  have key : ∀ x : Fin 3 → ℝ,
      chain.Φ x = ![min 1 (1 / 2), min 1 (1 / 4 + x 0), min 0 (x 1)] := by
    intro x; funext i
    fin_cases i <;>
      simp [Network.Φ, Network.inflow, Network.rel, Network.pbar, chain, Fin.sum_univ_three]
  constructor
  · rintro ⟨h0, h⟩
    rw [key] at h
    have e0 : x 0 = 1 / 2 := by
      have := congrFun h 0; simp at this; norm_num at this; linarith
    have e1 : x 1 = 3 / 4 := by
      have := congrFun h 1; simp [e0] at this; norm_num at this; linarith
    have e2 : x 2 = 0 := by
      have h2 := congrFun h 2
      simp only [Matrix.cons_val] at h2
      rw [e1] at h2; norm_num at h2; linarith
    funext i; fin_cases i <;> simp [e0, e1, e2]
  · rintro rfl
    refine ⟨fun i => by fin_cases i <;> norm_num, ?_⟩
    rw [key]; funext i; fin_cases i <;> norm_num

/-- **Contagion**: at the clearing vector bank 1 defaults, although it would be
solvent if bank 0 paid in full. -/
theorem chain_contagion {x : Fin 3 → ℝ} (hx : chain.IsClearing x) :
    x 1 < chain.pbar 1 ∧ chain.pbar 1 ≤ chain.e 1 + chain.L 0 1 := by
  rw [(chain_clearing_iff x).1 hx]
  simp [Network.pbar, chain, Fin.sum_univ_three]
  norm_num

end EisenbergNoe

end Econ
