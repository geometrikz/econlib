/-
# Ramsey versus Mirrlees: linear taxes as a restricted mechanism (bridge B7)

Macro optimal-taxation theory (Ramsey-style linear taxes, after Ramsey
1927's commodity taxes; linear income taxes as in Sheshinski 1972; lump-sum
taxes typically ruled out; Lucas–Stokey 1983, Chamley 1986, Judd 1985) and micro mechanism
design (Mirrlees 1971: any tax schedule subject to incentive compatibility;
the new dynamic public finance of `Macro/PublicFinance/InverseEuler`,
Golosov–Kocherlakota–Tsyvinski 2003) study the same planner with different
instrument sets. This file makes the nesting precise.

**Setting.** Types `θ : Θ`, outcomes `x : X`, utilities `U θ x`. An
allocation `a : Θ → X` is **implemented by a menu** `M` if every type's
outcome lies in `M` and is optimal for that type in `M` (`ImplementedBy`).
A tax system is a menu: with consumption `c` and pre-tax income `y`, the
nonlinear schedule `T` gives `menuOf T = {(c, y) | c ≤ y − T y}`; the
Ramsey (linear) schedule with rate `τ` and lump-sum transfer `L` is the
special case `T y = τ y − L` (`linearMenu`).

**Results.**
* `taxation_principle`: an allocation is implemented by some menu iff it is
  incentive compatible (for arbitrary menus this is immediate: use the range
  of the allocation). `taxation_principle_schedule` is the substantive tax
  version (Hammond 1979; Rochet 1985; Guesnerie 1995): if utility strictly
  increases in consumption and every income level admits a punishing
  consumption level, every IC allocation is implemented by a nonlinear tax
  schedule `T`; `isIC_of_schedule` and `punishment_of_schedule` give the
  converse: schedule-implemented allocations are IC and satisfy the
  punishment condition. So the Mirrlees planner, choosing among tax
  schedules, chooses among exactly the IC allocations that satisfy the
  punishment condition (informally, all IC allocations when utility is
  unbounded below in consumption and there are finitely many types; this
  corollary is not formalized).
* `linearMenu_eq`, `isIC_of_linear`, `ramsey_subset_mirrlees`: linear tax
  systems are particular schedules, so every Ramsey allocation is IC;
  `ramsey_mem_mirrlees`: a feasible Ramsey allocation is a feasible
  schedule-implementable allocation, and `ramsey_value_le`: the supremum of
  welfare over feasible Ramsey allocations is at most the supremum over
  feasible schedule-implementable allocations.
* The gap can be strict when lump-sum taxes are banned. In a one-type
  economy with wage 1 and utility `c − y²/2` that must raise revenue
  `g > 0`: `ramsey_allocation` characterizes the outcome under a linear tax
  `τ` with no lump-sum component (`ramsey_implemented`, `ramsey_allocation`:
  `y = 1 − τ`, `c = (1 − τ)²`), feasible iff `g ≤ τ(1 − τ)`
  (`ramsey_feasible_iff`), so feasible Ramsey allocations exist iff
  `g ≤ 1/4`, the Laffer peak (`ramsey_exists`);
  `ramsey_welfare_eq`: its utility is `1/2 − τ(1 − τ) − τ²/2` (revenue plus
  the Harberger 1964 excess burden `τ²/2`); `ramsey_welfare_le`: a feasible one
  has utility at most `1/2 − g − τ²/2`; `lumpSum_implemented`: the schedule
  `T ≡ g` implements `(1 − g, 1)`, feasible with utility `1/2 − g`;
  `mirrlees_gt_ramsey`: one schedule-implemented feasible allocation beats
  every feasible no-lump-sum Ramsey allocation, uniformly in `τ`, by at
  least `g²/2` (vacuously when `g > 1/4`). With a lump-sum component allowed (`linear_lumpSum`), the
  linear system `τ = 0, L = −g` already reaches that allocation, so the gap
  here comes entirely from banning lump-sum taxes: with a single type there
  is no information problem.

**Scope.** Static; one-dimensional income; the strict-gap example has a
single type, so incentive constraints are slack and the gap comes from the
ban on lump-sum taxes (with heterogeneous types the Mirrlees optimum is still
at least the Ramsey optimum by `ramsey_value_le`). Incomes are not
restricted to be nonnegative. Dynamic results (zero long-run capital taxes
under Ramsey, subject to the Straub–Werning 2020 qualifications; positive
savings wedges under Mirrlees) are in `Macro/Fiscal/ChamleyJudd` and
`Macro/PublicFinance/InverseEuler` and are not re-derived here.
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Econ
namespace RamseyMirrlees

section Abstract

variable {Θ X : Type*} (U : Θ → X → ℝ)

/-- Incentive compatibility: no type prefers another type's outcome. -/
def IsIC (a : Θ → X) : Prop := ∀ θ θ', U θ (a θ') ≤ U θ (a θ)

/-- The menu `M` implements `a`: each type's outcome is in `M` and optimal
for that type within `M`. -/
def ImplementedBy (M : Set X) (a : Θ → X) : Prop :=
  ∀ θ, a θ ∈ M ∧ ∀ x ∈ M, U θ x ≤ U θ (a θ)

/-- **Taxation principle**: an allocation is implementable by some menu iff
it is incentive compatible. -/
theorem taxation_principle (a : Θ → X) : (∃ M, ImplementedBy U M a) ↔ IsIC U a := by
  constructor
  · rintro ⟨M, hM⟩ θ θ'
    exact (hM θ).2 _ (hM θ').1
  · intro h
    refine ⟨Set.range a, fun θ => ⟨⟨θ, rfl⟩, ?_⟩⟩
    rintro _ ⟨θ', rfl⟩
    exact h θ θ'

end Abstract

section Tax

variable {Θ : Type*} (U : Θ → ℝ × ℝ → ℝ)

/-- The budget menu of a nonlinear income-tax schedule `T`: outcomes
`(c, y)` with `c ≤ y − T y`. -/
def menuOf (T : ℝ → ℝ) : Set (ℝ × ℝ) := {x | x.1 ≤ x.2 - T x.2}

/-- The Ramsey budget menu: linear tax rate `τ` and lump-sum transfer `L`. -/
def linearMenu (τ L : ℝ) : Set (ℝ × ℝ) := {x | x.1 ≤ (1 - τ) * x.2 + L}

/-- A linear tax system is the nonlinear schedule `T y = τ y − L`. -/
theorem linearMenu_eq (τ L : ℝ) : linearMenu τ L = menuOf (fun y => τ * y - L) := by
  ext x
  simp only [linearMenu, menuOf, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- Every allocation implemented by a linear tax system is incentive
compatible. -/
theorem isIC_of_linear {τ L : ℝ} {a : Θ → ℝ × ℝ} (h : ImplementedBy U (linearMenu τ L) a) :
    IsIC U a :=
  (taxation_principle U a).1 ⟨_, h⟩

/-- Every allocation implemented by a tax schedule is incentive compatible. -/
theorem isIC_of_schedule {T : ℝ → ℝ} {a : Θ → ℝ × ℝ} (h : ImplementedBy U (menuOf T) a) :
    IsIC U a :=
  (taxation_principle U a).1 ⟨_, h⟩

/-- Under IC and strictly increasing utility in consumption, types with the
same income get the same consumption. -/
theorem cons_eq_of_income_eq (hmono : ∀ θ y, StrictMono fun c => U θ (c, y)) {a : Θ → ℝ × ℝ}
    (h : IsIC U a) {θ θ' : Θ} (hy : (a θ).2 = (a θ').2) : (a θ).1 = (a θ').1 := by
  have h1 : U θ ((a θ').1, (a θ).2) ≤ U θ ((a θ).1, (a θ).2) := by
    have := h θ θ'
    rwa [show a θ' = ((a θ').1, (a θ).2) from Prod.ext rfl hy.symm] at this
  have h2 : U θ' ((a θ).1, (a θ').2) ≤ U θ' ((a θ').1, (a θ').2) := by
    have := h θ' θ
    rwa [show a θ = ((a θ).1, (a θ').2) from Prod.ext rfl hy] at this
  exact le_antisymm ((hmono θ' _).le_iff_le.1 h2) ((hmono θ _).le_iff_le.1 h1)

/-- **Taxation principle for tax schedules.** If utility strictly increases
in consumption and every income level `y` admits a consumption level that no
type prefers to its own outcome, every IC allocation is implemented by a
nonlinear income-tax schedule. -/
theorem taxation_principle_schedule (hmono : ∀ θ y, StrictMono fun c => U θ (c, y))
    {a : Θ → ℝ × ℝ} (hpun : ∀ y, ∃ cb, ∀ θ, U θ (cb, y) ≤ U θ (a θ)) (h : IsIC U a) :
    ∃ T : ℝ → ℝ, ImplementedBy U (menuOf T) a := by
  classical
  let cons : ℝ → ℝ := fun y =>
    if hy : ∃ θ, (a θ).2 = y then (a hy.choose).1 else (hpun y).choose
  have hcons : ∀ θ, cons (a θ).2 = (a θ).1 := by
    intro θ
    have hy : ∃ θ', (a θ').2 = (a θ).2 := ⟨θ, rfl⟩
    simp only [cons, dite_eq_left hy]
    exact cons_eq_of_income_eq U hmono h hy.choose_spec
  refine ⟨fun y => y - cons y, fun θ => ⟨?_, ?_⟩⟩
  · simp only [menuOf, Set.mem_ofPred_eq, hcons, sub_sub_cancel, le_refl]
  · rintro ⟨c, y⟩ hx
    simp only [menuOf, Set.mem_ofPred_eq, sub_sub_cancel] at hx
    by_cases hy : ∃ θ', (a θ').2 = y
    · obtain ⟨θ', rfl⟩ := hy
      rw [hcons] at hx
      calc U θ (c, (a θ').2) ≤ U θ ((a θ').1, (a θ').2) := (hmono θ _).monotone hx
        _ = U θ (a θ') := rfl
        _ ≤ U θ (a θ) := h θ θ'
    · have hc : cons y = (hpun y).choose := by simp only [cons, dite_eq_right hy]
      rw [hc] at hx
      exact ((hmono θ _).monotone hx).trans ((hpun y).choose_spec θ)

/-- Schedule-implemented allocations satisfy the punishment condition: at
every income `y`, the consumption `y − T y` is no better for any type than
its own outcome. -/
theorem punishment_of_schedule {T : ℝ → ℝ} {a : Θ → ℝ × ℝ} (h : ImplementedBy U (menuOf T) a) :
    ∀ y, ∃ cb, ∀ θ, U θ (cb, y) ≤ U θ (a θ) := fun y =>
  ⟨y - T y, fun θ => (h θ).2 _ (by simp [menuOf])⟩

/-- **Ramsey allocations are Mirrlees allocations.** -/
theorem ramsey_subset_mirrlees :
    {a : Θ → ℝ × ℝ | ∃ τ L, ImplementedBy U (linearMenu τ L) a} ⊆
      {a | ∃ T : ℝ → ℝ, ImplementedBy U (menuOf T) a} ∧
    {a : Θ → ℝ × ℝ | ∃ T : ℝ → ℝ, ImplementedBy U (menuOf T) a} ⊆ {a | IsIC U a} := by
  refine ⟨?_, ?_⟩
  · rintro a ⟨τ, L, h⟩
    exact ⟨fun y => τ * y - L, linearMenu_eq τ L ▸ h⟩
  · rintro a ⟨T, h⟩
    exact (taxation_principle U a).1 ⟨_, h⟩

/-- Any feasible Ramsey allocation is a feasible allocation implemented by a
(nonlinear) tax schedule, hence IC. -/
theorem ramsey_mem_mirrlees (F : Set (Θ → ℝ × ℝ)) {τ L : ℝ}
    {a : Θ → ℝ × ℝ} (ha : ImplementedBy U (linearMenu τ L) a) (hF : a ∈ F) :
    a ∈ F ∧ (∃ T : ℝ → ℝ, ImplementedBy U (menuOf T) a) ∧ IsIC U a :=
  ⟨hF, (ramsey_subset_mirrlees U).1 ⟨τ, L, ha⟩, isIC_of_linear U ha⟩

/-- **The Mirrlees value is at least the Ramsey value**: the supremum of any
welfare function over feasible Ramsey allocations is at most its supremum
over feasible schedule-implementable allocations (when the latter is bounded
above and some feasible Ramsey allocation exists). -/
theorem ramsey_value_le (W : (Θ → ℝ × ℝ) → ℝ) (F : Set (Θ → ℝ × ℝ))
    (hne : ∃ a ∈ F, ∃ τ L, ImplementedBy U (linearMenu τ L) a)
    (hB : BddAbove (W '' (F ∩ {a | ∃ T : ℝ → ℝ, ImplementedBy U (menuOf T) a}))) :
    sSup (W '' (F ∩ {a | ∃ τ L, ImplementedBy U (linearMenu τ L) a})) ≤
      sSup (W '' (F ∩ {a | ∃ T : ℝ → ℝ, ImplementedBy U (menuOf T) a})) := by
  obtain ⟨a, haF, hR⟩ := hne
  refine csSup_le_csSup hB ⟨W a, a, ⟨haF, hR⟩, rfl⟩ (Set.image_mono ?_)
  rintro b ⟨hbF, hbR⟩
  exact ⟨hbF, (ramsey_subset_mirrlees U).1 hbR⟩

end Tax

section Example

/-- Quasilinear utility with wage 1: consumption minus the disutility
`y²/2` of earning income `y`. -/
def util (x : ℝ × ℝ) : ℝ := x.1 - x.2 ^ 2 / 2

/-- Resource feasibility with revenue requirement `g`: `c + g ≤ y`. -/
def Feasible (g : ℝ) (x : ℝ × ℝ) : Prop := x.1 + g ≤ x.2

/-- **The Ramsey allocation.** Under a linear tax `τ` with no lump-sum
transfer, the single type earns `y = 1 − τ` and consumes `c = (1 − τ)²`. -/
theorem ramsey_allocation {τ : ℝ} {a : Unit → ℝ × ℝ}
    (h : ImplementedBy (fun _ => util) (linearMenu τ 0) a) :
    a () = ((1 - τ) ^ 2, 1 - τ) := by
  obtain ⟨hmem, hopt⟩ := h ()
  have hx : ((1 - τ) ^ 2, 1 - τ) ∈ linearMenu τ 0 := by
    simp only [linearMenu, Set.mem_ofPred_eq]; nlinarith
  have h1 := hopt _ hx
  simp only [linearMenu, Set.mem_ofPred_eq, add_zero] at hmem
  simp only [util] at h1
  have hy : (a ()).2 = 1 - τ := by nlinarith [sq_nonneg ((a ()).2 - (1 - τ))]
  have hc : (a ()).1 = (1 - τ) ^ 2 := by
    rw [hy] at hmem h1
    nlinarith
  exact Prod.ext hc hy

/-- The Ramsey allocation exists: `((1 − τ)², 1 − τ)` is implemented by the
linear tax `τ` without lump-sum component. -/
theorem ramsey_implemented (τ : ℝ) :
    ImplementedBy (fun _ => util) (linearMenu τ 0) (fun _ : Unit => ((1 - τ) ^ 2, 1 - τ)) := by
  refine fun _ => ⟨?_, ?_⟩
  · simp only [linearMenu, Set.mem_ofPred_eq]; nlinarith
  · rintro ⟨c, y⟩ hx
    simp only [linearMenu, Set.mem_ofPred_eq, add_zero] at hx
    simp only [util]
    nlinarith [sq_nonneg (y - (1 - τ))]

/-- The Ramsey allocation is feasible iff the revenue `τ(1 − τ)` covers `g`. -/
theorem ramsey_feasible_iff (τ g : ℝ) : Feasible g ((1 - τ) ^ 2, 1 - τ) ↔ g ≤ τ * (1 - τ) := by
  simp only [Feasible]
  constructor <;> intro h <;> nlinarith

/-- **Feasible Ramsey allocations exist iff `g ≤ 1/4`** (the Laffer peak). -/
theorem ramsey_exists (g : ℝ) :
    (∃ (τ : ℝ) (a : Unit → ℝ × ℝ), ImplementedBy (fun _ => util) (linearMenu τ 0) a ∧
      Feasible g (a ())) ↔ g ≤ 1 / 4 := by
  constructor
  · rintro ⟨τ, a, h, hF⟩
    rw [ramsey_allocation h, ramsey_feasible_iff] at hF
    nlinarith [sq_nonneg (τ - 1 / 2)]
  · intro hg
    refine ⟨1 / 2, _, ramsey_implemented _, (ramsey_feasible_iff _ _).2 ?_⟩
    norm_num; linarith

/-- **Ramsey welfare = first best − revenue − excess burden**: under a
linear tax `τ` without lump-sum component, utility is
`1/2 − τ(1 − τ) − τ²/2`. -/
theorem ramsey_welfare_eq {τ : ℝ} {a : Unit → ℝ × ℝ}
    (h : ImplementedBy (fun _ => util) (linearMenu τ 0) a) :
    util (a ()) = 1 / 2 - τ * (1 - τ) - τ ^ 2 / 2 := by
  rw [ramsey_allocation h]
  simp only [util]
  ring

/-- **Excess burden of Ramsey taxation.** A feasible Ramsey allocation (no
lump-sum transfer) raising revenue at least `g` with rate `τ` gives utility at most
`1/2 − g − τ²/2`. -/
theorem ramsey_welfare_le {τ g : ℝ} {a : Unit → ℝ × ℝ}
    (h : ImplementedBy (fun _ => util) (linearMenu τ 0) a) (hF : Feasible g (a ())) :
    util (a ()) ≤ 1 / 2 - g - τ ^ 2 / 2 := by
  have ha := ramsey_allocation h
  simp only [Feasible, ha] at hF
  simp only [util, ha]
  nlinarith

/-- **Lump-sum taxation is a (nonlinear) Mirrlees schedule** implementing the
first best `(1 − g, 1)`, which is feasible with utility `1/2 − g`. -/
theorem lumpSum_implemented (g : ℝ) :
    ImplementedBy (fun _ => util) (menuOf fun _ => g) (fun _ : Unit => (1 - g, 1)) ∧
      Feasible g (1 - g, 1) ∧ util (1 - g, 1) = 1 / 2 - g := by
  refine ⟨fun _ => ⟨?_, ?_⟩, ?_, ?_⟩
  · simp [menuOf]
  · rintro ⟨c, y⟩ hx
    simp only [menuOf, Set.mem_ofPred_eq] at hx
    simp only [util]
    nlinarith [sq_nonneg (y - 1)]
  · simp [Feasible]
  · simp [util]; ring

/-- **With a lump-sum component, a linear tax system reaches the first
best**: `τ = 0, L = −g` implements `(1 − g, 1)`. -/
theorem linear_lumpSum (g : ℝ) :
    ImplementedBy (fun _ => util) (linearMenu 0 (-g)) (fun _ : Unit => (1 - g, 1)) := by
  have h := (lumpSum_implemented g).1
  have he : linearMenu 0 (-g) = menuOf fun _ => g := by
    rw [linearMenu_eq]
    congr 1
    funext y
    ring
  rw [he]
  exact h

/-- **The Mirrlees optimum strictly beats the no-lump-sum Ramsey optimum**
when revenue must be raised (`g > 0`): one schedule `T` implements one
feasible allocation `b` that beats every feasible allocation implemented by
any linear tax without lump-sum component by at least `g²/2`. For
`g > 1/4` no such Ramsey allocation exists (`ramsey_exists`) and the
universal part holds vacuously. -/
theorem mirrlees_gt_ramsey {g : ℝ} (hg : 0 < g) :
    ∃ (T : ℝ → ℝ) (b : Unit → ℝ × ℝ), ImplementedBy (fun _ => util) (menuOf T) b ∧
      Feasible g (b ()) ∧
      ∀ (τ : ℝ) (a : Unit → ℝ × ℝ), ImplementedBy (fun _ => util) (linearMenu τ 0) a →
        Feasible g (a ()) → util (a ()) + g ^ 2 / 2 ≤ util (b ()) := by
  obtain ⟨hb, hbF, hbu⟩ := lumpSum_implemented g
  refine ⟨_, _, hb, hbF, fun τ a h hF => ?_⟩
  rw [hbu]
  have hle := ramsey_welfare_le h hF
  have ha := ramsey_allocation h
  simp only [Feasible, ha] at hF
  have hτg : g ≤ τ := by nlinarith
  have : g ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ hg.le hτg 2
  linarith

end Example

end RamseyMirrlees
end Econ
