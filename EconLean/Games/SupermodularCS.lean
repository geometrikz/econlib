/-
# Supermodular games: monotone comparative statics of extremal equilibria

Milgrom and Roberts (1990), *Rationalizability, Learning, and Equilibrium in Games with
Strategic Complementarities*, Econometrica, Thm. 6; Lippman, Mamer and McCardle (1987);
Sobel (1988); Topkis (1998), Ch. 4; Vives (1990). This file
continues `Games/Supermodular`: a family of games `u τ` indexed by a parameter `τ` in a
preordered set (a cost shock, a demand shifter, a policy instrument), each with strategic
complements, where a higher `τ` raises every player's marginal return to a higher own strategy
(**increasing differences in own strategy and parameter**, `HasParamComplements`).

* `greatestBR_mono_param`, `leastBR_mono_param`: the extremal best responses rise with `τ`.
* `nash_le_greatest_nash`: if `τ ≤ τ'`, every pure equilibrium of `u τ` lies below the greatest
  pure equilibrium of `u τ'`.
* `least_nash_le_nash`: if `τ ≤ τ'`, the least pure equilibrium of `u τ` lies below every pure
  equilibrium of `u τ'`.
* `greatest_nash_mono`, `least_nash_mono` (Milgrom–Roberts 1990, Thm. 6): the greatest and the
  least pure equilibria are nondecreasing in `τ`.
* `exists_monotone_greatest_nash`, `exists_monotone_least_nash`: with strategic complements at
  every `τ`, the maps `τ ↦ greatest (least) pure equilibrium of u τ` exist and are monotone.

As in `Games/Supermodular`, strategy sets are finite chains; Milgrom–Roberts allow complete
lattices with upper semicontinuous payoffs. Strategic complements are needed only at `τ'` (for
the greatest equilibrium) or only at `τ` (for the least). Comparative statics of interior
(non-extremal) equilibria, which can move the "wrong" way, are not claimed. Milgrom–Shannon
(1994) weaken increasing differences in the parameter to single crossing (see
`Foundations/MonotoneCS`); that weakening, together with ordinal strategic complements, is in
`Games/OrdinalSupermodular`.
-/
module

public import EconLean.Games.Supermodular

@[expose] public section

namespace Econ

open Function Finset

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, LinearOrder (S i)]
  [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] {T : Type*} [Preorder T]

/-- **Increasing differences in own strategy and parameter**: for `τ ≤ τ'` and own strategies
`t ≤ t'`, the gain from `t'` over `t` is larger under `τ'`, at every profile. -/
def HasParamComplements (u : T → I → (∀ j, S j) → ℝ) : Prop :=
  ∀ τ τ' : T, τ ≤ τ' → ∀ i (s : ∀ j, S j) (t t' : S i), t ≤ t' →
    u τ i (update s i t') - u τ i (update s i t) ≤ u τ' i (update s i t') - u τ' i (update s i t)

/-- The greatest best response rises with the parameter. -/
theorem greatestBR_mono_param {u : T → I → (∀ j, S j) → ℝ} (hp : HasParamComplements u)
    {τ τ' : T} (hττ' : τ ≤ τ') (i : I) (s : ∀ j, S j) :
    greatestBR (u τ) i s ≤ greatestBR (u τ') i s := by
  by_contra hlt
  push Not at hlt
  set t := greatestBR (u τ) i s
  set t' := greatestBR (u τ') i s
  have h1 : u τ i (update s i t') ≤ u τ i (update s i t) := greatestBR_isBR (u τ) i s t'
  have h2 := hp τ τ' hττ' i s t' t hlt.le
  have hbr : IsBestResponse (u τ') i s t := fun t'' => by
    have := greatestBR_isBR (u τ') i s t''
    linarith
  exact absurd (le_greatestBR hbr) (not_le.2 hlt)

/-- The least best response rises with the parameter. -/
theorem leastBR_mono_param {u : T → I → (∀ j, S j) → ℝ} (hp : HasParamComplements u)
    {τ τ' : T} (hττ' : τ ≤ τ') (i : I) (s : ∀ j, S j) :
    leastBR (u τ) i s ≤ leastBR (u τ') i s := by
  by_contra hlt
  push Not at hlt
  set t := leastBR (u τ) i s
  set t' := leastBR (u τ') i s
  have h1 : u τ' i (update s i t) ≤ u τ' i (update s i t') := leastBR_isBR (u τ') i s t
  have h2 := hp τ τ' hττ' i s t' t hlt.le
  have hbr : IsBestResponse (u τ) i s t' := fun t'' => by
    have := leastBR_isBR (u τ) i s t''
    linarith
  exact absurd (leastBR_le hbr) (not_le.2 hlt)

/-- **Every equilibrium at `τ` lies below the greatest equilibrium at `τ' ≥ τ`.** -/
theorem nash_le_greatest_nash [Fintype I] {u : T → I → (∀ j, S j) → ℝ}
    {τ τ' : T} (hu' : HasStrategicComplements (u τ')) (hp : HasParamComplements u)
    (hττ' : τ ≤ τ') {s : ∀ j, S j} (hs : IsNash (u τ) s) {sbar : ∀ j, S j}
    (hsbar : IsNash (u τ') sbar ∧ ∀ s', IsNash (u τ') s' → s' ≤ sbar) : s ≤ sbar := by
  set F : (∀ j, S j) → ∀ j, S j := fun s i => greatestBR (u τ') i s
  have hF : Monotone F := fun s s' h i => greatestBR_mono hu' i h
  set top : ∀ j, S j := fun i => (univ : Finset (S i)).max' univ_nonempty
  obtain ⟨x, hx, hmax⟩ := exists_greatest_fixed_of_mono hF top
    fun y i => (univ : Finset (S i)).le_max' _ (mem_univ _)
  have hxN : IsNash (u τ') x := (isNash_iff_bestResponse _ x).2 fun i => by
    have := greatestBR_isBR (u τ') i x
    rwa [show greatestBR (u τ') i x = x i from congrFun hx i] at this
  have hsF : s ≤ F s := fun i =>
    (le_greatestBR ((isNash_iff_bestResponse _ s).1 hs i)).trans
      (greatestBR_mono_param hp hττ' i s)
  exact (hmax s hsF).trans (hsbar.2 x hxN)

/-- **The least equilibrium at `τ` lies below every equilibrium at `τ' ≥ τ`.** -/
theorem least_nash_le_nash [Fintype I] {u : T → I → (∀ j, S j) → ℝ}
    {τ τ' : T} (hu : HasStrategicComplements (u τ)) (hp : HasParamComplements u)
    (hττ' : τ ≤ τ') {s : ∀ j, S j} (hs : IsNash (u τ') s) {sbar : ∀ j, S j}
    (hsbar : IsNash (u τ) sbar ∧ ∀ s', IsNash (u τ) s' → sbar ≤ s') : sbar ≤ s := by
  set F : (∀ j, S j)ᵒᵈ → (∀ j, S j)ᵒᵈ := fun s => OrderDual.toDual fun i =>
    leastBR (u τ) i (OrderDual.ofDual s)
  have hF : Monotone F := fun s s' h i => leastBR_mono hu i h
  set bot : ∀ j, S j := fun i => (univ : Finset (S i)).min' univ_nonempty
  obtain ⟨x, hx, hmin⟩ := exists_greatest_fixed_of_mono hF (OrderDual.toDual bot)
    fun y i => (univ : Finset (S i)).min'_le _ (mem_univ _)
  have hxN : IsNash (u τ) (OrderDual.ofDual x) :=
    (isNash_iff_bestResponse _ _).2 fun i => by
      have := leastBR_isBR (u τ) i (OrderDual.ofDual x)
      rwa [show leastBR (u τ) i (OrderDual.ofDual x) = OrderDual.ofDual x i from
        congrFun hx i] at this
  have hsF : ∀ i, leastBR (u τ) i s ≤ s i := fun i =>
    (leastBR_mono_param hp hττ' i s).trans
      (leastBR_le ((isNash_iff_bestResponse _ s).1 hs i))
  exact (hsbar.2 _ hxN).trans (hmin (OrderDual.toDual s) hsF)

/-- **Monotone greatest equilibrium** (Milgrom–Roberts 1990, Thm. 6): the greatest pure
equilibrium is nondecreasing in the parameter. -/
theorem greatest_nash_mono [Fintype I] {u : T → I → (∀ j, S j) → ℝ} {τ τ' : T}
    (hu' : HasStrategicComplements (u τ')) (hp : HasParamComplements u) (hττ' : τ ≤ τ')
    {s s' : ∀ j, S j}
    (hs : IsNash (u τ) s ∧ ∀ y, IsNash (u τ) y → y ≤ s)
    (hs' : IsNash (u τ') s' ∧ ∀ y, IsNash (u τ') y → y ≤ s') : s ≤ s' :=
  nash_le_greatest_nash hu' hp hττ' hs.1 hs'

/-- **Monotone least equilibrium**: the least pure equilibrium is nondecreasing in the
parameter. -/
theorem least_nash_mono [Fintype I] {u : T → I → (∀ j, S j) → ℝ} {τ τ' : T}
    (hu : HasStrategicComplements (u τ)) (hp : HasParamComplements u) (hττ' : τ ≤ τ')
    {s s' : ∀ j, S j}
    (hs : IsNash (u τ) s ∧ ∀ y, IsNash (u τ) y → s ≤ y)
    (hs' : IsNash (u τ') s' ∧ ∀ y, IsNash (u τ') y → s' ≤ y) : s ≤ s' :=
  least_nash_le_nash hu hp hττ' hs'.1 hs

/-- **The greatest equilibrium is a monotone function of the parameter**: with strategic
complements at every `τ`, there is a monotone selection `τ ↦ s̄ τ` with `s̄ τ` the greatest pure
equilibrium of `u τ`. -/
theorem exists_monotone_greatest_nash [Fintype I] {u : T → I → (∀ j, S j) → ℝ}
    (hu : ∀ τ, HasStrategicComplements (u τ)) (hp : HasParamComplements u) :
    ∃ sbar : T → ∀ j, S j, Monotone sbar ∧
      ∀ τ, IsNash (u τ) (sbar τ) ∧ ∀ y, IsNash (u τ) y → y ≤ sbar τ := by
  choose sbar hsbar using fun τ => supermodular_greatest_nash (hu τ)
  exact ⟨sbar, fun τ τ' h => greatest_nash_mono (hu τ') hp h (hsbar τ) (hsbar τ'), hsbar⟩

/-- **The least equilibrium is a monotone function of the parameter.** -/
theorem exists_monotone_least_nash [Fintype I] {u : T → I → (∀ j, S j) → ℝ}
    (hu : ∀ τ, HasStrategicComplements (u τ)) (hp : HasParamComplements u) :
    ∃ sbar : T → ∀ j, S j, Monotone sbar ∧
      ∀ τ, IsNash (u τ) (sbar τ) ∧ ∀ y, IsNash (u τ) y → sbar τ ≤ y := by
  choose sbar hsbar using fun τ => supermodular_least_nash (hu τ)
  exact ⟨sbar, fun τ τ' h => least_nash_mono (hu τ) hp h (hsbar τ) (hsbar τ'), hsbar⟩

/-! ### Witness -/

/-- A two-player coordination game on `{0, 1}` with a bonus `τ` for playing `1`:
`u τ i s = 1[s i = s (¬i)] + τ · 1[s i = 1]`. -/
noncomputable def coordBonus (τ : ℝ) (i : Bool) (s : Bool → Bool) : ℝ :=
  (if s i = s (!i) then 1 else 0) + if s i then τ else 0

lemma coordBonus_complements (τ : ℝ) :
    HasStrategicComplements (S := fun _ : Bool => Bool) (coordBonus τ) := by
  intro i s s' hss' t t' htt'
  have h1 := hss' true
  have h2 := hss' false
  cases i <;> cases t <;> cases t' <;> simp [coordBonus] at htt' ⊢ <;>
    cases hs : s true <;> cases hs' : s' true <;> cases hf : s false <;>
    cases hf' : s' false <;> simp_all [Bool.le_iff_imp] <;> linarith

lemma coordBonus_param : HasParamComplements (S := fun _ : Bool => Bool) coordBonus := by
  intro τ τ' hττ' i s t t' htt'
  cases t <;> cases t'
  all_goals first
    | (cases h : s (!i) <;> simp [coordBonus, h] <;> linarith)
    | exact absurd (show (true : Bool) ≤ false from htt') (by decide)

/-- In the witness the bonus moves the equilibrium set: at `τ = -2` "both play `0`" is the only
equilibrium, while at `τ = 2` "both play `1`" (the top profile, hence the greatest one) is an
equilibrium. -/
example : (∀ s, IsNash (S := fun _ : Bool => Bool) (coordBonus (-2)) s → s = fun _ => false) ∧
    IsNash (S := fun _ : Bool => Bool) (coordBonus 2) fun _ => true := by
  refine ⟨fun s hs => ?_, fun i t => ?_⟩
  · funext i
    have := hs i false
    cases hi : s i
    · rfl
    · cases i <;> cases ht : s true <;> cases hf : s false <;>
        simp_all [coordBonus, update] <;> norm_num at this
  · cases i <;> cases t <;> simp [coordBonus, update] <;> norm_num

end Econ
