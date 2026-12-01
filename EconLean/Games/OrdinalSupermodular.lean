/-
# Games with ordinal strategic complements (Milgrom–Shannon 1994)

Milgrom and Shannon (1994), *Monotone Comparative Statics*, Econometrica, §4 (games with
strategic complementarities); Vives (1999), *Oligopoly Pricing*, Ch. 2. This file continues
`Games/Supermodular` and `Games/SupermodularCS` with the **ordinal** form of strategic
complements: a player's payoff need only have the single crossing property in (own strategy;
profile), a condition preserved by increasing transformations of payoffs, unlike increasing
differences. Strategy sets are finite chains, so quasisupermodularity in the own strategy holds
automatically.

* `HasOrdinalComplements`, `HasParamSingleCrossing`: single crossing in (own strategy; profile)
  and in (own strategy; parameter).
* `hasOrdinalComplements_of_strategic`, `hasParamSingleCrossing_of_param`: the cardinal
  conditions of `Games/Supermodular` and `Games/SupermodularCS` imply the ordinal ones.
* `greatestBR_mono_ord`, `leastBR_mono_ord`: the extremal best responses are nondecreasing in
  the profile.
* `ordinal_greatest_nash`, `ordinal_least_nash`: a game with ordinal complements has a greatest
  and a least pure Nash equilibrium.
* `ordinal_nash_le_greatest_nash`, `ordinal_least_nash_le_nash`: with single crossing in the
  parameter, every equilibrium at `τ` lies below the greatest equilibrium at `τ' ≥ τ`, and the
  least equilibrium at `τ` lies below every equilibrium at `τ'`; so the extremal equilibria are
  nondecreasing in `τ` (`ordinal_greatest_nash_mono`, `ordinal_least_nash_mono`), and with
  ordinal complements at every `τ` they are monotone functions of `τ`
  (`exists_monotone_greatest_nash_ord`, `exists_monotone_least_nash_ord`).
* `ordinalComplements_comp`: ordinal complements survive strictly increasing transformations
  of each player's payoff; increasing differences do not (`kinkGame`, a concave transformation
  of a game with increasing differences, has ordinal but not cardinal complements; in it
  action `1` is strictly dominant, so it only separates the definitions).

`HasOrdinalComplements` quantifies over full profiles, including the player's own coordinate,
which `update` overwrites; this is the same convention as `HasStrategicComplements`.
-/
module

public import EconLean.Games.SupermodularCS
public import EconLean.Foundations.MonotoneCS

@[expose] public section

namespace Econ

open Function Finset

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, LinearOrder (S i)]
  [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]

/-- **Ordinal strategic complements**: each player's payoff has single crossing in (own
strategy; profile). -/
def HasOrdinalComplements (u : I → (∀ j, S j) → ℝ) : Prop :=
  ∀ i, SingleCrossing (X := S i) (T := ∀ j, S j) fun t s => u i (update s i t)

/-- **Single crossing in (own strategy; parameter)**, at every profile. -/
def HasParamSingleCrossing {T : Type*} [Preorder T] (u : T → I → (∀ j, S j) → ℝ) : Prop :=
  ∀ i (s : ∀ j, S j), SingleCrossing (X := S i) (T := T) fun t τ => u τ i (update s i t)

omit [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] in
theorem hasOrdinalComplements_of_strategic {u : I → (∀ j, S j) → ℝ}
    (hu : HasStrategicComplements u) : HasOrdinalComplements u := fun i =>
  singleCrossing_of_increasingDiff fun t t' htt' s s' hss' => hu i s s' hss' t t' htt'

omit [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] in
theorem hasParamSingleCrossing_of_param {T : Type*} [Preorder T]
    {u : T → I → (∀ j, S j) → ℝ} (hp : HasParamComplements u) : HasParamSingleCrossing u :=
  fun i s => singleCrossing_of_increasingDiff fun t t' htt' τ τ' hττ' =>
    hp τ τ' hττ' i s t t' htt'

omit [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] in
/-- **Ordinal complements survive increasing transformations**: if each `φ i` is strictly
increasing, `φ i ∘ u i` has ordinal complements whenever `u` does. -/
theorem ordinalComplements_comp {u : I → (∀ j, S j) → ℝ} (hu : HasOrdinalComplements u)
    {φ : I → ℝ → ℝ} (hφ : ∀ i, StrictMono (φ i)) :
    HasOrdinalComplements fun i s => φ i (u i s) := by
  intro i t t' htt' s s' hss'
  have h := hu i t t' htt' s s' hss'
  simp only [(hφ i).le_iff_le, (hφ i).lt_iff_lt]
  exact h

/-- With ordinal complements the greatest best response is nondecreasing in the profile. -/
theorem greatestBR_mono_ord {u : I → (∀ j, S j) → ℝ} (hu : HasOrdinalComplements u) (i : I) :
    Monotone (greatestBR u i) := by
  intro s s' hss'
  by_contra hlt
  push Not at hlt
  set t := greatestBR u i s
  set t' := greatestBR u i s'
  have h1 : u i (update s i t') ≤ u i (update s i t) := greatestBR_isBR u i s t'
  have h2 := (hu i t' t hlt.le s s' hss').1 h1
  have hbr : IsBestResponse u i s' t := fun t'' => (greatestBR_isBR u i s' t'').trans h2
  exact absurd (le_greatestBR hbr) (not_le.2 hlt)

/-- With ordinal complements the least best response is nondecreasing in the profile. -/
theorem leastBR_mono_ord {u : I → (∀ j, S j) → ℝ} (hu : HasOrdinalComplements u) (i : I) :
    Monotone (leastBR u i) := by
  intro s s' hss'
  by_contra hlt
  push Not at hlt
  set t := leastBR u i s
  set t' := leastBR u i s'
  have h1 : u i (update s' i t) ≤ u i (update s' i t') := leastBR_isBR u i s' t
  have h2 : u i (update s i t) ≤ u i (update s i t') := by
    by_contra h
    push Not at h
    have := (hu i t' t hlt.le s s' hss').2 h
    linarith
  have hbr : IsBestResponse u i s t' := fun t'' => (leastBR_isBR u i s t'').trans h2
  exact absurd (leastBR_le hbr) (not_le.2 hlt)

/-- A profile fixed by the greatest best response is an equilibrium. -/
lemma isNash_of_greatestBR_fixed {u : I → (∀ j, S j) → ℝ} {s : ∀ j, S j}
    (hs : (fun i => greatestBR u i s) = s) : IsNash u s :=
  (isNash_iff_bestResponse u s).2 fun i => by
    have := greatestBR_isBR u i s
    rwa [show greatestBR u i s = s i from congrFun hs i] at this

/-- A profile fixed by the least best response is an equilibrium. -/
lemma isNash_of_leastBR_fixed {u : I → (∀ j, S j) → ℝ} {s : ∀ j, S j}
    (hs : (fun i => leastBR u i s) = s) : IsNash u s :=
  (isNash_iff_bestResponse u s).2 fun i => by
    have := leastBR_isBR u i s
    rwa [show leastBR u i s = s i from congrFun hs i] at this

/-- There is an equilibrium `x` lying above every profile `s` with `s ≤ BR̄(s)` (in the proof,
the greatest fixed point of the greatest best response). -/
lemma exists_greatestBR_fixed [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasOrdinalComplements u) :
    ∃ x, IsNash u x ∧ ∀ s : ∀ j, S j, (∀ i, s i ≤ greatestBR u i s) → s ≤ x := by
  have hF : Monotone fun (s : ∀ j, S j) i => greatestBR u i s :=
    fun s s' h i => greatestBR_mono_ord hu i h
  obtain ⟨x, hx, hmax⟩ := exists_greatest_fixed_of_mono hF
    (fun i => (univ : Finset (S i)).max' univ_nonempty)
    fun y i => (univ : Finset (S i)).le_max' _ (mem_univ _)
  exact ⟨x, isNash_of_greatestBR_fixed hx, fun s hs => hmax s hs⟩

/-- There is an equilibrium `x` lying below every profile `s` with `BR(s) ≤ s` (in the proof,
the least fixed point of the least best response). -/
lemma exists_leastBR_fixed [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasOrdinalComplements u) :
    ∃ x, IsNash u x ∧ ∀ s : ∀ j, S j, (∀ i, leastBR u i s ≤ s i) → x ≤ s := by
  set F : (∀ j, S j)ᵒᵈ → (∀ j, S j)ᵒᵈ := fun s => OrderDual.toDual fun i =>
    leastBR u i (OrderDual.ofDual s)
  have hF : Monotone F := fun s s' h i => leastBR_mono_ord hu i h
  obtain ⟨x, hx, hmin⟩ := exists_greatest_fixed_of_mono hF
    (OrderDual.toDual fun i => (univ : Finset (S i)).min' univ_nonempty)
    fun y i => (univ : Finset (S i)).min'_le _ (mem_univ _)
  exact ⟨OrderDual.ofDual x, isNash_of_leastBR_fixed hx,
    fun s hs => hmin (OrderDual.toDual s) hs⟩

/-- **Greatest equilibrium under ordinal complements** (Milgrom–Shannon 1994). -/
theorem ordinal_greatest_nash [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasOrdinalComplements u) : ∃ s, IsNash u s ∧ ∀ s', IsNash u s' → s' ≤ s := by
  obtain ⟨x, hx, hmax⟩ := exists_greatestBR_fixed hu
  exact ⟨x, hx, fun s' hs' => hmax s' fun i =>
    le_greatestBR ((isNash_iff_bestResponse u s').1 hs' i)⟩

/-- **Least equilibrium under ordinal complements** (Milgrom–Shannon 1994). -/
theorem ordinal_least_nash [Fintype I] {u : I → (∀ j, S j) → ℝ}
    (hu : HasOrdinalComplements u) : ∃ s, IsNash u s ∧ ∀ s', IsNash u s' → s ≤ s' := by
  obtain ⟨x, hx, hmin⟩ := exists_leastBR_fixed hu
  exact ⟨x, hx, fun s' hs' => hmin s' fun i =>
    leastBR_le ((isNash_iff_bestResponse u s').1 hs' i)⟩

section Param

variable {T : Type*} [Preorder T]

/-- Under single crossing in the parameter the greatest best response rises with `τ`. -/
theorem greatestBR_mono_paramSC {u : T → I → (∀ j, S j) → ℝ} (hp : HasParamSingleCrossing u)
    {τ τ' : T} (hττ' : τ ≤ τ') (i : I) (s : ∀ j, S j) :
    greatestBR (u τ) i s ≤ greatestBR (u τ') i s := by
  by_contra hlt
  push Not at hlt
  set t := greatestBR (u τ) i s
  set t' := greatestBR (u τ') i s
  have h1 : u τ i (update s i t') ≤ u τ i (update s i t) := greatestBR_isBR (u τ) i s t'
  have h2 := (hp i s t' t hlt.le τ τ' hττ').1 h1
  have hbr : IsBestResponse (u τ') i s t := fun t'' => (greatestBR_isBR (u τ') i s t'').trans h2
  exact absurd (le_greatestBR hbr) (not_le.2 hlt)

/-- Under single crossing in the parameter the least best response rises with `τ`. -/
theorem leastBR_mono_paramSC {u : T → I → (∀ j, S j) → ℝ} (hp : HasParamSingleCrossing u)
    {τ τ' : T} (hττ' : τ ≤ τ') (i : I) (s : ∀ j, S j) :
    leastBR (u τ) i s ≤ leastBR (u τ') i s := by
  by_contra hlt
  push Not at hlt
  set t := leastBR (u τ) i s
  set t' := leastBR (u τ') i s
  have h1 : u τ' i (update s i t) ≤ u τ' i (update s i t') := leastBR_isBR (u τ') i s t
  have h2 : u τ i (update s i t) ≤ u τ i (update s i t') := by
    by_contra h
    push Not at h
    have := (hp i s t' t hlt.le τ τ' hττ').2 h
    linarith
  have hbr : IsBestResponse (u τ) i s t' := fun t'' => (leastBR_isBR (u τ) i s t'').trans h2
  exact absurd (leastBR_le hbr) (not_le.2 hlt)

/-- **Every equilibrium at `τ` lies below the greatest equilibrium at `τ' ≥ τ`** (ordinal
version, Milgrom–Shannon 1994). -/
theorem ordinal_nash_le_greatest_nash [Fintype I] {u : T → I → (∀ j, S j) → ℝ} {τ τ' : T}
    (hu' : HasOrdinalComplements (u τ')) (hp : HasParamSingleCrossing u) (hττ' : τ ≤ τ')
    {s : ∀ j, S j} (hs : IsNash (u τ) s) {sbar : ∀ j, S j}
    (hsbar : IsNash (u τ') sbar ∧ ∀ s', IsNash (u τ') s' → s' ≤ sbar) : s ≤ sbar := by
  obtain ⟨x, hx, hmax⟩ := exists_greatestBR_fixed hu'
  exact (hmax s fun i => (le_greatestBR ((isNash_iff_bestResponse _ s).1 hs i)).trans
    (greatestBR_mono_paramSC hp hττ' i s)).trans (hsbar.2 x hx)

/-- **The least equilibrium at `τ` lies below every equilibrium at `τ' ≥ τ`** (ordinal
version). -/
theorem ordinal_least_nash_le_nash [Fintype I] {u : T → I → (∀ j, S j) → ℝ} {τ τ' : T}
    (hu : HasOrdinalComplements (u τ)) (hp : HasParamSingleCrossing u) (hττ' : τ ≤ τ')
    {s : ∀ j, S j} (hs : IsNash (u τ') s) {sbar : ∀ j, S j}
    (hsbar : IsNash (u τ) sbar ∧ ∀ s', IsNash (u τ) s' → sbar ≤ s') : sbar ≤ s := by
  obtain ⟨x, hx, hmin⟩ := exists_leastBR_fixed hu
  exact (hsbar.2 x hx).trans (hmin s fun i => (leastBR_mono_paramSC hp hττ' i s).trans
    (leastBR_le ((isNash_iff_bestResponse _ s).1 hs i)))

/-- **Monotone greatest equilibrium, ordinal version.** -/
theorem ordinal_greatest_nash_mono [Fintype I] {u : T → I → (∀ j, S j) → ℝ} {τ τ' : T}
    (hu' : HasOrdinalComplements (u τ')) (hp : HasParamSingleCrossing u) (hττ' : τ ≤ τ')
    {s s' : ∀ j, S j} (hs : IsNash (u τ) s ∧ ∀ y, IsNash (u τ) y → y ≤ s)
    (hs' : IsNash (u τ') s' ∧ ∀ y, IsNash (u τ') y → y ≤ s') : s ≤ s' :=
  ordinal_nash_le_greatest_nash hu' hp hττ' hs.1 hs'

/-- **Monotone least equilibrium, ordinal version.** -/
theorem ordinal_least_nash_mono [Fintype I] {u : T → I → (∀ j, S j) → ℝ} {τ τ' : T}
    (hu : HasOrdinalComplements (u τ)) (hp : HasParamSingleCrossing u) (hττ' : τ ≤ τ')
    {s s' : ∀ j, S j} (hs : IsNash (u τ) s ∧ ∀ y, IsNash (u τ) y → s ≤ y)
    (hs' : IsNash (u τ') s' ∧ ∀ y, IsNash (u τ') y → s' ≤ y) : s ≤ s' :=
  ordinal_least_nash_le_nash hu hp hττ' hs'.1 hs

/-- With ordinal complements at every `τ`, the greatest equilibrium is a monotone function of
`τ`. -/
theorem exists_monotone_greatest_nash_ord [Fintype I] {u : T → I → (∀ j, S j) → ℝ}
    (hu : ∀ τ, HasOrdinalComplements (u τ)) (hp : HasParamSingleCrossing u) :
    ∃ sbar : T → ∀ j, S j, Monotone sbar ∧
      ∀ τ, IsNash (u τ) (sbar τ) ∧ ∀ y, IsNash (u τ) y → y ≤ sbar τ := by
  choose sbar hsbar using fun τ => ordinal_greatest_nash (hu τ)
  exact ⟨sbar, fun τ τ' h => ordinal_greatest_nash_mono (hu τ') hp h (hsbar τ) (hsbar τ'),
    hsbar⟩

/-- With ordinal complements at every `τ`, the least equilibrium is a monotone function of
`τ`. -/
theorem exists_monotone_least_nash_ord [Fintype I] {u : T → I → (∀ j, S j) → ℝ}
    (hu : ∀ τ, HasOrdinalComplements (u τ)) (hp : HasParamSingleCrossing u) :
    ∃ sbar : T → ∀ j, S j, Monotone sbar ∧
      ∀ τ, IsNash (u τ) (sbar τ) ∧ ∀ y, IsNash (u τ) y → sbar τ ≤ y := by
  choose sbar hsbar using fun τ => ordinal_least_nash (hu τ)
  exact ⟨sbar, fun τ τ' h => ordinal_least_nash_mono (hu τ) hp h (hsbar τ) (hsbar τ'),
    hsbar⟩

end Param

/-! ### Witnesses -/

/-- A game with increasing differences: payoff `0` if both play `0`, `1` if exactly one player
(either one) plays `1`, `3` if both play `1` (action `1` is strictly dominant). -/
noncomputable def kinkBase (i : Bool) (s : Bool → Bool) : ℝ :=
  (if s i then 1 else 0) + (if s (!i) then 1 else 0) + if s i && s (!i) then 1 else 0

lemma kinkBase_complements : HasStrategicComplements (S := fun _ : Bool => Bool) kinkBase := by
  intro i s s' hss' t t' htt'
  have h1 := hss' true
  have h2 := hss' false
  cases i <;> cases t <;> cases t' <;> simp [kinkBase] at htt' ⊢ <;>
    cases hs : s true <;> cases hs' : s' true <;> cases hf : s false <;>
    cases hf' : s' false <;> simp_all [Bool.le_iff_imp]

/-- A strictly increasing, concave kinked transformation: `φ x = min (10 x) (x / 2 + 19 / 2)`,
so `φ 0 = 0`, `φ 1 = 10`, `φ 3 = 11`. -/
noncomputable def kinkPhi (x : ℝ) : ℝ := min (10 * x) (x / 2 + 19 / 2)

lemma kinkPhi_strictMono : StrictMono kinkPhi := by
  intro a b h
  simp only [kinkPhi, min_def]
  split_ifs <;> linarith

/-- The transformed game `kinkPhi ∘ kinkBase`: the gain from playing `1` falls from
`φ 1 − φ 0 = 10` to `φ 3 − φ 1 = 1` as the other player's action rises. -/
noncomputable def kinkGame (i : Bool) (s : Bool → Bool) : ℝ := kinkPhi (kinkBase i s)

/-- Ordinal complements survive the transformation (`ordinalComplements_comp`)... -/
lemma kinkGame_ordinal : HasOrdinalComplements (S := fun _ : Bool => Bool) kinkGame :=
  ordinalComplements_comp (u := kinkBase)
    (hasOrdinalComplements_of_strategic kinkBase_complements)
    (φ := fun _ => kinkPhi) fun _ => kinkPhi_strictMono

/-- ... but increasing differences do not: they are not preserved by increasing
transformations. -/
lemma kinkGame_not_strategic : ¬ HasStrategicComplements (S := fun _ : Bool => Bool) kinkGame := by
  intro h
  have := h true (fun _ => false) (fun _ => true) (fun _ => by simp) false true (by decide)
  norm_num [kinkGame, kinkBase, kinkPhi, update] at this

/-- A second, simpler separation of the two definitions: playing `1` pays `2`; playing `0`
pays `1` if the other plays `1` and `0` otherwise. The gain from `1` falls from `2` to `1` as
the other player's action rises, so increasing differences fail, but it stays positive, so
single crossing holds. Here `1` is strictly dominant, so single crossing holds trivially: the
example separates the definitions but involves no real strategic interaction. -/
noncomputable def ordGame (i : Bool) (s : Bool → Bool) : ℝ :=
  if s i then 2 else if s (!i) then 1 else 0

lemma ordGame_ordinal : HasOrdinalComplements (S := fun _ : Bool => Bool) ordGame := by
  intro i t t' htt' s s' hss'
  cases t <;> cases t' <;> cases hs : s (!i) <;> cases hs' : s' (!i) <;>
    simp [ordGame, update, hs, hs']

lemma ordGame_not_strategic : ¬ HasStrategicComplements (S := fun _ : Bool => Bool) ordGame := by
  intro h
  have := h true (fun _ => false) (fun j => if j then false else true)
    (fun j => by cases j <;> decide) false true (by decide)
  norm_num [ordGame, update] at this

end Econ
