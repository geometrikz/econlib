/-
# Greatest and least equilibria of games with strategic complements on complete lattices

Milgrom and Shannon (1994), Thm. 12; Vives (1990); Milgrom and Roberts (1990); Topkis (1998),
§4.2. Each player's strategy set is a complete lattice (possibly infinite and multidimensional),
and player `i`'s payoff, as a function `ownPayoff u i a s` of the own strategy `a` and the
profile `s`, is **quasisupermodular** in `a` and has **single crossing** in `(a; s)`
(Milgrom–Shannon's ordinal conditions, `Foundations/MonotoneCSLattice.lean`). The parameter is
the whole profile `s`, but `ownPayoff u i a s` ignores `s i`, so single crossing in `(a; s)` is
exactly single crossing in `(a; s₋ᵢ)`.

* `bestResponse_inf_sup`: best responses rise in the strong set order: if `a` is a best
  response to `s`, `b` to `s' ≥ s`, then `a ⊓ b` is one to `s` and `a ⊔ b` to `s'`.
* `exists_greatest_nash`: if each player's set of best responses contains its supremum (the
  greatest best response exists), there is a **greatest pure Nash equilibrium**, the greatest
  fixed point of the greatest-best-response map (Tarski); dually `exists_least_nash`.
* `nash_le_of_bestResponse_up`, `le_nash_of_bestResponse_up` (Milgrom–Roberts 1990): if best
  responses rise from game `u` to game `u'` in the strong set order, the greatest (least)
  equilibrium rises.
* `nash_le_greatest_nash_param`, `least_nash_le_nash_param` (Milgrom–Roberts 1990, Thm. 6;
  Milgrom–Shannon 1994, Thm. 13): with single crossing in `(a; (s, θ))` the greatest and least
  equilibria are nondecreasing in the parameter `θ`.
* `HasGreatestBR` and `HasLeastBR` hold automatically for finite strategy sets
  (`hasGreatestBR_of_finite`, `hasLeastBR_of_finite`), giving `exists_greatest_least_nash_finite`.
* `coordGame2_*`: a two-player coordination game on `Bool` with exactly two equilibria,
  `(true, true)` and `(false, false)`.
* `capGame_*`: a two-player game on `Fin 3` (best response `min(opponent, 1)`) whose equilibria
  are `(0, 0)` and `(1, 1)`; the greatest equilibrium given by `exists_greatest_least_nash_finite`
  is `(1, 1)`, strictly below the top profile `(2, 2)`.

The existence hypotheses `HasGreatestBR`, `HasLeastBR` replace Milgrom–Shannon's topological
assumptions (compact strategy sets, order upper semicontinuous payoffs), which guarantee them;
for products of complete chains this is derived in `Games/NashZhouUSC.lean`.
`Games/NashLattice.lean` proves the full Zhou theorem (the equilibrium set is a complete lattice)
for finite chains, and `Games/NashZhou.lean` on complete lattices.
-/
module

public import EconLean.Games.Strategic
public import EconLean.Foundations.MonotoneCSLattice
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.SupClosed
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace Econ

open Function

variable {I : Type*} [DecidableEq I] {S : I → Type*}

/-- Player `i`'s payoff from own strategy `a` when the others play as in `s`. -/
def ownPayoff (u : I → (∀ j, S j) → ℝ) (i : I) (a : S i) (s : ∀ j, S j) : ℝ :=
  u i (update s i a)

variable [∀ i, CompleteLattice (S i)]

/-- The greatest best response exists: the supremum of the best responses is one. -/
def HasGreatestBR (u : I → (∀ j, S j) → ℝ) : Prop :=
  ∀ i s, IsBestResponse u i s (sSup {a | IsBestResponse u i s a})

/-- The least best response exists: the infimum of the best responses is one. -/
def HasLeastBR (u : I → (∀ j, S j) → ℝ) : Prop :=
  ∀ i s, IsBestResponse u i s (sInf {a | IsBestResponse u i s a})

/-- **Best responses rise in the strong set order** (Milgrom–Shannon 1994, Thm. 4). -/
theorem bestResponse_inf_sup {u : I → (∀ j, S j) → ℝ} {i : I}
    (hq : QuasiSupermodular (ownPayoff u i)) (hs : SingleCrossingOn (ownPayoff u i))
    {s s' : ∀ j, S j} (h : s ≤ s') {a b : S i} (ha : IsBestResponse u i s a)
    (hb : IsBestResponse u i s' b) :
    IsBestResponse u i s (a ⊓ b) ∧ IsBestResponse u i s' (a ⊔ b) := by
  have h1 : ownPayoff u i b s ≤ ownPayoff u i (a ⊔ b) s := (hq a b s).1 (ha (a ⊓ b))
  have h2 : ownPayoff u i b s' ≤ ownPayoff u i (a ⊔ b) s' :=
    (hs b (a ⊔ b) le_sup_right s s' h).1 h1
  refine ⟨fun t => (ha t).trans ?_, fun t => (hb t).trans h2⟩
  show ownPayoff u i a s ≤ ownPayoff u i (a ⊓ b) s
  by_contra hlt
  push Not at hlt
  have h3 := (hs b (a ⊔ b) le_sup_right s s' h).2 ((hq a b s).2 hlt)
  exact absurd (hb (a ⊔ b)) (not_le.2 h3)

/-- At a fixed profile, quasisupermodularity alone makes the best responses a sublattice. -/
theorem bestResponse_inf_sup_self {u : I → (∀ j, S j) → ℝ} {i : I}
    (hq : QuasiSupermodular (ownPayoff u i)) {s : ∀ j, S j} {a b : S i}
    (ha : IsBestResponse u i s a) (hb : IsBestResponse u i s b) :
    IsBestResponse u i s (a ⊓ b) ∧ IsBestResponse u i s (a ⊔ b) := by
  have h1 : ownPayoff u i b s ≤ ownPayoff u i (a ⊔ b) s := (hq a b s).1 (ha (a ⊓ b))
  refine ⟨fun t => (ha t).trans ?_, fun t => (hb t).trans h1⟩
  show ownPayoff u i a s ≤ ownPayoff u i (a ⊓ b) s
  by_contra hlt
  push Not at hlt
  exact absurd (hb (a ⊔ b)) (not_le.2 ((hq a b s).2 hlt))

/-- The **greatest-best-response map**, monotone under the Milgrom–Shannon conditions given that
greatest best responses exist. -/
noncomputable def greatestBRMap {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hg : HasGreatestBR u) : (∀ j, S j) →o (∀ j, S j) where
  toFun s i := sSup {a | IsBestResponse u i s a}
  monotone' s s' h i := by
    have := (bestResponse_inf_sup (hq i) (hs i) h (hg i s) (hg i s')).2
    exact le_sup_left.trans (le_sSup this)

/-- The **least-best-response map**, monotone under the Milgrom–Shannon conditions given that
least best responses exist. -/
noncomputable def leastBRMap {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hl : HasLeastBR u) : (∀ j, S j) →o (∀ j, S j) where
  toFun s i := sInf {a | IsBestResponse u i s a}
  monotone' s s' h i := by
    have := (bestResponse_inf_sup (hq i) (hs i) h (hl i s) (hl i s')).1
    exact (sInf_le this).trans inf_le_right

/-- **Greatest Nash equilibrium** (Milgrom–Shannon 1994, Thm. 12; Vives 1990). With complete
lattice strategy sets, payoffs quasisupermodular in the own strategy with single crossing in
(own strategy; profile), and greatest best responses, there is a pure Nash equilibrium above
every pure Nash equilibrium. -/
theorem exists_greatest_nash {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hg : HasGreatestBR u) : ∃ x, IsNash u x ∧ ∀ y, IsNash u y → y ≤ x := by
  set G := greatestBRMap hq hs hg
  refine ⟨G.gfp, (isNash_iff_bestResponse u _).2 fun i => ?_, fun y hy => G.le_gfp ?_⟩
  · have e : sSup {a | IsBestResponse u i G.gfp a} = G.gfp i := congrFun G.map_gfp i
    exact e ▸ hg i G.gfp
  · exact fun i => le_sSup ((isNash_iff_bestResponse u y).1 hy i)

/-- **Least Nash equilibrium**, dually. -/
theorem exists_least_nash {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hl : HasLeastBR u) : ∃ x, IsNash u x ∧ ∀ y, IsNash u y → x ≤ y := by
  set L := leastBRMap hq hs hl
  refine ⟨L.lfp, (isNash_iff_bestResponse u _).2 fun i => ?_, fun y hy => L.lfp_le ?_⟩
  · have e : sInf {a | IsBestResponse u i L.lfp a} = L.lfp i := congrFun L.map_lfp i
    exact e ▸ hl i L.lfp
  · exact fun i => sInf_le ((isNash_iff_bestResponse u y).1 hy i)

/-- **Comparative statics of the greatest equilibrium** (Milgrom–Roberts 1990, Thm. 6;
Milgrom–Shannon 1994, Thm. 13). If the best responses in game `u'` are higher than in `u` in the
strong set order (for every profile, `a` best for `u` and `b` best for `u'` give `a ⊔ b` best for
`u'`), then every pure equilibrium of `u`, in particular its greatest one, lies below every
upper bound of the pure equilibria of `u'`, in particular below its greatest one. -/
theorem nash_le_of_bestResponse_up {u u' : I → (∀ j, S j) → ℝ}
    (hq' : ∀ i, QuasiSupermodular (ownPayoff u' i)) (hs' : ∀ i, SingleCrossingOn (ownPayoff u' i))
    (hg' : HasGreatestBR u')
    (hup : ∀ i s a b, IsBestResponse u i s a → IsBestResponse u' i s b →
      IsBestResponse u' i s (a ⊔ b))
    {x x' : ∀ j, S j} (hx : IsNash u x) (hgr : ∀ y, IsNash u' y → y ≤ x') : x ≤ x' := by
  set G := greatestBRMap hq' hs' hg'
  have hxG : x ≤ G x := fun i =>
    le_sup_left.trans (le_sSup (hup i x _ _ ((isNash_iff_bestResponse u x).1 hx i) (hg' i x)))
  refine (G.le_gfp hxG).trans (hgr _ ((isNash_iff_bestResponse u' _).2 fun i => ?_))
  have e : sSup {a | IsBestResponse u' i G.gfp a} = G.gfp i := congrFun G.map_gfp i
  exact e ▸ hg' i G.gfp

/-- **Comparative statics of the least equilibrium**, dually: if best responses in `u'` are higher
than in `u`, every lower bound of the pure equilibria of `u` (in particular its least one) lies
below every pure equilibrium of `u'`. -/
theorem le_nash_of_bestResponse_up {u u' : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i))
    (hl : HasLeastBR u)
    (hup : ∀ i s a b, IsBestResponse u i s a → IsBestResponse u' i s b →
      IsBestResponse u i s (a ⊓ b))
    {x x' : ∀ j, S j} (hx' : IsNash u' x') (hle : ∀ y, IsNash u y → x ≤ y) : x ≤ x' := by
  set L := leastBRMap hq hs hl
  have hxL : L x' ≤ x' := fun i =>
    (sInf_le (hup i x' _ _ (hl i x') ((isNash_iff_bestResponse u' x').1 hx' i))).trans
      inf_le_right
  refine (hle _ ((isNash_iff_bestResponse u _).2 fun i => ?_)).trans (L.lfp_le hxL)
  have e : sInf {a | IsBestResponse u i L.lfp a} = L.lfp i := congrFun L.map_lfp i
  exact e ▸ hl i L.lfp

section Param

variable {Θ : Type*} [Preorder Θ]

/-- The own payoff of player `i` in a parametrized family of games, as a function of the own
strategy and the pair (profile, parameter). -/
def paramPayoff (u : Θ → I → (∀ j, S j) → ℝ) (i : I) (a : S i) (p : (∀ j, S j) × Θ) : ℝ :=
  ownPayoff (u p.2) i a p.1

/-- **Best responses rise with the parameter** (Milgrom–Shannon 1994, Thm. 4): with
quasisupermodularity and single crossing in `(a; (s, θ))`, best responses in `u θ'` are higher
than in `u θ` for `θ ≤ θ'` in the strong set order. -/
theorem bestResponse_inf_sup_param {u : Θ → I → (∀ j, S j) → ℝ} {i : I}
    (hq : QuasiSupermodular (paramPayoff u i)) (hs : SingleCrossingOn (paramPayoff u i))
    {θ θ' : Θ} (h : θ ≤ θ') {s : ∀ j, S j} {a b : S i} (ha : IsBestResponse (u θ) i s a)
    (hb : IsBestResponse (u θ') i s b) :
    IsBestResponse (u θ) i s (a ⊓ b) ∧ IsBestResponse (u θ') i s (a ⊔ b) := by
  have hp : ((s, θ) : (∀ j, S j) × Θ) ≤ (s, θ') := ⟨le_rfl, h⟩
  have h1 : paramPayoff u i b (s, θ) ≤ paramPayoff u i (a ⊔ b) (s, θ) := (hq a b _).1 (ha (a ⊓ b))
  have h2 := (hs b (a ⊔ b) le_sup_right _ _ hp).1 h1
  refine ⟨fun t => (ha t).trans ?_, fun t => (hb t).trans h2⟩
  show paramPayoff u i a (s, θ) ≤ paramPayoff u i (a ⊓ b) (s, θ)
  by_contra hlt
  push Not at hlt
  have h3 := (hs b (a ⊔ b) le_sup_right _ _ hp).2 ((hq a b _).2 hlt)
  exact absurd (hb (a ⊔ b)) (not_le.2 h3)

/-- The parametric conditions give the Milgrom–Shannon conditions for each game `u θ`. -/
theorem conditions_of_param {u : Θ → I → (∀ j, S j) → ℝ} {i : I}
    (hq : QuasiSupermodular (paramPayoff u i)) (hs : SingleCrossingOn (paramPayoff u i))
    (θ : Θ) : QuasiSupermodular (ownPayoff (u θ) i) ∧ SingleCrossingOn (ownPayoff (u θ) i) :=
  ⟨fun a b s => hq a b (s, θ), fun a a' ha s s' h => hs a a' ha (s, θ) (s', θ) ⟨h, le_rfl⟩⟩

/-- **Monotone comparative statics of the greatest equilibrium** (Milgrom–Roberts 1990, Thm. 6;
Milgrom–Shannon 1994, Thm. 13): with quasisupermodularity and single crossing in
`(a; (s, θ))` and greatest best responses, every equilibrium at `θ`, in particular the greatest,
lies below the greatest equilibrium at any `θ' ≥ θ`. -/
theorem nash_le_greatest_nash_param {u : Θ → I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (paramPayoff u i)) (hs : ∀ i, SingleCrossingOn (paramPayoff u i))
    {θ θ' : Θ} (h : θ ≤ θ') (hg' : HasGreatestBR (u θ')) {x x' : ∀ j, S j}
    (hx : IsNash (u θ) x) (hgr : ∀ y, IsNash (u θ') y → y ≤ x') : x ≤ x' :=
  nash_le_of_bestResponse_up (fun i => (conditions_of_param (hq i) (hs i) θ').1)
    (fun i => (conditions_of_param (hq i) (hs i) θ').2) hg'
    (fun i _ _ _ ha hb => (bestResponse_inf_sup_param (hq i) (hs i) h ha hb).2) hx hgr

/-- **Monotone comparative statics of the least equilibrium**, dually. -/
theorem least_nash_le_nash_param {u : Θ → I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (paramPayoff u i)) (hs : ∀ i, SingleCrossingOn (paramPayoff u i))
    {θ θ' : Θ} (h : θ ≤ θ') (hl : HasLeastBR (u θ)) {x x' : ∀ j, S j}
    (hx' : IsNash (u θ') x') (hle : ∀ y, IsNash (u θ) y → x ≤ y) : x ≤ x' :=
  le_nash_of_bestResponse_up (fun i => (conditions_of_param (hq i) (hs i) θ).1)
    (fun i => (conditions_of_param (hq i) (hs i) θ).2) hl
    (fun i _ _ _ ha hb => (bestResponse_inf_sup_param (hq i) (hs i) h ha hb).1) hx' hle

end Param

/-- Best responses exist on a finite strategy set. -/
theorem exists_bestResponse_of_finite [∀ i, Finite (S i)] (u : I → (∀ j, S j) → ℝ) (i : I)
    (s : ∀ j, S j) : ∃ a, IsBestResponse u i s a := by
  obtain ⟨a, ha⟩ := Finite.exists_max fun a : S i => u i (update s i a)
  exact ⟨a, ha⟩

/-- With finite strategy sets the greatest best response exists. -/
theorem hasGreatestBR_of_finite [∀ i, Finite (S i)] {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) : HasGreatestBR u := fun i s => by
  have hc : SupClosed {a | IsBestResponse u i s a} := fun a ha b hb =>
    (bestResponse_inf_sup_self (hq i) ha hb).2
  obtain ⟨a, ha⟩ := exists_bestResponse_of_finite u i s
  exact hc.sSup_mem_of_nonempty (Set.toFinite _) ⟨a, ha⟩ subset_rfl

/-- With finite strategy sets the least best response exists. -/
theorem hasLeastBR_of_finite [∀ i, Finite (S i)] {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) : HasLeastBR u := fun i s => by
  have hc : InfClosed {a | IsBestResponse u i s a} := fun a ha b hb =>
    (bestResponse_inf_sup_self (hq i) ha hb).1
  obtain ⟨a, ha⟩ := exists_bestResponse_of_finite u i s
  exact hc.sInf_mem_of_nonempty (Set.toFinite _) ⟨a, ha⟩ subset_rfl

/-- **Finite lattice games**: under the Milgrom–Shannon conditions alone, the set of pure Nash
equilibria has a greatest and a least element. -/
theorem exists_greatest_least_nash_finite [∀ i, Finite (S i)] {u : I → (∀ j, S j) → ℝ}
    (hq : ∀ i, QuasiSupermodular (ownPayoff u i)) (hs : ∀ i, SingleCrossingOn (ownPayoff u i)) :
    (∃ x, IsNash u x ∧ ∀ y, IsNash u y → y ≤ x) ∧ ∃ x, IsNash u x ∧ ∀ y, IsNash u y → x ≤ y :=
  ⟨exists_greatest_nash hq hs (hasGreatestBR_of_finite hq),
    exists_least_nash hq hs (hasLeastBR_of_finite hq)⟩

/-! ### Witness: two-player coordination on `Bool` -/

/-- Both players get `1` if they choose the same action, else `0`. -/
noncomputable def coordGame2 : Fin 2 → (Fin 2 → Bool) → ℝ := fun _ s =>
  if s 0 = s 1 then 1 else 0

/-- Player `i`'s own payoff in `coordGame2`: `1` iff matching the other player. -/
theorem coordGame2_own (i : Fin 2) (a : Bool) (s : Fin 2 → Bool) :
    ownPayoff coordGame2 i a s = if a = s (1 - i) then 1 else 0 := by
  fin_cases i <;> simp [ownPayoff, coordGame2, update, eq_comm]

theorem coordGame2_conditions :
    (∀ i, QuasiSupermodular (ownPayoff coordGame2 i)) ∧
      ∀ i, SingleCrossingOn (ownPayoff coordGame2 i) := by
  refine ⟨fun i a b s => ?_, fun i a a' ha s s' hs => ?_⟩
  · simp only [coordGame2_own]
    generalize s (1 - i) = p
    cases a <;> cases b <;> cases p <;> norm_num
  · simp only [coordGame2_own]
    have hp : s (1 - i) ≤ s' (1 - i) := hs _
    generalize s (1 - i) = p at hp
    generalize s' (1 - i) = p' at hp
    cases a <;> cases a' <;> cases p <;> cases p' <;> revert ha hp <;> norm_num

/-- The equilibria are exactly `(false, false)` and `(true, true)`. -/
theorem coordGame2_isNash_iff (s : Fin 2 → Bool) : IsNash coordGame2 s ↔ s 0 = s 1 := by
  rw [isNash_iff_bestResponse]
  constructor
  · intro h
    by_contra hne
    have := h 0 (s 1)
    change ownPayoff coordGame2 0 (s 1) s ≤ ownPayoff coordGame2 0 (s 0) s at this
    simp [coordGame2_own, hne] at this
    norm_num at this
  · intro h i t
    change ownPayoff coordGame2 i t s ≤ ownPayoff coordGame2 i (s i) s
    rw [coordGame2_own, coordGame2_own]
    fin_cases i <;> simp [h] <;> split_ifs <;> norm_num

/-! ### Witness: interior extremal equilibrium on `Fin 3` -/

/-- Integer payoff `−(a − min(p, 1))²` of action `a` against opponent action `p`. -/
def capTbl (a p : Fin 3) : ℤ := -((a : ℤ) - min (p : ℤ) 1) ^ 2

/-- A two-player game on `Fin 3`: each player wants to match `min(opponent, 1)`. -/
noncomputable def capGame : Fin 2 → (Fin 2 → Fin 3) → ℝ := fun i s => capTbl (s i) (s (1 - i))

theorem capGame_own (i : Fin 2) (a : Fin 3) (s : Fin 2 → Fin 3) :
    ownPayoff capGame i a s = capTbl a (s (1 - i)) := by
  fin_cases i <;> simp [ownPayoff, capGame, update]

theorem capGame_conditions :
    (∀ i, QuasiSupermodular (ownPayoff capGame i)) ∧
      ∀ i, SingleCrossingOn (ownPayoff capGame i) := by
  refine ⟨fun i => quasiSupermodular_of_linearOrder _, fun i a a' ha s s' hs => ?_⟩
  simp only [capGame_own, Int.cast_le, Int.cast_lt]
  have hp : s (1 - i) ≤ s' (1 - i) := hs _
  generalize s (1 - i) = p at hp
  generalize s' (1 - i) = p' at hp
  revert a a' p p'
  decide

/-- The equilibria of `capGame` are exactly `(0, 0)` and `(1, 1)`. -/
theorem capGame_isNash_iff (s : Fin 2 → Fin 3) :
    IsNash capGame s ↔ s = ![0, 0] ∨ s = ![1, 1] := by
  have e : IsNash capGame s ↔ ∀ i t, capTbl t (s (1 - i)) ≤ capTbl (s i) (s (1 - i)) := by
    refine forall_congr' fun i => forall_congr' fun t => ?_
    have h2 : capGame i s = capTbl (s i) (s (1 - i)) := rfl
    change ownPayoff capGame i t s ≤ capGame i s ↔ _
    rw [capGame_own, h2, Int.cast_le]
  rw [e]
  clear e
  revert s
  decide

/-- The greatest equilibrium of `capGame` is `(1, 1)`, not the top profile `(2, 2)`, and the least
is `(0, 0)`: `exists_greatest_least_nash_finite` locates interior extremal equilibria. -/
theorem capGame_extremal :
    IsNash capGame ![1, 1] ∧ (∀ y, IsNash capGame y → y ≤ ![1, 1]) ∧
      IsNash capGame ![0, 0] ∧ (∀ y, IsNash capGame y → ![0, 0] ≤ y) ∧
      ¬ IsNash capGame ⊤ := by
  refine ⟨(capGame_isNash_iff _).2 (Or.inr rfl), fun y hy => ?_,
    (capGame_isNash_iff _).2 (Or.inl rfl), fun y hy => ?_, fun h => ?_⟩
  · rcases (capGame_isNash_iff y).1 hy with rfl | rfl <;> decide
  · rcases (capGame_isNash_iff y).1 hy with rfl | rfl <;> decide
  · rcases (capGame_isNash_iff _).1 h with h | h <;> exact absurd (congrFun h 0) (by decide)

end Econ
