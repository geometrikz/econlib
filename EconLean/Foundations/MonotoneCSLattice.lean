/-
# Monotone comparative statics on lattices: the Milgrom–Shannon theorem

Milgrom and Shannon (1994), *Monotone Comparative Statics*, Econometrica, Thm. 4. The chain case
is `Foundations/MonotoneCS.lean` and `Foundations/MonotoneCSJoint.lean`; here the choice set `X`
is any lattice (bundles of goods, vectors of actions) and the parameter set `T` any preorder.

* `QuasiSupermodular f`: `f(·, t)` is **quasisupermodular**: if `x` is weakly (strictly) better
  than `x ⊓ y`, then `x ⊔ y` is weakly (strictly) better than `y`.
* `SingleCrossingOn f`: single crossing in `(x; t)` for `x ≤ x'`, `t ≤ t'` (as in
  `SingleCrossing`, for a partial order).
* `LatticeStrongSetLE A B`: Veinott's strong set order with lattice operations, `a ⊓ b ∈ A`,
  `a ⊔ b ∈ B`.
* `milgrom_shannon_lattice` (**Milgrom–Shannon, Thm. 4**): `f` is quasisupermodular and has
  single crossing iff for all finite `S ≤ₛ S'` and `t ≤ t'`,
  `argmax_S f(·, t) ≤ₛ argmax_{S'} f(·, t')`.
* `argmax_sup'_inf'_mono`: on nonempty finite sublattices the greatest and least maximizers are
  nondecreasing in `(t, S)`.
* `quasiSupermodular_of_linearOrder`, `latticeStrongSetLE_iff`, `singleCrossingOn_iff`: on a chain
  every `f` is quasisupermodular and the notions agree with the chain file;
  `milgrom_shannon_joint_of_lattice` rederives the chain theorem `milgrom_shannon_joint`.
* `xorPayoff_not_quasiSupermodular`, `xorPayoff_argmax_not_monotone`: on the square
  `Bool × Bool`, a payoff that is not quasisupermodular has a maximizer set that is not even
  below itself in the strong set order, so the condition has content off chains;
  `topPayoff_quasiSupermodular_singleCrossing` is a positive witness on the same square, and
  `risePayoff_quasiSupermodular_singleCrossing` one whose maximizer moves with the parameter.

`S` and `S'` are any finite sets with `S ≤ₛ S'`, not necessarily sublattices (the paper's
sufficiency proof only uses `x ⊓ y ∈ S`, `x ⊔ y ∈ S'`); the necessity direction only tests
two-point chains, which are sublattices, so nothing is lost.

Choice sets are finite (maximizers exist); infinite choice sets are not formalized.
-/
module

public import EconLean.Foundations.MonotoneCSJoint
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.BooleanAlgebra.Basic

@[expose] public section

namespace Econ

open Finset

section Lattice

variable {X T : Type*} [Lattice X] [Preorder T]

/-- **Quasisupermodularity** of `f(·, t)` in `x` (Milgrom–Shannon 1994). -/
def QuasiSupermodular (f : X → T → ℝ) : Prop :=
  ∀ x y t, (f (x ⊓ y) t ≤ f x t → f y t ≤ f (x ⊔ y) t) ∧
    (f (x ⊓ y) t < f x t → f y t < f (x ⊔ y) t)

/-- **Single crossing** of `f` in `(x; t)` on a partially ordered choice set. -/
def SingleCrossingOn (f : X → T → ℝ) : Prop :=
  ∀ x x', x ≤ x' → ∀ t t', t ≤ t' →
    (f x t ≤ f x' t → f x t' ≤ f x' t') ∧ (f x t < f x' t → f x t' < f x' t')

/-- Veinott's **strong set order** on a lattice: `A ≤ₛ B`. -/
def LatticeStrongSetLE (A B : Finset X) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a ⊓ b ∈ A ∧ a ⊔ b ∈ B

variable [DecidableEq X]

/-- **Milgrom–Shannon theorem on a lattice** (1994, Thm. 4): `f` is quasisupermodular in `x`
and has the single crossing property in `(x; t)` iff for all finite choice sets `S ≤ₛ S'` and
parameters `t ≤ t'`, `argmax_S f(·, t) ≤ₛ argmax_{S'} f(·, t')`. -/
theorem milgrom_shannon_lattice (f : X → T → ℝ) :
    QuasiSupermodular f ∧ SingleCrossingOn f ↔
      ∀ (S S' : Finset X), LatticeStrongSetLE S S' → ∀ t t' : T, t ≤ t' →
        LatticeStrongSetLE (argmaxOn f t S) (argmaxOn f t' S') := by
  constructor
  · rintro ⟨hq, hsc⟩ S S' hSS' t t' htt' a ha b hb
    obtain ⟨haS, ha⟩ := mem_argmaxOn.1 ha
    obtain ⟨hbS, hb⟩ := mem_argmaxOn.1 hb
    obtain ⟨hinf, hsup⟩ := hSS' a haS b hbS
    have h1 : f b t ≤ f (a ⊔ b) t := (hq a b t).1 (ha _ hinf)
    have h2 : f b t' ≤ f (a ⊔ b) t' := (hsc b (a ⊔ b) le_sup_right t t' htt').1 h1
    refine ⟨mem_argmaxOn.2 ⟨hinf, fun y hy => ?_⟩,
      mem_argmaxOn.2 ⟨hsup, fun y hy => (hb y hy).trans h2⟩⟩
    refine (ha y hy).trans (not_lt.1 fun hlt => ?_)
    have h3 := (hsc b (a ⊔ b) le_sup_right t t' htt').2 ((hq a b t).2 hlt)
    exact absurd (hb _ hsup) (not_le.2 h3)
  · intro h
    refine ⟨fun x y t => ?_, fun x x' hxx' t t' htt' => ?_⟩
    · -- `S = {x, x ⊓ y} ≤ₛ S' = {y, x ⊔ y}`.
      have hS : LatticeStrongSetLE ({x, x ⊓ y} : Finset X) {y, x ⊔ y} := by
        intro a ha b hb
        simp only [mem_insert, mem_singleton] at ha hb ⊢
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact ⟨Or.inr rfl, Or.inr rfl⟩
        · exact ⟨Or.inl (inf_sup_self), Or.inr (by simp)⟩
        · exact ⟨Or.inr (by simp), Or.inl (by simp)⟩
        · exact ⟨Or.inr (inf_eq_left.2 (inf_le_left.trans le_sup_left)),
            Or.inr (sup_eq_right.2 (inf_le_left.trans le_sup_left))⟩
      have key := h _ _ hS t t le_rfl
      have hxmax : f (x ⊓ y) t ≤ f x t → x ∈ argmaxOn f t {x, x ⊓ y} := fun hle =>
        mem_argmaxOn.2 ⟨by simp, fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact le_rfl
          · exact hle⟩
      constructor
      · intro hle
        obtain ⟨b, hb⟩ := argmaxOn_nonempty f t (S := ({y, x ⊔ y} : Finset X)) ⟨y, by simp⟩
        have hsup := (key x (hxmax hle) b hb).2
        have hxb : x ⊔ b = x ⊔ y := by
          have hbS := (mem_argmaxOn.1 hb).1
          simp only [mem_insert, mem_singleton] at hbS
          rcases hbS with rfl | rfl
          · rfl
          · simp
        rw [hxb] at hsup
        exact (mem_argmaxOn.1 hsup).2 y (by simp)
      · intro hlt
        by_contra hle
        push Not at hle
        have hy : y ∈ argmaxOn f t {y, x ⊔ y} := mem_argmaxOn.2 ⟨by simp, fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact le_rfl
          · exact hle⟩
        have hinf := (key x (hxmax hlt.le) y hy).1
        exact absurd ((mem_argmaxOn.1 hinf).2 x (by simp)) (not_le.2 hlt)
    · -- `S = S' = {x, x'}` with `x ≤ x'`.
      have hS : LatticeStrongSetLE ({x, x'} : Finset X) {x, x'} := by
        intro a ha b hb
        simp only [mem_insert, mem_singleton] at ha hb ⊢
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · simp
        · simp [inf_eq_left.2 hxx', sup_eq_right.2 hxx']
        · simp [inf_eq_right.2 hxx', sup_eq_left.2 hxx']
        · simp
      have key := h _ _ hS t t' htt'
      have hx'max : f x t ≤ f x' t → x' ∈ argmaxOn f t {x, x'} := fun hle =>
        mem_argmaxOn.2 ⟨by simp, fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hle
          · exact le_rfl⟩
      constructor
      · intro hle
        obtain ⟨b, hb⟩ := argmaxOn_nonempty f t' (S := ({x, x'} : Finset X)) ⟨x, by simp⟩
        have hsup := (key x' (hx'max hle) b hb).2
        have hxb : x' ⊔ b = x' := by
          have hbS := (mem_argmaxOn.1 hb).1
          simp only [mem_insert, mem_singleton] at hbS
          rcases hbS with rfl | rfl
          · exact sup_eq_left.2 hxx'
          · exact sup_idem _
        rw [hxb] at hsup
        exact (mem_argmaxOn.1 hsup).2 x (by simp)
      · intro hlt
        by_contra hle
        push Not at hle
        have hx : x ∈ argmaxOn f t' {x, x'} := mem_argmaxOn.2 ⟨by simp, fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact le_rfl
          · exact hle⟩
        have hinf := (key x' (hx'max hlt.le) x hx).1
        rw [inf_eq_right.2 hxx'] at hinf
        exact absurd ((mem_argmaxOn.1 hinf).2 x' (by simp)) (not_le.2 hlt)

omit [DecidableEq X] in
/-- The join of a nonempty finite set closed under `⊔` lies in it. -/
lemma sup'_mem_of_self {A : Finset X} (hA : LatticeStrongSetLE A A) (hne : A.Nonempty) :
    A.sup' hne id ∈ A :=
  Finset.sup'_mem (A : Set X) (fun x hx y hy => (hA x hx y hy).2) A hne id fun _ h => h

omit [DecidableEq X] in
/-- The meet of a nonempty finite set closed under `⊓` lies in it. -/
lemma inf'_mem_of_self {A : Finset X} (hA : LatticeStrongSetLE A A) (hne : A.Nonempty) :
    A.inf' hne id ∈ A :=
  Finset.inf'_mem (A : Set X) (fun x hx y hy => (hA x hx y hy).1) A hne id fun _ h => h

/-- **Greatest and least maximizers rise** (Milgrom–Shannon 1994, Thm. 4 corollary). For
quasisupermodular `f` with single crossing, nonempty finite sublattices `S ≤ₛ S'` and `t ≤ t'`,
the maximizer sets are nonempty sublattices and their greatest (and least) elements are
nondecreasing. -/
theorem argmax_sup'_inf'_mono {f : X → T → ℝ} (h : QuasiSupermodular f ∧ SingleCrossingOn f)
    {S S' : Finset X} (hS : LatticeStrongSetLE S S) (hS' : LatticeStrongSetLE S' S')
    (hSS' : LatticeStrongSetLE S S') (hne : S.Nonempty) (hne' : S'.Nonempty) {t t' : T}
    (htt' : t ≤ t') :
    (argmaxOn f t S).sup' (argmaxOn_nonempty f t hne) id ≤
        (argmaxOn f t' S').sup' (argmaxOn_nonempty f t' hne') id ∧
      (argmaxOn f t S).inf' (argmaxOn_nonempty f t hne) id ≤
        (argmaxOn f t' S').inf' (argmaxOn_nonempty f t' hne') id := by
  have key := (milgrom_shannon_lattice f).1 h
  have hA := key S S hS t t le_rfl
  have hB := key S' S' hS' t' t' le_rfl
  have hAB := key S S' hSS' t t' htt'
  have ha := sup'_mem_of_self hA (argmaxOn_nonempty f t hne)
  have hb := sup'_mem_of_self hB (argmaxOn_nonempty f t' hne')
  have ha' := inf'_mem_of_self hA (argmaxOn_nonempty f t hne)
  have hb' := inf'_mem_of_self hB (argmaxOn_nonempty f t' hne')
  constructor
  · have := le_sup' (f := id) (hAB _ ha _ hb).2
    exact le_sup_left.trans this
  · have := inf'_le (f := id) (hAB _ ha' _ hb').1
    exact this.trans inf_le_right

end Lattice

section Chain

variable {X T : Type*} [LinearOrder X] [Preorder T]

omit [Preorder T] in
/-- On a chain every function is quasisupermodular. -/
theorem quasiSupermodular_of_linearOrder (f : X → T → ℝ) : QuasiSupermodular f := by
  intro x y t
  rcases le_total x y with h | h
  · simp [inf_eq_left.2 h, sup_eq_right.2 h]
  · simp only [inf_eq_right.2 h, sup_eq_left.2 h]
    exact ⟨id, id⟩

/-- On a chain the lattice strong set order is the chain one. -/
theorem latticeStrongSetLE_iff (A B : Finset X) : LatticeStrongSetLE A B ↔ StrongSetLE A B :=
  Iff.rfl

/-- On a chain the two single crossing notions agree. -/
theorem singleCrossingOn_iff (f : X → T → ℝ) : SingleCrossingOn f ↔ SingleCrossing f :=
  Iff.rfl

/-- The chain theorem `milgrom_shannon_joint` recovered from `milgrom_shannon_lattice`. -/
theorem milgrom_shannon_joint_of_lattice (f : X → T → ℝ) :
    SingleCrossing f ↔
      ∀ (S S' : Finset X), StrongSetLE S S' → ∀ t t' : T, t ≤ t' →
        StrongSetLE (argmaxOn f t S) (argmaxOn f t' S') := by
  have h := milgrom_shannon_lattice f
  simp only [latticeStrongSetLE_iff, singleCrossingOn_iff] at h
  rw [← h]
  exact ⟨fun hs => ⟨quasiSupermodular_of_linearOrder f, hs⟩, And.right⟩

end Chain

/-! ### Off chains quasisupermodularity has content -/

/-- A payoff on the square `Bool × Bool` that rewards exactly one coordinate being `true`. -/
noncomputable def xorPayoff (x : Bool × Bool) (_ : Unit) : ℝ :=
  if x.1 ≠ x.2 then 1 else 0

/-- `xorPayoff` is not quasisupermodular: `(1, 0)` beats `(1, 0) ⊓ (0, 1) = (0, 0)`, but
`(1, 0) ⊔ (0, 1) = (1, 1)` is worse than `(0, 1)`. -/
theorem xorPayoff_not_quasiSupermodular : ¬ QuasiSupermodular xorPayoff := by
  intro h
  have := (h (true, false) (false, true) ()).1
  norm_num [xorPayoff] at this

/-- For `xorPayoff` on the whole square, the maximizers `{(1, 0), (0, 1)}` are not below
themselves in the strong set order, although `univ ≤ₛ univ` holds (the square is a sublattice;
fixed parameter, `S = S'`). -/
theorem xorPayoff_argmax_not_monotone :
    LatticeStrongSetLE (Finset.univ : Finset (Bool × Bool)) Finset.univ ∧
      ¬ LatticeStrongSetLE (argmaxOn xorPayoff () Finset.univ)
        (argmaxOn xorPayoff () Finset.univ) := by
  refine ⟨fun _ _ _ _ => ⟨mem_univ _, mem_univ _⟩, fun h => ?_⟩
  have h1 : (true, false) ∈ argmaxOn xorPayoff () Finset.univ :=
    mem_argmaxOn.2 ⟨mem_univ _, fun y _ => by
      unfold xorPayoff; split_ifs <;> simp_all⟩
  have h2 : (false, true) ∈ argmaxOn xorPayoff () Finset.univ :=
    mem_argmaxOn.2 ⟨mem_univ _, fun y _ => by
      unfold xorPayoff; split_ifs <;> simp_all⟩
  have := (mem_argmaxOn.1 (h _ h1 _ h2).2).2 (true, false) (mem_univ _)
  norm_num [xorPayoff] at this

/-- A quasisupermodular payoff on the (non-chain) square: reward only `(1, 1)`. With a trivial
parameter it also has single crossing, so `milgrom_shannon_lattice` applies off chains. -/
noncomputable def topPayoff (x : Bool × Bool) (_ : Unit) : ℝ :=
  if x = (true, true) then 1 else 0

theorem topPayoff_quasiSupermodular_singleCrossing :
    QuasiSupermodular topPayoff ∧ SingleCrossingOn topPayoff := by
  refine ⟨fun x y t => ?_, fun x x' _ t t' _ => ?_⟩
  · rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> norm_num [topPayoff]
  · exact ⟨id, id⟩

/-- A payoff on the square whose maximizer moves with a `Bool` parameter: at `t = false` only
`(0, 0)` pays, at `t = true` only `(1, 1)` pays. -/
noncomputable def risePayoff (x : Bool × Bool) (t : Bool) : ℝ :=
  if t then (if x = (true, true) then 1 else 0) else (if x = (false, false) then 1 else 0)

/-- `risePayoff` is quasisupermodular with single crossing, and its maximizer on the square
jumps from `(0, 0)` to `(1, 1)` as `t` rises: `milgrom_shannon_lattice` applies with a
non-trivial parameter. -/
theorem risePayoff_quasiSupermodular_singleCrossing :
    QuasiSupermodular risePayoff ∧ SingleCrossingOn risePayoff ∧
      argmaxOn risePayoff false Finset.univ = {(false, false)} ∧
      argmaxOn risePayoff true Finset.univ = {(true, true)} := by
  refine ⟨fun x y t => ?_, fun x x' hx t t' ht => ?_, ?_, ?_⟩
  · rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> cases t <;>
      norm_num [risePayoff]
  · cases t <;> cases t'
    case true.false => exact absurd ht (by decide)
    all_goals rcases x with ⟨_ | _, _ | _⟩ <;> rcases x' with ⟨_ | _, _ | _⟩ <;>
      first
      | (exfalso; revert hx; decide)
      | simp_all [risePayoff]
  · ext y
    rcases y with ⟨_ | _, _ | _⟩ <;> simp [mem_argmaxOn, risePayoff, Prod.forall,
      Bool.forall_bool]
  · ext y
    rcases y with ⟨_ | _, _ | _⟩ <;> simp [mem_argmaxOn, risePayoff, Prod.forall,
      Bool.forall_bool]

end Econ
