/-
# Matching with contracts: opposition of interests and the rural hospitals theorem

Hatfield and Milgrom (2005), *Matching with Contracts*, AER (the rural hospitals theorem under
the law of aggregate demand); Fleiner (2003); Hatfield and Kominers (2017). Abstract two-sided
setting of `Matching/Contracts`: each side is one aggregate choice function satisfying
substitutes and the irrelevance of rejected contracts (IRC).

* `doctor_optimal_hospital_pessimal` (**opposition of interests**): the doctor-optimal stable
  allocation `Y*` is the worst stable allocation for the hospitals: for every stable `Y`, the
  doctors choose `Y*` from `Y* ∪ Y` and the hospitals choose `Y`.
* `hospital_optimal_doctor_pessimal`: symmetrically for the hospital-optimal allocation.
* `stable_ncard_eq` (**rural hospitals theorem**, aggregate form): if both sides' choice functions
  satisfy the **law of aggregate demand** (`LAD`: choosing from a larger set never selects
  fewer contracts), all stable allocations contain the same number of contracts.

With unit-demand doctors (which satisfy LAD automatically) and hospitals satisfying LAD this is
the aggregate content of Hatfield–Milgrom's rural hospitals theorem. (With finitely many
contracts, substitutes and LAD already imply IRC, Aygün–Sönmez 2013; IRC is kept as a
hypothesis to match the rest of the development.) The per-agent statement (each hospital signs
the same number of contracts, each doctor is employed in every stable allocation or in none)
needs per-agent choice functions, which this abstract setting does not encode.
-/
module

public import EconLean.Matching.ContractsLattice
public import Mathlib.Data.Set.Card

@[expose] public section

namespace Econ

open Set OrderDual

variable {X : Type*} {cD cH : ChoiceFn X}

/-- **Opposition of interests** (Hatfield–Milgrom 2005): there is a stable allocation `Y*` such
that for every stable allocation `Y` the doctors choose `Y*` from `Y* ∪ Y` (it is
doctor-optimal) while the hospitals choose `Y` (it is hospital-pessimal). Optimality is in the
aggregate revealed-preference sense of the choice functions. -/
theorem doctor_optimal_hospital_pessimal (hsD : cD.Substitutes) (hsH : cH.Substitutes)
    (hiD : cD.IRC) (hiH : cH.IRC) :
    ∃ Ystar, IsStableAlloc cD cH Ystar ∧
      ∀ Y, IsStableAlloc cD cH Y → cD.C (Ystar ∪ Y) = Ystar ∧ cH.C (Ystar ∪ Y) = Y := by
  set f := hmOrderHom hsD hsH
  set p := OrderHom.gfp f
  have hfix : hmMap cD cH (p.1, ofDual p.2) = (p.1, ofDual p.2) := f.map_gfp
  refine ⟨p.1 ∩ ofDual p.2, hm_fixedPoint_stable hsD hsH hiD hiH hfix, fun Y hY => ?_⟩
  obtain ⟨hfixY, hinterY⟩ := stable_isFixedPoint hsD hsH hiD hiH hY
  have hle : ((stableXD cD cH Y, toDual (stableXH cH Y)) : Set X × (Set X)ᵒᵈ) ≤ p :=
    OrderHom.le_gfp f (le_of_eq (congrArg (fun q : Set X × Set X => (q.1, toDual q.2))
      hfixY).symm)
  have hYp : Y ⊆ p.1 := hinterY ▸ inter_subset_left.trans hle.1
  have hC := hmFix_chooseD hfix
  refine ⟨(hiD _ _ (hC ▸ subset_union_left) (union_subset inter_subset_left hYp)).trans hC, ?_⟩
  -- the hospitals' set of the greatest fixed point is the smallest
  have hpH : ofDual p.2 ⊆ stableXH cH Y := hle.2
  have hCH := hmFix_chooseH hfixY
  rw [hinterY] at hCH
  have hYH : Y ⊆ stableXH cH Y := subset_union_left
  exact (hiH _ _ (by rw [hCH]; exact subset_union_right)
    (union_subset (inter_subset_right.trans hpH) hYH)).trans hCH

/-- **Opposition of interests**, hospital side: the hospital-optimal stable allocation is the
worst stable allocation for the doctors. -/
theorem hospital_optimal_doctor_pessimal (hsD : cD.Substitutes) (hsH : cH.Substitutes)
    (hiD : cD.IRC) (hiH : cH.IRC) :
    ∃ Ystar, IsStableAlloc cD cH Ystar ∧
      ∀ Y, IsStableAlloc cD cH Y → cH.C (Ystar ∪ Y) = Ystar ∧ cD.C (Ystar ∪ Y) = Y := by
  set f := hmOrderHom hsD hsH
  set p := OrderHom.lfp f
  have hfix : hmMap cD cH (p.1, ofDual p.2) = (p.1, ofDual p.2) := f.map_lfp
  refine ⟨p.1 ∩ ofDual p.2, hm_fixedPoint_stable hsD hsH hiD hiH hfix, fun Y hY => ?_⟩
  obtain ⟨hfixY, hinterY⟩ := stable_isFixedPoint hsD hsH hiD hiH hY
  have hle : p ≤ ((stableXD cD cH Y, toDual (stableXH cH Y)) : Set X × (Set X)ᵒᵈ) :=
    OrderHom.lfp_le f (le_of_eq (congrArg (fun q : Set X × Set X => (q.1, toDual q.2))
      hfixY))
  have hYp : Y ⊆ ofDual p.2 := hinterY ▸ inter_subset_right.trans hle.2
  have hC := hmFix_chooseH hfix
  refine ⟨(hiH _ _ (hC ▸ subset_union_left) (union_subset inter_subset_right hYp)).trans hC, ?_⟩
  have hpD : p.1 ⊆ stableXD cD cH Y := hle.1
  have hCD := hmFix_chooseD hfixY
  rw [hinterY] at hCD
  have hYD : Y ⊆ stableXD cD cH Y := subset_union_left
  exact (hiD _ _ (by rw [hCD]; exact subset_union_right)
    (union_subset (inter_subset_left.trans hpD) hYD)).trans hCD

/-- The **law of aggregate demand** (Hatfield–Milgrom 2005): choosing from a larger set never
selects fewer contracts. Counted with `Set.ncard`, which is `0` on infinite sets, so this is
meaningful only for finitely many contracts, as assumed in `stable_ncard_eq`. -/
def ChoiceFn.LAD (c : ChoiceFn X) : Prop :=
  ∀ Y Z, Y ⊆ Z → (c.C Y).ncard ≤ (c.C Z).ncard

/-- **Rural hospitals theorem** (aggregate form of Hatfield–Milgrom 2005; in this
two-sided abstract form, cf. Alkan 2002, Fleiner 2003, Hatfield–Kominers 2017): with finitely
many contracts, substitutes and IRC on both sides, and the law of aggregate demand on both sides,
every stable allocation contains the same number of contracts. -/
theorem stable_ncard_eq [Finite X] (hsD : cD.Substitutes) (hsH : cH.Substitutes)
    (hiD : cD.IRC) (hiH : cH.IRC) (hlD : cD.LAD) (hlH : cH.LAD) {Y Y' : Set X}
    (hY : IsStableAlloc cD cH Y) (hY' : IsStableAlloc cD cH Y') : Y.ncard = Y'.ncard := by
  obtain ⟨Ys, hYs, hopt⟩ := doctor_optimal_hospital_pessimal hsD hsH hiD hiH
  have key : ∀ Z, IsStableAlloc cD cH Z → Z.ncard = Ys.ncard := by
    intro Z hZ
    obtain ⟨hD, hH⟩ := hopt Z hZ
    have h1 := hlD Z (Ys ∪ Z) subset_union_right
    have h2 := hlH Ys (Ys ∪ Z) subset_union_left
    rw [hZ.1, hD] at h1
    rw [hYs.2.1, hH] at h2
    omega
  rw [key Y hY, key Y' hY']

/-! ### Witness: two stable allocations -/

/-- Two contracts; doctors prefer contract `true`, hospitals prefer `false`. Both singletons
are stable, the doctors pick `{true}` and the hospitals `{false}` from their union, and the
law of aggregate demand holds on both sides. -/
example : IsStableAlloc (ChoiceFn.top true) (ChoiceFn.top false) {true} ∧
    IsStableAlloc (ChoiceFn.top true) (ChoiceFn.top false) {false} ∧
    (ChoiceFn.top true).C ({true} ∪ {false}) = {true} ∧
    (ChoiceFn.top false).C ({true} ∪ {false}) = {false} ∧
    (ChoiceFn.top true).LAD ∧ (ChoiceFn.top false).LAD := by
  classical
  have lad : ∀ b : Bool, (ChoiceFn.top b).LAD := by
    intro b Y Z hYZ
    simp only [ChoiceFn.top]
    by_cases hY : b ∈ Y
    · simp only [hY, hYZ hY, ↓reduceIte, le_refl]
    · simp only [hY, ↓reduceIte]
      have hYs : Y ⊆ {!b} := fun x hx => by
        have : x ≠ b := fun h => hY (h ▸ hx)
        cases x <;> cases b <;> simp_all
      by_cases hZ : b ∈ Z
      · simp only [hZ, ↓reduceIte, ncard_singleton]
        exact (ncard_le_ncard hYs).trans (by simp)
      · simp only [hZ, ↓reduceIte]; exact ncard_le_ncard hYZ
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, lad true, lad false⟩
  · simp [ChoiceFn.top]
  · simp [ChoiceFn.top]
  · rintro Z ⟨z, hz⟩ hdis hsub -
    have hz' := hsub hz
    simp only [ChoiceFn.top, mem_union, mem_singleton_iff, true_or, ↓reduceIte] at hz'
    exact disjoint_left.1 hdis hz (by simp [hz'])
  · simp [ChoiceFn.top]
  · simp [ChoiceFn.top]
  · rintro Z ⟨z, hz⟩ hdis - hsub
    have hz' := hsub hz
    simp only [ChoiceFn.top, mem_union, mem_singleton_iff, true_or, ↓reduceIte] at hz'
    exact disjoint_left.1 hdis hz (by simp [hz'])
  · simp [ChoiceFn.top]
  · simp [ChoiceFn.top]

end Econ
