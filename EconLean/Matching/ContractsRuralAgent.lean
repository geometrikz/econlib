/-
# The rural hospitals theorem, agent by agent

Hatfield and Milgrom (2005), *Matching with Contracts*, AER, Thm. 8 (rural hospitals theorem);
Roth (1986) for the college admissions special case; McVitie–Wilson (1970) and Gale–Sotomayor
(1985) for the marriage market; Roth–Sotomayor (1990), ch. 5. Setting of `Matching/Contracts`:
aggregate choice functions `cD`, `cH` on a finite set `X` of contracts, each contract naming one
doctor (`doctor : X → D`) and one hospital (`hosp : X → H`).

Agent-level law of aggregate demand (`ChoiceFn.LADFor c owner`): for each agent `a`, the number
of chosen contracts naming `a` does not fall when more contracts are offered. When the aggregate
choice is the union of the agents' own choices (each agent choosing among the contracts naming
her; this separability is not encoded and not needed), it is exactly each agent's own law of
aggregate demand; it implies the aggregate law (`ChoiceFn.LADFor.lad`). Hatfield–Milgrom assume
LAD only for hospitals because their doctors have unit demand; unit-demand choice satisfies it
automatically (`ChoiceFn.unitDemand_ladFor`), so here it is a hypothesis on both sides, which
also covers many-to-many markets.

* `stable_ncard_fiber_eq` (**rural hospitals theorem**, Hatfield–Milgrom Thm. 8): with
  substitutes and IRC on both sides and the agent-level law of aggregate demand on both sides,
  every hospital signs the same number of contracts, and every doctor the same number, in every
  stable allocation.
* `stable_employed_iff`: in particular, a doctor (or hospital) who signs some contract in one
  stable allocation signs some contract in every stable allocation. (Counts are of contracts;
  with unit-demand doctors they are counts of doctors, as in Hatfield–Milgrom and Roth.)
* `ChoiceFn.unitDemand` (each agent keeps her top-ranked contract) satisfies substitutes, IRC and
  the agent-level law; `rhMarket_spec`: a market with two doctors and two hospitals and two
  distinct stable allocations (doctor-preferred and hospital-preferred) satisfying every
  hypothesis.

Not stated: Roth's (1986) clause that an undersubscribed hospital gets the same *set* of doctors
in every stable matching. It needs capacities and responsive preferences, which this abstract
setting does not have, and fails for general substitutable preferences (Martínez, Massó, Neme
and Oviedo 2000). The finiteness assumptions on the agent types are for convenience (only
finitely many agents name a contract).

The proof follows Hatfield–Milgrom: with `Y*` the doctor-optimal (hospital-pessimal) stable
allocation (`doctor_optimal_hospital_pessimal`), every doctor signs at least as many contracts in
`Y*` as in any stable `Y`, every hospital at most as many. Summing over doctors gives
`|Y| ≤ |Y*|`, summing over hospitals `|Y*| ≤ |Y|`, so every per-agent inequality is tight.
-/
module

public import EconLean.Matching.ContractsRural
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Econ

open Set

variable {X : Type*}

/-- **Agent-level law of aggregate demand**: for each agent `a`, offering more contracts never
lowers the number of chosen contracts that name `a` (counted with `Set.ncard`, meaningful for
finitely many contracts). Under separability (not encoded here) it is each agent's own law of
aggregate demand. -/
def ChoiceFn.LADFor {A : Type*} (c : ChoiceFn X) (owner : X → A) : Prop :=
  ∀ a Y Z, Y ⊆ Z → (c.C Y ∩ {x | owner x = a}).ncard ≤ (c.C Z ∩ {x | owner x = a}).ncard

/-- Counting a finite set agent by agent. -/
theorem sum_ncard_fiber [Fintype X] {A : Type*} [Fintype A] [DecidableEq A] (f : X → A)
    (Y : Set X) : ∑ a, (Y ∩ {x | f x = a}).ncard = Y.ncard := by
  classical
  simp only [Set.ncard_eq_toFinset_card']
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ => congrArg Finset.card ?_
  ext x
  simp

/-- The agent-level law implies the aggregate law. -/
theorem ChoiceFn.LADFor.lad [Fintype X] {A : Type*} [Fintype A] [DecidableEq A] {c : ChoiceFn X}
    {owner : X → A} (h : c.LADFor owner) : c.LAD := fun Y Z hYZ => by
  rw [← sum_ncard_fiber owner (c.C Y), ← sum_ncard_fiber owner (c.C Z)]
  exact Finset.sum_le_sum fun a _ => h a Y Z hYZ

variable {cD cH : ChoiceFn X} {D H : Type*}

/-- **Rural hospitals theorem** (Hatfield–Milgrom 2005, Thm. 8): with finitely many contracts,
substitutes and IRC on both sides, and the agent-level law of aggregate demand on both sides,
each hospital and each doctor signs the same number of contracts in all stable allocations. -/
theorem stable_ncard_fiber_eq [Fintype X] [Fintype D] [DecidableEq D] [Fintype H]
    [DecidableEq H] {doctor : X → D} {hosp : X → H} (hsD : cD.Substitutes)
    (hsH : cH.Substitutes) (hiD : cD.IRC) (hiH : cH.IRC) (hlD : cD.LADFor doctor)
    (hlH : cH.LADFor hosp) {Y Y' : Set X} (hY : IsStableAlloc cD cH Y)
    (hY' : IsStableAlloc cD cH Y') :
    (∀ h, (Y ∩ {x | hosp x = h}).ncard = (Y' ∩ {x | hosp x = h}).ncard) ∧
      ∀ d, (Y ∩ {x | doctor x = d}).ncard = (Y' ∩ {x | doctor x = d}).ncard := by
  obtain ⟨Ys, hYs, hopt⟩ := doctor_optimal_hospital_pessimal hsD hsH hiD hiH
  have key : ∀ Z, IsStableAlloc cD cH Z →
      (∀ h, (Z ∩ {x | hosp x = h}).ncard = (Ys ∩ {x | hosp x = h}).ncard) ∧
        ∀ d, (Z ∩ {x | doctor x = d}).ncard = (Ys ∩ {x | doctor x = d}).ncard := by
    intro Z hZ
    obtain ⟨hD, hH⟩ := hopt Z hZ
    -- doctors: `Z_d ≤ Y*_d`; hospitals: `Y*_h ≤ Z_h`
    have hd : ∀ d, (Z ∩ {x | doctor x = d}).ncard ≤ (Ys ∩ {x | doctor x = d}).ncard := fun d => by
      have := hlD d Z (Ys ∪ Z) subset_union_right
      rwa [hZ.1, hD] at this
    have hh : ∀ h, (Ys ∩ {x | hosp x = h}).ncard ≤ (Z ∩ {x | hosp x = h}).ncard := fun h => by
      have := hlH h Ys (Ys ∪ Z) subset_union_left
      rwa [hYs.2.1, hH] at this
    have sd := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => hd d
    have sh := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) => hh h
    rw [sum_ncard_fiber, sum_ncard_fiber] at sd sh
    have eD : ∑ d, (Z ∩ {x | doctor x = d}).ncard = ∑ d, (Ys ∩ {x | doctor x = d}).ncard := by
      rw [sum_ncard_fiber, sum_ncard_fiber]; omega
    have eH : ∑ h, (Ys ∩ {x | hosp x = h}).ncard = ∑ h, (Z ∩ {x | hosp x = h}).ncard := by
      rw [sum_ncard_fiber, sum_ncard_fiber]; omega
    refine ⟨fun h => ?_, fun d => ?_⟩
    · exact ((Finset.sum_eq_sum_iff_of_le fun h _ => hh h).1 eH h (Finset.mem_univ h)).symm
    · exact (Finset.sum_eq_sum_iff_of_le fun d _ => hd d).1 eD d (Finset.mem_univ d)
  obtain ⟨k1, k2⟩ := key Y hY
  obtain ⟨k1', k2'⟩ := key Y' hY'
  exact ⟨fun h => (k1 h).trans (k1' h).symm, fun d => (k2 d).trans (k2' d).symm⟩

/-- Some contract in `Z` names `a` iff `Z` has a positive number of contracts naming `a`. -/
theorem exists_mem_iff_ncard_pos [Finite X] {A : Type*} (Z : Set X) (f : X → A) (a : A) :
    (∃ x ∈ Z, f x = a) ↔ 0 < (Z ∩ {x | f x = a}).ncard := by
  rw [Set.ncard_pos (Set.toFinite _)]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩⟩

/-- **Employment is the same in all stable allocations**: a doctor signs some contract in one
stable allocation iff she does in another, and likewise for hospitals. -/
theorem stable_employed_iff [Fintype X] [Fintype D] [DecidableEq D] [Fintype H]
    [DecidableEq H] {doctor : X → D} {hosp : X → H} (hsD : cD.Substitutes)
    (hsH : cH.Substitutes) (hiD : cD.IRC) (hiH : cH.IRC) (hlD : cD.LADFor doctor)
    (hlH : cH.LADFor hosp) {Y Y' : Set X} (hY : IsStableAlloc cD cH Y)
    (hY' : IsStableAlloc cD cH Y') :
    (∀ h, (∃ x ∈ Y, hosp x = h) ↔ ∃ x ∈ Y', hosp x = h) ∧
      ∀ d, (∃ x ∈ Y, doctor x = d) ↔ ∃ x ∈ Y', doctor x = d := by
  obtain ⟨e1, e2⟩ := stable_ncard_fiber_eq hsD hsH hiD hiH hlD hlH hY hY'
  exact ⟨fun h => by rw [exists_mem_iff_ncard_pos Y hosp h, exists_mem_iff_ncard_pos Y' hosp h,
      e1 h],
    fun d => by rw [exists_mem_iff_ncard_pos Y doctor d, exists_mem_iff_ncard_pos Y' doctor d,
      e2 d]⟩

/-! ### Witnesses for the hypotheses -/

/-- Accepting everything satisfies the agent-level law for any assignment of owners. -/
theorem ChoiceFn.all_ladFor [Finite X] {A : Type*} (owner : X → A) :
    (ChoiceFn.all : ChoiceFn X).LADFor owner := fun a Y Z hYZ => by
  simp only [ChoiceFn.all]
  exact ncard_le_ncard (inter_subset_inter_left _ hYZ) (Set.toFinite _)

/-- With a single agent on a side, the agent-level law is the aggregate law. -/
theorem ChoiceFn.ladFor_const_iff {A : Type*} (c : ChoiceFn X) (a₀ : A) :
    c.LADFor (fun _ => a₀) ↔ c.LAD := by
  constructor
  · intro h Y Z hYZ
    simpa using h a₀ Y Z hYZ
  · intro h a Y Z hYZ
    by_cases ha : a₀ = a
    · simpa [ha] using h Y Z hYZ
    · simp [ha]

/-! ### Unit demand, and a market with two stable allocations -/

/-- **Unit demand by ranking**: each agent (`owner`) keeps her highest-ranked (`rank`) contract
among those offered to her, and the aggregate choice is the union over agents. -/
def ChoiceFn.unitDemand {A : Type*} (owner : X → A) (rank : X → ℕ) : ChoiceFn X where
  C Y := {x | x ∈ Y ∧ ∀ y ∈ Y, owner y = owner x → rank y ≤ rank x}
  sub _ _ hx := hx.1

/-- Unit-demand choice satisfies substitutes. -/
theorem ChoiceFn.unitDemand_substitutes {A : Type*} (owner : X → A) (rank : X → ℕ) :
    (ChoiceFn.unitDemand owner rank).Substitutes := by
  intro Y Z hYZ x hx
  simp only [ChoiceFn.R, ChoiceFn.unitDemand, mem_sdiff, mem_ofPred_eq, not_and, not_forall,
    not_le] at hx ⊢
  obtain ⟨hxY, h⟩ := hx
  obtain ⟨y, hy, ho, hr⟩ := h hxY
  exact ⟨hYZ hxY, fun _ => ⟨y, hYZ hy, ho, hr⟩⟩

/-- With finitely many contracts, every agent who is offered a contract has a top one. -/
theorem ChoiceFn.exists_top [Finite X] {A : Type*} (owner : X → A) (rank : X → ℕ) {Z : Set X}
    {x : X} (hx : x ∈ Z) : ∃ z ∈ Z, owner z = owner x ∧ rank x ≤ rank z ∧
      ∀ y ∈ Z, owner y = owner x → rank y ≤ rank z := by
  obtain ⟨z, ⟨hzZ, hzo⟩, hzmax⟩ := (Set.toFinite {y | y ∈ Z ∧ owner y = owner x}).exists_maximalFor
    rank _ ⟨x, hx, rfl⟩
  refine ⟨z, hzZ, hzo, ?_, fun y hy hyo => ?_⟩
  · by_contra h; push Not at h; exact absurd (hzmax ⟨hx, rfl⟩ h.le) (by omega)
  · by_contra h; push Not at h; exact absurd (hzmax ⟨hy, hyo⟩ h.le) (by omega)

/-- Unit-demand choice satisfies the irrelevance of rejected contracts. -/
theorem ChoiceFn.unitDemand_irc [Finite X] {A : Type*} (owner : X → A) (rank : X → ℕ) :
    (ChoiceFn.unitDemand owner rank).IRC := by
  intro Y Z hZ hYZ
  ext x
  simp only [ChoiceFn.unitDemand, mem_ofPred_eq] at hZ ⊢
  constructor
  · rintro ⟨hxY, hmax⟩
    refine ⟨hYZ hxY, fun y hy hyo => ?_⟩
    obtain ⟨z, hzZ, hzo, -, hzmax⟩ := ChoiceFn.exists_top owner rank hy
    have hzY : z ∈ Y := hZ ⟨hzZ, fun w hw hwo => hzmax w hw (hwo.trans hzo)⟩
    exact (hzmax y hy rfl).trans (hmax z hzY (hzo.trans hyo))
  · rintro ⟨hxZ, hmax⟩
    exact ⟨hZ ⟨hxZ, hmax⟩, fun y hy => hmax y (hYZ hy)⟩

/-- Unit-demand choice satisfies the agent-level law of aggregate demand, when ranks are strict
within each agent. -/
theorem ChoiceFn.unitDemand_ladFor [Finite X] {A : Type*} (owner : X → A) (rank : X → ℕ)
    (hrank : ∀ x y, owner x = owner y → rank x = rank y → x = y) :
    (ChoiceFn.unitDemand owner rank).LADFor owner := by
  intro a Y Z hYZ
  simp only [ChoiceFn.unitDemand]
  -- at most one chosen contract per agent
  have hle : ((ChoiceFn.unitDemand owner rank).C Y ∩ {x | owner x = a}).ncard ≤ 1 := by
    refine (ncard_le_one_iff (Set.toFinite _)).2 fun hx hy => ?_
    obtain ⟨⟨hxY, hxm⟩, hxa⟩ := hx
    obtain ⟨⟨hyY, hym⟩, hya⟩ := hy
    exact hrank _ _ (hxa.trans hya.symm)
      (le_antisymm (hym _ hxY (hxa.trans hya.symm)) (hxm _ hyY (hya.trans hxa.symm)))
  rcases Nat.lt_or_ge 0 ((ChoiceFn.unitDemand owner rank).C Y ∩ {x | owner x = a}).ncard
    with hpos | h0
  · obtain ⟨x, ⟨hxY, -⟩, hxa⟩ := (ncard_pos (Set.toFinite _)).1 hpos
    obtain ⟨z, hzZ, hzo, -, hzmax⟩ := ChoiceFn.exists_top owner rank (hYZ hxY)
    have : 0 < ((ChoiceFn.unitDemand owner rank).C Z ∩ {x | owner x = a}).ncard :=
      (ncard_pos (Set.toFinite _)).2 ⟨z, ⟨hzZ, fun y hy hyo => hzmax y hy (hyo.trans hzo)⟩,
        hzo.trans hxa⟩
    exact hle.trans this
  · exact h0.trans (Nat.zero_le _)

/-- Two doctors (`false`, `true`) and two hospitals; contract `(d, h)`. Doctor `d` ranks hospital
`d` first; hospital `h` ranks doctor `!h` first. -/
def rhDoctorRank (x : Bool × Bool) : ℕ := if x.1 = x.2 then 1 else 0

/-- Hospital ranks in the two-by-two market. -/
def rhHospRank (x : Bool × Bool) : ℕ := if x.1 = x.2 then 0 else 1

/-- **A market with two distinct stable allocations satisfying every hypothesis**: the
doctor-preferred allocation `{(d, h) | d = h}` and the hospital-preferred allocation
`{(d, h) | d ≠ h}` are both stable, and unit-demand choice on both sides satisfies substitutes,
IRC and the agent-level law of aggregate demand. -/
theorem rhMarket_spec :
    let cD := ChoiceFn.unitDemand Prod.fst rhDoctorRank
    let cH := ChoiceFn.unitDemand Prod.snd rhHospRank
    cD.Substitutes ∧ cH.Substitutes ∧ cD.IRC ∧ cH.IRC ∧ cD.LADFor Prod.fst ∧
      cH.LADFor Prod.snd ∧ IsStableAlloc cD cH {x | x.1 = x.2} ∧
      IsStableAlloc cD cH {x | x.1 ≠ x.2} ∧ {x : Bool × Bool | x.1 = x.2} ≠ {x | x.1 ≠ x.2} := by
  intro cD cH
  have hD : ∀ x y : Bool × Bool, x.1 = y.1 → rhDoctorRank x = rhDoctorRank y → x = y := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h1 h2
    simp only at h1; subst h1
    cases a <;> cases b <;> cases d <;> simp_all [rhDoctorRank]
  have hH : ∀ x y : Bool × Bool, x.2 = y.2 → rhHospRank x = rhHospRank y → x = y := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h1 h2
    simp only at h1; subst h1
    cases a <;> cases b <;> cases c <;> simp_all [rhHospRank]
  refine ⟨ChoiceFn.unitDemand_substitutes _ _, ChoiceFn.unitDemand_substitutes _ _,
    ChoiceFn.unitDemand_irc _ _, ChoiceFn.unitDemand_irc _ _,
    ChoiceFn.unitDemand_ladFor _ _ hD, ChoiceFn.unitDemand_ladFor _ _ hH, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · ext ⟨a, b⟩
      simp only [cD, ChoiceFn.unitDemand, mem_ofPred_eq, and_iff_left_iff_imp]
      rintro rfl ⟨c, d⟩ hcd hca
      simp only at hcd hca; subst hca; subst hcd; exact le_rfl
    · ext ⟨a, b⟩
      simp only [cH, ChoiceFn.unitDemand, mem_ofPred_eq, and_iff_left_iff_imp]
      rintro rfl ⟨c, d⟩ hcd hca
      simp only at hcd hca; subst hca; subst hcd; exact le_rfl
    · rintro Z ⟨z, hz⟩ hdis hZD -
      have hz1 : z.1 ≠ z.2 := fun h => disjoint_left.1 hdis hz h
      have := (hZD hz).2 (z.1, z.1) (Or.inl rfl) rfl
      simp [rhDoctorRank, hz1] at this
  · refine ⟨?_, ?_, ?_⟩
    · ext ⟨a, b⟩
      simp only [cD, ChoiceFn.unitDemand, mem_ofPred_eq, and_iff_left_iff_imp]
      intro hab ⟨c, d⟩ hcd hca
      simp only at hcd hca hab
      clear hD hH
      revert hab hcd hca
      cases a <;> cases b <;> cases c <;> cases d <;> simp [rhDoctorRank]
    · ext ⟨a, b⟩
      simp only [cH, ChoiceFn.unitDemand, mem_ofPred_eq, and_iff_left_iff_imp]
      intro hab ⟨c, d⟩ hcd hcb
      simp only at hcd hcb hab
      clear hD hH
      revert hab hcd hcb
      cases a <;> cases b <;> cases c <;> cases d <;> simp [rhHospRank]
    · rintro Z ⟨z, hz⟩ hdis - hZH
      have hz1 : z.1 = z.2 := by
        by_contra h; exact disjoint_left.1 hdis hz h
      have := (hZH hz).2 (!z.2, z.2) (Or.inl (by cases z.2 <;> simp)) rfl
      simp [rhHospRank, hz1] at this
  · intro h
    have := congrArg (fun S : Set (Bool × Bool) => (false, false) ∈ S) h
    simp at this

end Econ
