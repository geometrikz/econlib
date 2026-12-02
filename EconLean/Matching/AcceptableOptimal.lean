/-
# Men-optimal and women-optimal stable matchings with unacceptable partners

Gale and Shapley (1962), Thm. 2; Knuth (1976) (opposition of interests); Roth and Sotomayor
(1990), §2.4. Setting of `Matching/Acceptable`: utilities strict over acceptable
partners, staying single worth `0`. The orders are `MenPrefers` (`Matching/StableLattice`) and
`WomenPrefers` (`Matching/StableLatticeDual`): every man (woman) matched under `ν` is matched
under `μ` to a partner at least as good.

* `exists_accStable_menOptimal`: there is a stable matching that every man weakly prefers to every
  stable matching (**men-optimal**), and that every woman finds weakly worse than every stable
  matching (**women-pessimal**, opposition of interests).
* `exists_accStable_womenOptimal`: dually, a women-optimal, men-pessimal stable matching.
* `womenPrefers_of_menPrefers` (**opposition of interests**, Knuth 1976; Roth–Sotomayor
  §2.4): if all men weakly prefer the stable `μ` to the stable `ν`, all women weakly prefer
  `ν` to `μ`.
* `accStable_menOptimal_unique`, `accStable_womenOptimal_unique`: the optimal stable matchings are
  unique; `womenPessimal_of_menOptimal`: any men-optimal stable matching is women-pessimal.
* `daMatching_accMenOptimal`: on markets where everybody is acceptable, men-proposing deferred
  acceptance computes the men-optimal stable matching.
* `roth_menOptimal`: in Roth's `3 × 3` market (`Matching/StableImpossibility`) the men-optimal
  stable matching is the one deferred acceptance computes, `rothMenOpt`, and the women-optimal
  one is `rothWomenOpt`; they differ.

The proof transfers Hatfield–Milgrom's doctor-optimal (hospital-pessimal) stable allocation
(`doctor_optimal_hospital_pessimal`) through the bridge of `Matching/Acceptable`: if the men
choose `Y*` from `Y* ∪ Y`, every man's best contract in `Y* ∪ Y` lies in `Y*`.

Not formalized: a deferred acceptance algorithm with unacceptable partners computing these
matchings, and the lattice of stable matchings with unacceptable partners.
-/
module

public import EconLean.Matching.Acceptable
public import EconLean.Matching.StableLatticeDual

@[expose] public section

namespace Econ

open Function

variable {M W : Type*} [Fintype M] [Fintype W] {um : M → W → ℝ} {uw : W → M → ℝ}

/-- If the men choose `A` from `A ∪ B`, every contract in `B` is matched, for its man, by a
contract in `A` that he likes at least as much. -/
theorem exists_accD_ge {A B : Set (AccPair um uw)} (h : (accD um uw).C (A ∪ B) = A)
    {y : AccPair um uw} (hy : y ∈ B) :
    ∃ z ∈ A, z.1.1 = y.1.1 ∧ um y.1.1 y.1.2 ≤ um y.1.1 z.1.2 := by
  obtain ⟨z, hz, hzo, hyz, hzmax⟩ := ChoiceFn.exists_top (fun x : AccPair um uw => x.1.1)
    (fun x => lowerCard (um x.1.1) x.1.2) (Set.mem_union_right A hy)
  have hzC : z ∈ (accD um uw).C (A ∪ B) := ⟨hz, fun y' hy' ho => hzmax y' hy' (ho.trans hzo)⟩
  rw [h] at hzC
  rw [hzo] at hyz
  exact ⟨z, hzC, hzo, lowerCard_le_iff.1 hyz⟩

/-- If the women choose `A` from `A ∪ B`, every contract in `B` is matched, for its woman, by a
contract in `A` that she likes at least as much. -/
theorem exists_accH_ge {A B : Set (AccPair um uw)} (h : (accH um uw).C (A ∪ B) = A)
    {y : AccPair um uw} (hy : y ∈ B) :
    ∃ z ∈ A, z.1.2 = y.1.2 ∧ uw y.1.2 y.1.1 ≤ uw y.1.2 z.1.1 := by
  obtain ⟨z, hz, hzo, hyz, hzmax⟩ := ChoiceFn.exists_top (fun x : AccPair um uw => x.1.2)
    (fun x => lowerCard (uw x.1.2) x.1.1) (Set.mem_union_right A hy)
  have hzC : z ∈ (accH um uw).C (A ∪ B) := ⟨hz, fun y' hy' ho => hzmax y' hy' (ho.trans hzo)⟩
  rw [h] at hzC
  rw [hzo] at hyz
  exact ⟨z, hzC, hzo, lowerCard_le_iff.1 hyz⟩

/-- Men's choice from a union, read as `MenPrefers` on the matchings. -/
theorem menPrefers_of_accD (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w})
    {A : Set (AccPair um uw)} (hA : IsStableAlloc (accD um uw) (accH um uw) A)
    {ν : M → Option W} (hν : IsAccStable um uw ν)
    (h : (accD um uw).C (A ∪ accToAlloc um uw ν) = A) :
    MenPrefers um (accOfAlloc A) ν := by
  intro m w hmw
  obtain ⟨z, hz, hzm, hle⟩ :=
    exists_accD_ge h (show (⟨(m, w), hν.2.1 _ _ hmw⟩ : AccPair um uw) ∈ _ from hmw)
  exact ⟨z.1.2, (accOfAlloc_eq_some_iff hum hA).2 ⟨z, hz, hzm, rfl⟩, hle⟩

/-- Women's choice from a union, read as `WomenPrefers` on the matchings. -/
theorem womenPrefers_of_accH (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w})
    {A : Set (AccPair um uw)} (hA : IsStableAlloc (accD um uw) (accH um uw) A)
    {ν : M → Option W} (hν : IsAccStable um uw ν)
    (h : (accH um uw).C (A ∪ accToAlloc um uw ν) = A) :
    WomenPrefers uw (accOfAlloc A) ν := by
  intro m w hmw
  obtain ⟨z, hz, hzw, hle⟩ :=
    exists_accH_ge h (show (⟨(m, w), hν.2.1 _ _ hmw⟩ : AccPair um uw) ∈ _ from hmw)
  exact ⟨z.1.1, (accOfAlloc_eq_some_iff hum hA).2 ⟨z, hz, rfl, hzw⟩, hle⟩

/-- **Men-optimal, women-pessimal stable matching** with unacceptable partners (Gale–Shapley
1962, Thm. 2; Knuth 1976; Roth–Sotomayor 1990, §2.4): some stable matching `μ` is
weakly preferred to every stable matching `ν` by every man, while every woman weakly prefers
every stable `ν` to `μ`. -/
theorem exists_accStable_menOptimal
    (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w}) (huw : ∀ w, Set.InjOn (uw w) {m | 0 < uw w m}) :
    ∃ μ, IsAccStable um uw μ ∧
      ∀ ν, IsAccStable um uw ν → MenPrefers um μ ν ∧ WomenPrefers uw ν μ := by
  obtain ⟨sD, iD, -⟩ := accD_spec (uw := uw) hum
  obtain ⟨sH, iH, -⟩ := accH_spec (um := um) huw
  obtain ⟨Ys, hYs, hopt⟩ := doctor_optimal_hospital_pessimal sD sH iD iH
  refine ⟨accOfAlloc Ys, isAccStable_accOfAlloc hum huw hYs, fun ν hν => ?_⟩
  have hY := isStableAlloc_accToAlloc hum huw hν
  obtain ⟨hD, hH⟩ := hopt _ hY
  refine ⟨menPrefers_of_accD hum hYs hν hD, ?_⟩
  have hH' : (accH um uw).C (accToAlloc um uw ν ∪ Ys) = accToAlloc um uw ν := by
    rwa [Set.union_comm]
  have := womenPrefers_of_accH hum hY (isAccStable_accOfAlloc hum huw hYs)
    (by rwa [accToAlloc_accOfAlloc hum hYs])
  rwa [accOfAlloc_accToAlloc hum huw hν] at this

/-- **Women-optimal, men-pessimal stable matching**, dually. -/
theorem exists_accStable_womenOptimal
    (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w}) (huw : ∀ w, Set.InjOn (uw w) {m | 0 < uw w m}) :
    ∃ μ, IsAccStable um uw μ ∧
      ∀ ν, IsAccStable um uw ν → WomenPrefers uw μ ν ∧ MenPrefers um ν μ := by
  obtain ⟨sD, iD, -⟩ := accD_spec (uw := uw) hum
  obtain ⟨sH, iH, -⟩ := accH_spec (um := um) huw
  obtain ⟨Ys, hYs, hopt⟩ := hospital_optimal_doctor_pessimal sD sH iD iH
  refine ⟨accOfAlloc Ys, isAccStable_accOfAlloc hum huw hYs, fun ν hν => ?_⟩
  have hY := isStableAlloc_accToAlloc hum huw hν
  obtain ⟨hH, hD⟩ := hopt _ hY
  refine ⟨womenPrefers_of_accH hum hYs hν hH, ?_⟩
  have hD' : (accD um uw).C (accToAlloc um uw ν ∪ Ys) = accToAlloc um uw ν := by
    rwa [Set.union_comm]
  have := menPrefers_of_accD hum hY (isAccStable_accOfAlloc hum huw hYs)
    (by rwa [accToAlloc_accOfAlloc hum hYs])
  rwa [accOfAlloc_accToAlloc hum huw hν] at this

omit [Fintype M] [Fintype W] in
/-- `MenPrefers` both ways between two individually rational matchings forces them to be equal,
given strictness over acceptable partners. -/
theorem eq_of_menPrefers_antisymm (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w})
    {μ ν : M → Option W} (hμ : ∀ m w, μ m = some w → 0 < um m w)
    (hν : ∀ m w, ν m = some w → 0 < um m w)
    (h₁ : MenPrefers um μ ν) (h₂ : MenPrefers um ν μ) : μ = ν := by
  funext m
  cases hμm : μ m with
  | none =>
    cases hνm : ν m with
    | none => rfl
    | some w =>
      obtain ⟨w', hw', -⟩ := h₁ m w hνm
      exact absurd (hμm.symm.trans hw') (by simp)
  | some w =>
    obtain ⟨w', hw', hle⟩ := h₂ m w hμm
    obtain ⟨w'', hw'', hle'⟩ := h₁ m w' hw'
    rw [hμm] at hw''
    cases hw''
    exact (congrArg some (hum m (hμ _ _ hμm) (hν _ _ hw')
      (le_antisymm hle hle'))).trans hw'.symm

omit [Fintype M] [Fintype W] in
/-- `WomenPrefers` both ways between two stable matchings forces them to be equal, given
strictness over acceptable partners. -/
theorem eq_of_womenPrefers_antisymm (huw : ∀ w, Set.InjOn (uw w) {m | 0 < uw w m})
    {μ ν : M → Option W} (hμ : IsAccStable um uw μ) (hν : IsAccStable um uw ν)
    (h₁ : WomenPrefers uw μ ν) (h₂ : WomenPrefers uw ν μ) : μ = ν := by
  -- every pair of the first matching is a pair of the second
  have key : ∀ {μ ν : M → Option W}, IsAccStable um uw μ → IsAccStable um uw ν →
      WomenPrefers uw μ ν → WomenPrefers uw ν μ → ∀ m w, μ m = some w → ν m = some w := by
    intro μ ν hμ hν h₁ h₂ m w hmw
    obtain ⟨m', hm', hle⟩ := h₂ m w hmw
    obtain ⟨m'', hm'', hle'⟩ := h₁ m' w hm'
    have e : m'' = m := hμ.1 _ _ _ hm'' hmw
    subst e
    have := huw w (hμ.2.1 _ _ hmw).2 (hν.2.1 _ _ hm').2 (le_antisymm hle hle')
    rwa [← this] at hm'
  funext m
  cases hμm : μ m with
  | none =>
    cases hνm : ν m with
    | none => rfl
    | some w => exact absurd (key hν hμ h₂ h₁ m w hνm) (by rw [hμm]; simp)
  | some w => exact (key hμ hν h₁ h₂ m w hμm).symm

omit [Fintype M] [Fintype W] in
/-- **Opposition of interests** (Knuth 1976; Roth–Sotomayor 1990, §2.4) with unacceptable
partners: if every man weakly prefers the stable matching `μ` to the stable matching `ν`, every
woman weakly prefers `ν` to `μ`. -/
theorem womenPrefers_of_menPrefers (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w})
    {μ ν : M → Option W} (hμ : IsAccStable um uw μ) (hν : IsAccStable um uw ν)
    (h : MenPrefers um μ ν) : WomenPrefers uw ν μ := by
  intro m w hmw
  by_contra hcon
  push Not at hcon
  obtain ⟨hpm, hpw⟩ := hμ.2.1 m w hmw
  refine hν.2.2 m w ⟨hpm, hpw, fun w'' hw'' => ?_, fun m' hm' => hcon m' hm'⟩
  obtain ⟨w₁, hw₁, hle⟩ := h m w'' hw''
  rw [hmw] at hw₁
  cases hw₁
  refine lt_of_le_of_ne hle fun e => ?_
  have := hum m (hν.2.1 _ _ hw'').1 hpm e
  subst this
  exact absurd (le_refl (uw w'' m)) (not_le.2 (hcon m hw''))

omit [Fintype M] [Fintype W] in
/-- Any men-optimal stable matching is women-pessimal. -/
theorem womenPessimal_of_menOptimal (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w})
    {μ : M → Option W} (hμ : IsAccStable um uw μ)
    (h : ∀ ν, IsAccStable um uw ν → MenPrefers um μ ν) :
    ∀ ν, IsAccStable um uw ν → WomenPrefers uw ν μ :=
  fun ν hν => womenPrefers_of_menPrefers hum hμ hν (h ν hν)

omit [Fintype M] [Fintype W] in
/-- The men-optimal stable matching is unique. -/
theorem accStable_menOptimal_unique (hum : ∀ m, Set.InjOn (um m) {w | 0 < um m w})
    {μ μ' : M → Option W} (hμ : IsAccStable um uw μ) (hμ' : IsAccStable um uw μ')
    (h : ∀ ν, IsAccStable um uw ν → MenPrefers um μ ν)
    (h' : ∀ ν, IsAccStable um uw ν → MenPrefers um μ' ν) : μ = μ' :=
  eq_of_menPrefers_antisymm hum (fun m w h => (hμ.2.1 m w h).1) (fun m w h => (hμ'.2.1 m w h).1)
    (h μ' hμ') (h' μ hμ)

omit [Fintype M] [Fintype W] in
/-- The women-optimal stable matching is unique. -/
theorem accStable_womenOptimal_unique (huw : ∀ w, Set.InjOn (uw w) {m | 0 < uw w m})
    {μ μ' : M → Option W} (hμ : IsAccStable um uw μ) (hμ' : IsAccStable um uw μ')
    (h : ∀ ν, IsAccStable um uw ν → WomenPrefers uw μ ν)
    (h' : ∀ ν, IsAccStable um uw ν → WomenPrefers uw μ' ν) : μ = μ' :=
  eq_of_womenPrefers_antisymm huw hμ hμ' (h μ' hμ') (h' μ hμ)

/-- On markets where everybody is acceptable, men-proposing deferred acceptance
(`Matching/StrategyProof`) computes the men-optimal stable matching of this file. -/
theorem daMatching_accMenOptimal [DecidableEq W] (hpm : ∀ m w, 0 < um m w)
    (hpw : ∀ w m, 0 < uw w m) (hum : ∀ m, Injective (um m)) (huw : ∀ w, Injective (uw w)) :
    IsAccStable um uw (daMatching um uw) ∧
      ∀ ν, IsAccStable um uw ν → MenPrefers um (daMatching um uw) ν :=
  ⟨(isAccStable_iff_of_pos hpm hpw _).2 (daMatching_isStable huw), fun ν hν m w hmw =>
    daMatching_menOptimal hum ν ((isAccStable_iff_of_pos hpm hpw ν).1 hν) m w hmw⟩

/-! ### Roth's example -/

/-- In Roth's market (everybody acceptable) the men-optimal stable matching is `rothMenOpt`,
the deferred acceptance outcome, and the women-optimal one is `rothWomenOpt`; they differ. -/
theorem roth_menOptimal :
    (IsAccStable (natU rothMen) (natU rothWomen) rothMenOpt ∧
      ∀ ν, IsAccStable (natU rothMen) (natU rothWomen) ν → MenPrefers (natU rothMen) rothMenOpt ν) ∧
    (IsAccStable (natU rothMen) (natU rothWomen) rothWomenOpt ∧
      ∀ ν, IsAccStable (natU rothMen) (natU rothWomen) ν →
        WomenPrefers (natU rothWomen) rothWomenOpt ν) ∧
    rothMenOpt ≠ rothWomenOpt := by
  have hS := rothTrunc_stable.1
  have hpos : ∀ (a : Fin 3 → Fin 3 → ℕ), (∀ i j, 0 < a i j) → ∀ i j, 0 < natU a i j :=
    fun a h i j => Nat.cast_pos.2 (h i j)
  refine ⟨?_, ?_, by decide⟩
  · rw [← daMatching_rothEx]
    exact daMatching_accMenOptimal (hpos _ (by decide)) (hpos _ (by decide))
      (natU_injective rothMen_injective) (natU_injective rothWomen_injective)
  · obtain ⟨μ, hμ, hopt⟩ := exists_accStable_womenOptimal (um := natU rothMen)
      (uw := natU rothWomen) (natU_injOn (by decide)) (natU_injOn (by decide))
    rcases (hS μ).1 hμ with rfl | rfl
    · exact ⟨hμ, fun ν hν => (hopt ν hν).1⟩
    · obtain ⟨m', hm', hle⟩ := (hopt rothWomenOpt ((hS _).2 (Or.inl rfl))).1 0 0 rfl
      fin_cases m' <;> simp [rothMenOpt] at hm'
      have : (rothWomen 0 2 : ℝ) < rothWomen 0 0 := by
        exact_mod_cast (by decide : rothWomen 0 2 < rothWomen 0 0)
      exact absurd hle (not_le.2 this)

end Econ
