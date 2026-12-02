/-
# No stable matching mechanism is strategy-proof (Roth 1982)

Roth (1982), *The economics of matching: stability and incentives*, Math. Oper. Res. (the
impossibility theorem and its 3 × 3 example); Roth & Sotomayor (1990), Thm. 4.4. Setting of
`Matching/GaleShapley.lean`: strict preferences, everybody acceptable, being unmatched is worst.

A **mechanism** maps reported utilities `(um, uw)` to a matching. It is **stable** if, for every
profile of strict reports, it returns a matching that is stable for the reports
(`IsStableMatchingMechanism`). It is **strategy-proof** if no man and no woman can obtain a partner
they truly prefer by unilaterally misreporting a strict ranking (`IsMatchingStrategyProof`). Reports
are real utilities rather than rankings; this only enlarges the class of mechanisms ruled out,
and requiring stability only at strict reports, and allowing only strict misreports, makes
the impossibility stronger.

Main results:
* `stableMatchings_rothEx`: in the three-man, three-woman market `rothEx` the stable matchings
  are exactly the men-optimal `rothMenOpt` and the women-optimal `rothWomenOpt`; after woman `0`
  swaps her second and third choices only `rothWomenOpt` is stable, and after man `0` moves
  woman `0` to the bottom of his list only `rothMenOpt` is stable.
* `not_stable_strategyproof` (**Roth 1982**): no stable mechanism on `3 × 3` markets is
  strategy-proof (larger markets: see Scope). `isStableMatchingMechanism_daMatching` and
  `isMatchingStrategyProof_const` show that each property alone can hold. Whichever stable matching
  the mechanism picks at `rothEx`, one of the two misreports above moves the outcome to the
  other stable matching, which the misreporter truly prefers.
* `daMatching_women_manipulable` (Roth 1982): men-proposing deferred acceptance, strategy-proof
  for men by `daMatching_strategyproof`, can be manipulated by a woman; in this example she
  permutes her ranking and no truncation is needed. Hence `not_matchingStrategyProof_daMatching`.

With every partner acceptable no `2 × 2` market works (with at most two men, men-proposing DA is
strategy-proof for women too: `daMatching_women_strategyproof_of_card_le_two`), which is why the
example is `3 × 3`; smaller examples need truncation.

Scope: markets with unacceptable partners and a truncation in this example are in
`Matching/Acceptable.lean` (`rothTrunc_stable`). The
extension to every market with at least three agents on each side is
`not_stable_strategyproof_of_card` in `Matching/StableImpossibilityGeneral.lean`.
-/
module

public import EconLean.Matching.StrategyProof
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Option

@[expose] public section

namespace Econ

section General

variable {M W : Type*}

/-- Woman `w` **strictly prefers** `μ'` to `μ` (being unmatched is worst). -/
def WImproves (uw : W → M → ℝ) (μ μ' : M → Option W) (w : W) : Prop :=
  ∃ m', μ' m' = some w ∧ ∀ m, μ m = some w → uw w m < uw w m'

/-- A **stable mechanism**: at every profile of strict reports it returns a matching that is
stable for the reports. -/
def IsStableMatchingMechanism (Φ : (M → W → ℝ) → (W → M → ℝ) → M → Option W) : Prop :=
  ∀ um uw, (∀ m, Function.Injective (um m)) → (∀ w, Function.Injective (uw w)) →
    IsStableMatching um uw (Φ um uw)

/-- A **strategy-proof** mechanism: at every strict profile no man and no woman obtains a
partner they truly prefer by unilaterally reporting another strict ranking. -/
def IsMatchingStrategyProof (Φ : (M → W → ℝ) → (W → M → ℝ) → M → Option W) : Prop :=
  ∀ um uw, (∀ m, Function.Injective (um m)) → (∀ w, Function.Injective (uw w)) →
    (∀ m um', (∀ m'', m'' ≠ m → um' m'' = um m'') → Function.Injective (um' m) →
      ¬ Improves um (Φ um uw) (Φ um' uw) m) ∧
    (∀ w uw', (∀ w'', w'' ≠ w → uw' w'' = uw w'') → Function.Injective (uw' w) →
      ¬ WImproves uw (Φ um uw) (Φ um uw') w)

/-- Men-proposing deferred acceptance is a stable mechanism (so `IsStableMatchingMechanism` is
not vacuous); it is strategy-proof for men (`daMatching_strategyproof`) but not for women
(`daMatching_women_manipulable`). -/
theorem isStableMatchingMechanism_daMatching [Fintype M] [Fintype W] [DecidableEq W] :
    IsStableMatchingMechanism (daMatching (M := M) (W := W)) :=
  fun _ _ _ huw => daMatching_isStable huw

/-- A constant mechanism is strategy-proof (so `IsMatchingStrategyProof` is not vacuous
either: the impossibility comes from combining it with stability). -/
theorem isMatchingStrategyProof_const (μ : M → Option W) :
    IsMatchingStrategyProof (fun _ _ => μ) := by
  refine fun um uw _ _ => ⟨fun m _ _ _ ⟨w', hw', hlt⟩ => (hlt w' hw').false,
    fun w _ _ _ ⟨m', hm', hlt⟩ => (hlt m' hm').false⟩

/-- Stability with natural-number utilities, written out so that it is decidable. -/
def StableNat (a : M → W → ℕ) (b : W → M → ℕ) (μ : M → Option W) : Prop :=
  (∀ m₁ m₂ w, μ m₁ = some w → μ m₂ = some w → m₁ = m₂) ∧
    ∀ m w, ¬ ((∀ w', μ m = some w' → a m w' < a m w) ∧ (∀ m', μ m' = some w → b w m' < b w m))

/-- Stability for utilities that are casts of natural numbers is `StableNat`. -/
theorem isStableMatching_natCast_iff (a : M → W → ℕ) (b : W → M → ℕ) (μ : M → Option W) :
    IsStableMatching (fun m w => (a m w : ℝ)) (fun w m => (b w m : ℝ)) μ ↔ StableNat a b μ := by
  simp only [IsStableMatching, IsMatching, IsBlocking, StableNat, Nat.cast_lt]

end General

/-! ### The example -/

/-- Men's true rankings (higher is better): man `0` ranks `1 ≻ 0 ≻ 2`, men `1`, `2` rank
`0 ≻ 1 ≻ 2`. -/
def rothMen : Fin 3 → Fin 3 → ℕ := ![![2, 3, 1], ![3, 2, 1], ![3, 2, 1]]

/-- Women's true rankings: woman `0` ranks `0 ≻ 2 ≻ 1`, woman `1` ranks `2 ≻ 0 ≻ 1`, woman `2`
ranks `0 ≻ 2 ≻ 1`. -/
def rothWomen : Fin 3 → Fin 3 → ℕ := ![![3, 1, 2], ![2, 1, 3], ![3, 1, 2]]

/-- Woman `0`'s misreport `0 ≻ 1 ≻ 2` (she swaps her second and third choices). -/
def rothWomen' : Fin 3 → Fin 3 → ℕ := ![![3, 2, 1], ![2, 1, 3], ![3, 1, 2]]

/-- Man `0`'s misreport `1 ≻ 2 ≻ 0` (he moves woman `0` to the bottom). -/
def rothMen' : Fin 3 → Fin 3 → ℕ := ![![1, 3, 2], ![3, 2, 1], ![3, 2, 1]]

/-- The men-optimal stable matching `m0–w1, m1–w2, m2–w0`. -/
def rothMenOpt : Fin 3 → Option (Fin 3) := ![some 1, some 2, some 0]

/-- The women-optimal stable matching `m0–w0, m1–w2, m2–w1`. -/
def rothWomenOpt : Fin 3 → Option (Fin 3) := ![some 0, some 2, some 1]

/-- Real-valued version of natural-number utilities. -/
def natU (a : Fin 3 → Fin 3 → ℕ) : Fin 3 → Fin 3 → ℝ := fun i j => (a i j : ℝ)

theorem natU_injective {a : Fin 3 → Fin 3 → ℕ} (h : ∀ i, Function.Injective (a i)) (i : Fin 3) :
    Function.Injective (natU a i) :=
  fun _ _ e => h i (Nat.cast_injective e)

theorem natU_stable_iff (a b : Fin 3 → Fin 3 → ℕ) (μ : Fin 3 → Option (Fin 3)) :
    IsStableMatching (natU a) (natU b) μ ↔ StableNat a b μ :=
  isStableMatching_natCast_iff a b μ

instance (a b : Fin 3 → Fin 3 → ℕ) (μ : Fin 3 → Option (Fin 3)) :
    Decidable (StableNat a b μ) := by
  unfold StableNat; infer_instance

theorem eta_fin3_option (μ : Fin 3 → Option (Fin 3)) : μ = ![μ 0, μ 1, μ 2] := by
  funext i; fin_cases i <;> rfl

/-- The stable matchings of `rothEx` and of the two misreported markets. -/
theorem stableMatchings_rothEx (μ : Fin 3 → Option (Fin 3)) :
    (IsStableMatching (natU rothMen) (natU rothWomen) μ ↔ μ = rothWomenOpt ∨ μ = rothMenOpt) ∧
      (IsStableMatching (natU rothMen) (natU rothWomen') μ ↔ μ = rothWomenOpt) ∧
      (IsStableMatching (natU rothMen') (natU rothWomen) μ ↔ μ = rothMenOpt) := by
  simp only [natU_stable_iff]
  rw [eta_fin3_option μ]
  generalize μ 0 = x, μ 1 = y, μ 2 = z
  revert x y z
  decide

theorem rothMen_injective : ∀ i, Function.Injective (rothMen i) := by decide
theorem rothWomen_injective : ∀ i, Function.Injective (rothWomen i) := by decide
theorem rothMen'_injective : ∀ i, Function.Injective (rothMen' i) := by decide
theorem rothWomen'_injective : ∀ i, Function.Injective (rothWomen' i) := by decide

/-- **Roth (1982)**: no stable matching mechanism on `3 × 3` markets is strategy-proof. At
`rothEx`, if the mechanism picks `rothWomenOpt` then man `0` gains by reporting `rothMen'`; if it
picks `rothMenOpt` then woman `0` gains by reporting `rothWomen'`. -/
theorem not_stable_strategyproof
    (Φ : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Option (Fin 3))
    (hΦ : IsStableMatchingMechanism Φ) : ¬ IsMatchingStrategyProof Φ := by
  intro hsp
  have iM := natU_injective rothMen_injective
  have iW := natU_injective rothWomen_injective
  have iM' := natU_injective rothMen'_injective
  have iW' := natU_injective rothWomen'_injective
  obtain ⟨hmen, hwomen⟩ := hsp _ _ iM iW
  rcases ((stableMatchings_rothEx _).1.1 (hΦ _ _ iM iW)) with h | h
  · -- the mechanism picks the women-optimal matching: man `0` deviates
    have h' := (stableMatchings_rothEx _).2.2.1 (hΦ _ _ iM' iW)
    refine hmen 0 (natU rothMen') (fun m'' hm => ?_) (iM' 0) ?_
    · funext j; fin_cases m'' <;> first | exact absurd rfl hm | rfl
    · rw [h, h']
      refine ⟨1, rfl, fun w hw => ?_⟩
      have : ∀ w : Fin 3, rothWomenOpt 0 = some w → rothMen 0 w < rothMen 0 1 := by decide
      simp only [natU]; exact_mod_cast this w hw
  · -- the mechanism picks the men-optimal matching: woman `0` deviates
    have h' := (stableMatchings_rothEx _).2.1.1 (hΦ _ _ iM iW')
    refine hwomen 0 (natU rothWomen') (fun w'' hw => ?_) (iW' 0) ?_
    · funext j; fin_cases w'' <;> first | exact absurd rfl hw | rfl
    · rw [h, h']
      refine ⟨0, rfl, fun m hm => ?_⟩
      have : ∀ m : Fin 3, rothMenOpt m = some 0 → rothWomen 0 m < rothWomen 0 0 := by decide
      simp only [natU]; exact_mod_cast this m hm

/-- Under true preferences, men-proposing deferred acceptance returns `rothMenOpt`. -/
theorem daMatching_rothEx : daMatching (natU rothMen) (natU rothWomen) = rothMenOpt := by
  have iM := natU_injective rothMen_injective
  have iW := natU_injective rothWomen_injective
  rcases (stableMatchings_rothEx _).1.1 (daMatching_isStable iW) with h | h
  · exfalso
    obtain ⟨w, hw, hle⟩ := daMatching_menOptimal iM rothMenOpt
      ((stableMatchings_rothEx _).1.2 (Or.inr rfl)) 0 1 rfl
    rw [h] at hw
    cases hw
    have : ¬ rothMen 0 1 ≤ rothMen 0 0 := by decide
    simp only [natU] at hle
    exact this (by exact_mod_cast hle)
  · exact h

/-- **Women can manipulate men-proposing deferred acceptance** (Roth 1982): in `rothEx`,
woman `0` is matched with her second choice, man `2`, under truthful
reports; by reporting `0 ≻ 1 ≻ 2` instead of `0 ≻ 2 ≻ 1` (a strict ranking that still finds
everybody acceptable) she is matched with her first choice, man `0`. -/
theorem daMatching_women_manipulable :
    daMatching (natU rothMen) (natU rothWomen) = rothMenOpt ∧
      daMatching (natU rothMen) (natU rothWomen') = rothWomenOpt ∧
      (∀ w, w ≠ 0 → natU rothWomen' w = natU rothWomen w) ∧
      Function.Injective (natU rothWomen' 0) ∧
      WImproves (natU rothWomen) (daMatching (natU rothMen) (natU rothWomen))
        (daMatching (natU rothMen) (natU rothWomen')) 0 := by
  have hW' : daMatching (natU rothMen) (natU rothWomen') = rothWomenOpt :=
    (stableMatchings_rothEx _).2.1.1 (daMatching_isStable (natU_injective rothWomen'_injective))
  refine ⟨daMatching_rothEx, hW', fun w hw => ?_, natU_injective rothWomen'_injective 0, ?_⟩
  · funext j; fin_cases w <;> first | exact absurd rfl hw | rfl
  · rw [daMatching_rothEx, hW']
    refine ⟨0, rfl, fun m hm => ?_⟩
    have : ∀ m : Fin 3, rothMenOpt m = some 0 → rothWomen 0 m < rothWomen 0 0 := by decide
    simp only [natU]; exact_mod_cast this m hm

/-- Men-proposing deferred acceptance is **not strategy-proof** (for women). -/
theorem not_matchingStrategyProof_daMatching :
    ¬ IsMatchingStrategyProof (daMatching (M := Fin 3) (W := Fin 3)) :=
  not_stable_strategyproof _ isStableMatchingMechanism_daMatching

end Econ
