/-
# Structural balance: balanced complete networks split into two factions

References. F. Heider (1946), "Attitudes and Cognitive Organization", *Journal of
Psychology* 21; D. Cartwright and F. Harary (1956), "Structural Balance: A Generalization
of Heider's Theory", *Psychological Review* 63(5); D. Easley and J. Kleinberg (2010),
*Networks, Crowds, and Markets*, §5.2 (cited descriptively; result numbers not checked).

**Setting.** Every pair of distinct agents is either friends or enemies: a symmetric sign
`s : V → V → Bool` (`true` = friends) on a complete graph; `s i i` is irrelevant. A
triangle of distinct agents is *balanced* if it has an even number of enemy pairs
(all friends, or two enemies with a common friend: "the enemy of my enemy is my
friend"), i.e. `s i k = (s i j == s j k)`.

**Results.**
* `balance_iff` (the balance theorem): every triangle is balanced iff there is a split of
  the agents into two factions `g : V → Bool` (one may be empty) with friends exactly
  inside factions and enemies exactly across them.
* `all_enemies_not_balanced` and `all_enemies_no_split`: three mutual enemies form an
  unbalanced triangle and admit no such split.

Only the complete-graph case is formalized (Cartwright–Harary also treat incomplete
signed graphs via cycles), with Heider's triads read as a symmetric relation. Weak
balance (Davis 1967) and uniqueness of the split up to relabelling are not covered.
`Balanced` is meant for symmetric `s`, as in `balance_iff`.
-/
module

public import Mathlib.Data.Fin.Basic

@[expose] public section

namespace Econ

namespace StructuralBalance

variable {V : Type*}

/-- A symmetric friend (`true`) / enemy (`false`) relation. -/
def IsSymm (s : V → V → Bool) : Prop := ∀ i j, s i j = s j i

/-- Every triangle of distinct agents has an even number of enemy pairs. -/
def Balanced (s : V → V → Bool) : Prop :=
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k → s i k = (s i j == s j k)

/-- `g` splits the agents into two factions, friends within and enemies across. -/
def IsSplit (s : V → V → Bool) (g : V → Bool) : Prop := ∀ i j, i ≠ j → s i j = (g i == g j)

/-- **The structural balance theorem** (Cartwright–Harary). -/
theorem balance_iff (s : V → V → Bool) (hs : IsSymm s) :
    Balanced s ↔ ∃ g : V → Bool, IsSplit s g := by
  classical
  constructor
  · intro hb
    by_cases hV : Nonempty V
    · obtain ⟨r⟩ := hV
      refine ⟨fun i => if i = r then true else s r i, fun i j hij => ?_⟩
      by_cases hi : i = r
      · subst hi
        have hj : j ≠ i := Ne.symm hij
        simp only [hj, ↓reduceIte]
        cases s i j <;> rfl
      · by_cases hj : j = r
        · subst hj
          simp only [hi, ↓reduceIte, hs i j]
          cases s j i <;> rfl
        · simp only [hi, hj, ↓reduceIte]
          rw [hb i r j hi (Ne.symm hj) hij, hs i r]
    · exact ⟨fun _ => true, fun i => (hV ⟨i⟩).elim⟩
  · rintro ⟨g, hg⟩ i j k hij hjk hik
    rw [hg i k hik, hg i j hij, hg j k hjk]
    cases g i <;> cases g j <;> cases g k <;> rfl

/-- Three mutual enemies. -/
def allEnemies : Fin 3 → Fin 3 → Bool := fun _ _ => false

/-- Three mutual enemies form an unbalanced triangle. -/
theorem all_enemies_not_balanced : ¬ Balanced allEnemies := by
  intro hb
  have := hb 0 1 2 (by decide) (by decide) (by decide)
  simp [allEnemies] at this

/-- **Three mutual enemies cannot be split into two factions.** -/
theorem all_enemies_no_split : ¬ ∃ g : Fin 3 → Bool, IsSplit allEnemies g := by
  rintro ⟨g, hg⟩
  have h01 := hg 0 1 (by decide)
  have h12 := hg 1 2 (by decide)
  have h02 := hg 0 2 (by decide)
  simp only [allEnemies] at h01 h12 h02
  revert h01 h12 h02
  cases g 0 <;> cases g 1 <;> cases g 2 <;> decide

end StructuralBalance

end Econ
