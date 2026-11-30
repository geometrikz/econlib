/-
# Frozen statements: Pearce's lemma and correlated rationalizability

Headline statements of `Games/Pearce`, copied after the adversarial review recorded in
`Audit/REVIEW-batch23.md`. Each is closed by the library theorem, so if a library statement is
ever weakened this file stops compiling. Do not edit a statement here without a new review.
-/
module

public import EconLean.Games.Pearce

@[expose] public section

namespace Econ.Audit

open Finset Econ

theorem frozen_pearce_lemma {T Ω : Type*} [Fintype T] [Fintype Ω] [DecidableEq T]
    [DecidableEq Ω] (U : T → Ω → ℝ) (t : T) (D : Finset T) (K : Finset Ω) (hK : K.Nonempty) :
    (∃ μ ∈ lotteries Ω, (∀ c, 0 < μ c → c ∈ K) ∧
        ∀ x ∈ D, ∑ c, μ c * U x c ≤ ∑ c, μ c * U t c) ↔
      ¬ ∃ τ ∈ lotteries T, (∀ x, 0 < τ x → x ∈ D) ∧
        ∀ c ∈ K, U t c < ∑ x, τ x * U x c :=
  pearce_lemma U t D K hK

theorem frozen_corrRationalizable_iff_isdMixed {I : Type*} [Fintype I] [DecidableEq I]
    {S : I → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]
    (u : I → (∀ j, S j) → ℝ) :
    ∃ N, ∀ n, N ≤ n → ∀ i (t : S i), CorrRationalizable u i t ↔ t ∈ isdMixed u n i :=
  corrRationalizable_iff_isdMixed u

theorem frozen_corrRationalizable_iff_forall {I : Type*} [Fintype I] [DecidableEq I]
    {S : I → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]
    (u : I → (∀ j, S j) → ℝ) (i : I) (t : S i) :
    CorrRationalizable u i t ↔ ∀ n, t ∈ isdMixed u n i :=
  corrRationalizable_iff_forall u i t

theorem frozen_rationalizable_corrRationalizable {I : Type*} [Fintype I] [DecidableEq I]
    {S : I → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] {u : I → (∀ j, S j) → ℝ}
    {i : I} {t : S i} (h : Rationalizable u i t) : CorrRationalizable u i t :=
  h.corrRationalizable

end Econ.Audit
