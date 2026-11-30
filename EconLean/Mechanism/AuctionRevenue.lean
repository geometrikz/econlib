/-
# Revenue equivalence for auctions with many bidders

MWG Prop. 23.D.3; Myerson (1981); Riley–Samuelson (1981); Krishna, *Auction Theory*, §3.1 and
§5.1. Bidders `i ∈ I` have independent private types `θᵢ`. A direct mechanism gives bidder `i`
the (ex post) allocation `Q i θ` (her probability of winning) and the payment `P i θ` at the
report profile `θ`. Bidder `i`'s interim allocation and payment average over the others' types:
`qᵢ(x) = E[Qᵢ(x, θ₋ᵢ)]`, `pᵢ(x) = E[Pᵢ(x, θ₋ᵢ)]` (`interimQ`, `interimP`).

Types are drawn from finitely supported distributions `F j` (`SimpleLottery`), and expectations
over type profiles use the product distribution (`prodExpect`). As in `Mechanism/Myerson.lean`,
each bidder's type space is the whole interval `[a, b]`: Bayesian incentive compatibility
(`IsAuctionBIC`) is imposed at every type in `[a, b]`, including types of probability zero, and
the distributions are supported in `[a, b]`. IC at all of `[a, b]` is what pins down payments
(Myerson's envelope formula); with IC only at the finitely many support types payments are not
determined in general. Ex post IC auctions such as the second-price auction satisfy it.

* `prodExpect_resample`: the expectation of `g(θ)` equals the expectation over `θᵢ` of the
  expectation of `g(θᵢ, θ₋ᵢ)` over the others (independence).
* `interimP_eq`: two BIC mechanisms with the same interim allocations and the same interim
  payoff for each bidder at type `a` charge every bidder the same interim payment.
* `auction_revenue_equivalence` (**revenue equivalence theorem**): such mechanisms raise the
  same expected revenue `E[∑ᵢ Pᵢ(θ)]`. This applies to two auctions once their direct mechanisms
  are BIC on all of `[a, b]` with the same interim allocations there (including tie-breaking,
  since ties have positive probability with discrete types) and the same payoff at type `a`.
* `isAuctionBIC_of_expostIC`: ex post (dominant-strategy) IC implies BIC; witness: the
  two-bidder second-price auction with ties split evenly is BIC for every type distribution.

Feasibility (`0 ≤ Qᵢ`, `∑ᵢ Qᵢ ≤ 1`) is not assumed: the theorems hold without it.

Not formalized: the derivation of the symmetric first-price equilibrium inside this framework
(see `Mechanism/FirstPrice.lean` for the uniform case) and type distributions with densities.
-/
module

public import EconLean.Mechanism.Myerson
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace Econ

open Finset Function Set

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Expectation of `g` over type profiles drawn independently from the `F j`. -/
noncomputable def prodExpect (F : I → SimpleLottery) (g : (I → ℝ) → ℝ) : ℝ :=
  ∑ θ ∈ Fintype.piFinset fun j => (F j).prob.support, (∏ j, (F j).prob (θ j)) * g θ

/-- Bidder `i`'s interim allocation at type `x`: `E[Qᵢ(x, θ₋ᵢ)]`. -/
noncomputable def interimQ (F : I → SimpleLottery) (Q : I → (I → ℝ) → ℝ) (i : I) (x : ℝ) : ℝ :=
  prodExpect F fun θ => Q i (update θ i x)

/-- Bidder `i`'s interim payment at type `x`: `E[Pᵢ(x, θ₋ᵢ)]`. -/
noncomputable def interimP (F : I → SimpleLottery) (P : I → (I → ℝ) → ℝ) (i : I) (x : ℝ) : ℝ :=
  prodExpect F fun θ => P i (update θ i x)

/-- **Bayesian incentive compatibility** on `[a, b]`: truthful reporting is optimal for every
bidder and every type in `[a, b]` when the others report truthfully. -/
def IsAuctionBIC (F : I → SimpleLottery) (Q P : I → (I → ℝ) → ℝ) (a b : ℝ) : Prop :=
  ∀ i, IsICMech (interimQ F Q i) (interimP F P i) a b

/-- The auctioneer's expected revenue `E[∑ᵢ Pᵢ(θ)]`. -/
noncomputable def expectedRevenue (F : I → SimpleLottery) (P : I → (I → ℝ) → ℝ) : ℝ :=
  prodExpect F fun θ => ∑ i, P i θ

variable {F : I → SimpleLottery}

lemma prodExpect_sum (g : I → (I → ℝ) → ℝ) :
    prodExpect F (fun θ => ∑ i, g i θ) = ∑ i, prodExpect F (g i) := by
  simp only [prodExpect, mul_sum]
  exact sum_comm

lemma prodExpect_affine (c : ℝ) (g h : (I → ℝ) → ℝ) :
    prodExpect F (fun θ => c * g θ - h θ) = c * prodExpect F g - prodExpect F h := by
  simp only [prodExpect, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma prodExpect_mono {g h : (I → ℝ) → ℝ} (hgh : ∀ θ, g θ ≤ h θ) :
    prodExpect F g ≤ prodExpect F h :=
  sum_le_sum fun θ _ =>
    mul_le_mul_of_nonneg_left (hgh θ) (prod_nonneg fun j _ => (F j).nonneg _)

/-- Changing coordinate `i` of the weight `∏ⱼ Fⱼ(θⱼ)`. -/
lemma weight_update (θ : I → ℝ) (i : I) (x : ℝ) :
    (F i).prob x * ∏ j, (F j).prob (θ j) =
      (F i).prob (θ i) * ∏ j, (F j).prob (update θ i x j) := by
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i)]
  simp only [update_self]
  rw [prod_congr rfl fun j hj => show (F j).prob (update θ i x j) = (F j).prob (θ j) by
    rw [update_of_ne (ne_of_mem_erase hj)]]
  ring

/-- **Independence (resampling one coordinate).** `E[g(θ)] = E_{θᵢ}[E[g(θᵢ, θ₋ᵢ)]]`, where the
inner expectation is over a fresh draw of the whole profile with coordinate `i` overwritten. -/
theorem prodExpect_resample (i : I) (g : (I → ℝ) → ℝ) :
    prodExpect F g = (F i).expect fun x => prodExpect F fun θ => g (update θ i x) := by
  set s := Fintype.piFinset fun j => (F j).prob.support
  set A := (F i).prob.support
  set w : (I → ℝ) → ℝ := fun θ => ∏ j, (F j).prob (θ j)
  have hmem : ∀ θ ∈ s, ∀ x ∈ A, update θ i x ∈ s := by
    intro θ hθ x hx
    rw [Fintype.mem_piFinset] at hθ ⊢
    intro j
    by_cases hj : j = i
    · subst hj; rw [update_self]; exact hx
    · rw [update_of_ne hj]; exact hθ j
  have hθi : ∀ θ ∈ s, θ i ∈ A := fun θ hθ => (Fintype.mem_piFinset.1 hθ) i
  rw [SimpleLottery.expect_eq_sum]
  simp only [prodExpect, mul_sum]
  rw [← sum_product (s := A) (t := s)
    (f := fun p : ℝ × (I → ℝ) => (F i).prob p.1 * (w p.2 * g (update p.2 i p.1)))]
  have key : ∑ p ∈ A ×ˢ s, (F i).prob p.1 * (w p.2 * g (update p.2 i p.1)) =
      ∑ p ∈ A ×ˢ s, (F i).prob p.1 * (w p.2 * g p.2) := by
    refine sum_nbij' (fun p => (p.2 i, update p.2 i p.1)) (fun p => (p.2 i, update p.2 i p.1))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨h1, h2⟩ := mem_product.1 hp
      exact mem_product.2 ⟨hθi _ h2, hmem _ h2 _ h1⟩
    · intro p hp
      obtain ⟨h1, h2⟩ := mem_product.1 hp
      exact mem_product.2 ⟨hθi _ h2, hmem _ h2 _ h1⟩
    · intro p _; simp
    · intro p _; simp
    · intro p _
      have := weight_update (F := F) p.2 i p.1
      simp only [w]
      rw [← mul_assoc, ← mul_assoc, this]
  rw [key, sum_product]
  simp only [← mul_sum, ← sum_mul]
  rw [SimpleLottery.sum_prob, one_mul]

/-- **Interim payments are pinned down** (Myerson 1981): two BIC mechanisms with the same interim
allocations on `[a, b]` and the same interim payoff for bidder `i` at type `a` charge her the
same interim payment at every type. -/
theorem interimP_eq {a b : ℝ} (hab : a ≤ b) {Q Q' P P' : I → (I → ℝ) → ℝ}
    (hIC : IsAuctionBIC F Q P a b) (hIC' : IsAuctionBIC F Q' P' a b) (i : I)
    (hQ : ∀ x ∈ Icc a b, interimQ F Q i x = interimQ F Q' i x)
    (hU : infoRent (interimQ F Q i) (interimP F P i) a =
      infoRent (interimQ F Q' i) (interimP F P' i) a) :
    ∀ x ∈ Icc a b, interimP F P i x = interimP F P' i x := by
  have hIC'' : IsICMech (interimQ F Q i) (interimP F P' i) a b := by
    intro θ hθ r hr
    rw [hQ θ hθ, hQ r hr]
    exact hIC' i θ hθ r hr
  refine revenue_equivalence (hIC i) hIC'' ?_
  simp only [infoRent] at hU ⊢
  rw [hQ a ⟨le_rfl, hab⟩] at hU ⊢
  exact hU

/-- **Revenue equivalence theorem** (Myerson 1981; Riley–Samuelson 1981; MWG Prop. 23.D.3): with
independent private types supported in `[a, b]`, two Bayesian incentive compatible auctions with
the same interim allocation rules on `[a, b]` and the same interim payoff for every bidder at
type `a` raise the same expected revenue. -/
theorem auction_revenue_equivalence {a b : ℝ}
    (hF : ∀ j, ∀ x ∈ (F j).prob.support, x ∈ Icc a b) {Q Q' P P' : I → (I → ℝ) → ℝ}
    (hIC : IsAuctionBIC F Q P a b) (hIC' : IsAuctionBIC F Q' P' a b)
    (hQ : ∀ i, ∀ x ∈ Icc a b, interimQ F Q i x = interimQ F Q' i x)
    (hU : ∀ i, infoRent (interimQ F Q i) (interimP F P i) a =
      infoRent (interimQ F Q' i) (interimP F P' i) a) :
    expectedRevenue F P = expectedRevenue F P' := by
  simp only [expectedRevenue, prodExpect_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [prodExpect_resample i, prodExpect_resample i]
  obtain ⟨x₀, hx₀⟩ := (F i).support_nonempty
  have hab : a ≤ b := (hF i x₀ hx₀).1.trans (hF i x₀ hx₀).2
  exact (F i).expect_congr (subset_refl _) fun x hx =>
    interimP_eq hab hIC hIC' i (hQ i) (hU i) x (hF i x hx)

/-- **Ex post incentive compatibility** on `[a, b]`: whatever the others report, reporting the
true type is optimal for every bidder. -/
def IsExPostIC (Q P : I → (I → ℝ) → ℝ) (a b : ℝ) : Prop :=
  ∀ i (θ : I → ℝ), ∀ x ∈ Icc a b, ∀ r ∈ Icc a b,
    x * Q i (update θ i r) - P i (update θ i r) ≤ x * Q i (update θ i x) - P i (update θ i x)

/-- Ex post (dominant-strategy) incentive compatibility implies Bayesian incentive compatibility
for every type distribution. -/
theorem isAuctionBIC_of_expostIC {Q P : I → (I → ℝ) → ℝ} {a b : ℝ} (h : IsExPostIC Q P a b) :
    IsAuctionBIC F Q P a b := by
  intro i x hx r hr
  simp only [interimQ, interimP]
  rw [← prodExpect_affine, ← prodExpect_affine]
  exact prodExpect_mono fun θ => h i θ x hx r hr

/-! ### Witness: the second-price auction -/

/-- Two-bidder second-price auction with ties split evenly: allocation. -/
noncomputable def spaQ (i : Bool) (θ : Bool → ℝ) : ℝ :=
  if θ (!i) < θ i then 1 else if θ i = θ (!i) then 1 / 2 else 0

/-- Second-price payment: the rival's bid times the probability of winning. -/
noncomputable def spaP (i : Bool) (θ : Bool → ℝ) : ℝ := θ (!i) * spaQ i θ

/-- The second-price auction is ex post IC on any interval, hence BIC for every distribution. -/
theorem spa_isAuctionBIC (F : Bool → SimpleLottery) (a b : ℝ) :
    IsAuctionBIC F spaQ spaP a b := by
  refine isAuctionBIC_of_expostIC fun i θ x _ r _ => ?_
  have hne : (!i) ≠ i := by cases i <;> decide
  simp only [spaP, spaQ, update_self, update_of_ne hne]
  set y := θ (!i)
  split_ifs <;> nlinarith

end Econ
