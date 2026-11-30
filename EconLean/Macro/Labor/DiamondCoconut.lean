/-
# Search externalities and multiple equilibria (Diamond's coconut model)

Diamond (1982), "Aggregate Demand Management in Search Equilibrium", JPE
(steady states, specialized to a degenerate cost distribution); Diamond
and Fudenberg (1989) for the dynamics (background only).

**Setting.** A continuum of agents is either *employed* (holding a good to
trade, share `e`) or *unemployed* (searching for a production opportunity).
Production opportunities arrive at rate `a > 0` and all cost `c > 0`; a
trader finds a partner at rate `b(e) = e` (thick-market externality) and
consumes `y > c`. With discount rate `r > 0`, the gain from holding a good
`cs = W_e − W_u` (the reservation cost) satisfies
`r cs = e (y − cs) − a · 𝟙[c ≤ cs] (cs − c)`,
and the employment flow is stationary: `e · e = a (1 − e) 𝟙[c ≤ cs]`
(`IsSS`).

**Results.**
* `no_trade`: `e = 0, cs = 0` is always a steady state: if nobody trades,
  producing is not worth it.
* `eH`: the active-market employment rate, the positive root of
  `e² + a e − a = 0`, with `0 < eH < 1`.
* `isSS_iff`: the steady states are exactly the no-trade one and the active
  one `e = eH`, `cs = (eH y + a c)/(r + eH + a)`, the latter existing iff
  `c ≤ cs`.
* `active_iff`: an active steady state exists **iff** `r c ≤ eH (y − c)`;
  then there are multiple equilibria (`multiple`).
* `csOf`, `csOf_spec`, `csOf_unique`: for any employment level `e ≥ 0`, the
  unique reservation cost solving the value equation (`isSS_cs` in steady
  state); `produce_iff`: agents produce iff
  `r c ≤ e (y − c)`. `csOf_strictMonoOn`: the reservation cost rises with
  employment, and so does the production decision (`produce_mono`) (strategic
  complementarity): more traders make production more attractive.
* `rWu`, `rWe`: flow values `r W_u = a max(cs − c, 0)`, `r W_e = e (y − cs)`.
  `active_pareto`: whenever the active steady state exists, it weakly
  Pareto-dominates no trade (the employed strictly gain);
  `active_better`: if `r c < eH (y − c)`, the unemployed strictly gain too.

**Deviations.** Degenerate cost distribution (all opportunities cost `c`)
and steady states only; transitional dynamics are not formalized. The
trading rate is specialized to `b(e) = e` (Diamond allows any increasing
`b` with `b(0) = 0`); this gives the closed form `eH`. The degenerate cost
distribution is what limits the model to at most one active steady state
(more come from a non-degenerate cost distribution). Indifferent agents (`cs = c`) are assumed to produce, so
the knife-edge `r c = eH (y − c)` counts as an active steady state.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace Econ
namespace Coconut

structure Params where
  a : ℝ
  r : ℝ
  y : ℝ
  c : ℝ
  ha : 0 < a
  hr : 0 < r
  hc : 0 < c
  hcy : c < y

namespace Params
variable (P : Params)

open Classical in
/-- Steady state: employment share `e` and reservation cost `cs`. -/
def IsSS (e cs : ℝ) : Prop :=
  0 ≤ e ∧ e ≤ 1 ∧ e * e = P.a * (1 - e) * (if P.c ≤ cs then 1 else 0) ∧
    P.r * cs = e * (P.y - cs) - P.a * (if P.c ≤ cs then cs - P.c else 0)

/-- **No trade is always an equilibrium.** -/
theorem no_trade : P.IsSS 0 0 := by
  have : ¬ P.c ≤ 0 := not_le.2 P.hc
  simp [IsSS, this]

/-- Active-market employment: the positive root of `e² + a e − a = 0`. -/
def eH : ℝ := (-P.a + Real.sqrt (P.a ^ 2 + 4 * P.a)) / 2

theorem sqrt_sq : Real.sqrt (P.a ^ 2 + 4 * P.a) ^ 2 = P.a ^ 2 + 4 * P.a :=
  Real.sq_sqrt (by nlinarith [P.ha])

theorem a_lt_sqrt : P.a < Real.sqrt (P.a ^ 2 + 4 * P.a) := by
  rw [Real.lt_sqrt P.ha.le]; nlinarith [P.ha]

theorem sqrt_lt : Real.sqrt (P.a ^ 2 + 4 * P.a) < P.a + 2 := by
  rw [Real.sqrt_lt' (by linarith [P.ha])]; nlinarith

theorem eH_pos : 0 < P.eH := by unfold eH; linarith [P.a_lt_sqrt]

theorem eH_lt_one : P.eH < 1 := by unfold eH; linarith [P.sqrt_lt]

theorem eH_sq : P.eH * P.eH = P.a * (1 - P.eH) := by
  unfold eH; nlinarith [P.sqrt_sq]

/-- `eH` is the only nonnegative root. -/
theorem eq_eH {e : ℝ} (he : 0 ≤ e) (h : e * e = P.a * (1 - e)) : e = P.eH := by
  have hfac : (e - P.eH) * (e + P.eH + P.a) = 0 := by
    have := P.eH_sq; nlinarith
  rcases mul_eq_zero.1 hfac with h1 | h1
  · linarith
  · linarith [P.eH_pos, P.ha]

/-- The reservation cost in an active steady state with employment `e`. -/
def cstar (e : ℝ) : ℝ := (e * P.y + P.a * P.c) / (P.r + e + P.a)

/-- **Characterization of steady states.** -/
theorem isSS_iff {e cs : ℝ} :
    P.IsSS e cs ↔ (e = 0 ∧ cs = 0) ∨ (e = P.eH ∧ cs = P.cstar P.eH ∧ P.c ≤ cs) := by
  constructor
  · rintro ⟨he0, he1, hflow, hval⟩
    by_cases hc : P.c ≤ cs
    · right
      simp only [hc, ite_true, mul_one] at hflow hval
      have he := P.eq_eH he0 hflow
      refine ⟨he, ?_, hc⟩
      subst he
      have : 0 < P.r + P.eH + P.a := by linarith [P.hr, P.eH_pos, P.ha]
      unfold cstar; rw [eq_div_iff this.ne']; linarith
    · left
      simp only [hc, ite_false, mul_zero, sub_zero] at hflow hval
      have he : e = 0 := by nlinarith
      subst he
      exact ⟨rfl, by nlinarith [P.hr]⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, hcs, hc⟩)
    · exact P.no_trade
    · refine ⟨P.eH_pos.le, P.eH_lt_one.le, ?_, ?_⟩
      · simp only [hc, ite_true, mul_one]; exact P.eH_sq
      · simp only [hc, ite_true]
        have : 0 < P.r + P.eH + P.a := by linarith [P.hr, P.eH_pos, P.ha]
        rw [hcs]; unfold cstar; field_simp; ring

theorem c_le_cstar_iff : P.c ≤ P.cstar P.eH ↔ P.r * P.c ≤ P.eH * (P.y - P.c) := by
  have : 0 < P.r + P.eH + P.a := by linarith [P.hr, P.eH_pos, P.ha]
  unfold cstar; rw [le_div_iff₀ this]; constructor <;> intro h <;> linarith

/-- **An active steady state exists iff `r c ≤ eH (y − c)`.** -/
theorem active_iff : (∃ e cs, P.IsSS e cs ∧ 0 < e) ↔ P.r * P.c ≤ P.eH * (P.y - P.c) := by
  constructor
  · rintro ⟨e, cs, h, he⟩
    rcases P.isSS_iff.1 h with ⟨rfl, -⟩ | ⟨-, hcs, hc⟩
    · exact absurd he (lt_irrefl 0)
    · rw [← P.c_le_cstar_iff, ← hcs]; exact hc
  · intro h
    exact ⟨P.eH, P.cstar P.eH, P.isSS_iff.2 (Or.inr ⟨rfl, rfl, P.c_le_cstar_iff.2 h⟩), P.eH_pos⟩

/-- **Multiple equilibria.** -/
theorem multiple (h : P.r * P.c ≤ P.eH * (P.y - P.c)) :
    P.IsSS 0 0 ∧ P.IsSS P.eH (P.cstar P.eH) ∧ (0 : ℝ) ≠ P.eH :=
  ⟨P.no_trade, P.isSS_iff.2 (Or.inr ⟨rfl, rfl, P.c_le_cstar_iff.2 h⟩), P.eH_pos.ne⟩

/-- **Strategic complementarity** in the closed form: `cstar` is increasing. -/
theorem cstar_strictMonoOn : StrictMonoOn P.cstar (Set.Ici 0) := by
  intro e₁ he₁ e₂ he₂ hlt
  simp only [Set.mem_Ici] at he₁ he₂
  have h1 : 0 < P.r + e₁ + P.a := by linarith [P.hr, P.ha]
  have h2 : 0 < P.r + e₂ + P.a := by linarith [P.hr, P.ha]
  unfold cstar
  rw [div_lt_div_iff₀ h1 h2]
  have : 0 < (e₂ - e₁) * (P.y * (P.r + P.a) - P.a * P.c) := by
    apply mul_pos (by linarith)
    nlinarith [P.hr, P.ha, P.hcy, P.hc]
  nlinarith

open Classical in
/-- The reservation cost given employment `e`: the solution of
`r cs = e (y − cs) − a 𝟙[c ≤ cs] (cs − c)`. -/
def csOf (e : ℝ) : ℝ := if P.r * P.c ≤ e * (P.y - P.c) then P.cstar e else e * P.y / (P.r + e)

theorem c_le_cstar_iff' {e : ℝ} (he : 0 ≤ e) : P.c ≤ P.cstar e ↔ P.r * P.c ≤ e * (P.y - P.c) := by
  have : 0 < P.r + e + P.a := by linarith [P.hr, P.ha]
  unfold cstar; rw [le_div_iff₀ this]; constructor <;> intro h <;> linarith

/-- Agents produce iff `r c ≤ e (y − c)`. -/
theorem produce_iff {e : ℝ} (he : 0 ≤ e) : P.c ≤ P.csOf e ↔ P.r * P.c ≤ e * (P.y - P.c) := by
  unfold csOf
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => (P.c_le_cstar_iff' he).2 h⟩
  · refine ⟨fun h' => ?_, fun h' => absurd h' h⟩
    have : 0 < P.r + e := by linarith [P.hr]
    rw [le_div_iff₀ this] at h'
    exact absurd (by linarith) h

open Classical in
/-- `csOf e` solves the value equation. -/
theorem csOf_spec {e : ℝ} (he : 0 ≤ e) :
    P.r * P.csOf e = e * (P.y - P.csOf e) -
      P.a * (if P.c ≤ P.csOf e then P.csOf e - P.c else 0) := by
  by_cases h : P.r * P.c ≤ e * (P.y - P.c)
  · have hp := (P.produce_iff he).2 h
    simp only [hp, ite_true]
    have : 0 < P.r + e + P.a := by linarith [P.hr, P.ha]
    simp only [csOf, h, ite_true, cstar]; field_simp; ring
  · have hp : ¬ P.c ≤ P.csOf e := fun h' => h ((P.produce_iff he).1 h')
    simp only [hp, ite_false]
    have : 0 < P.r + e := by linarith [P.hr]
    simp only [csOf, h, ite_false]; field_simp; ring

open Classical in
/-- `csOf e` is the **only** solution of the value equation. -/
theorem csOf_unique {e cs : ℝ} (he : 0 ≤ e)
    (h : P.r * cs = e * (P.y - cs) - P.a * (if P.c ≤ cs then cs - P.c else 0)) :
    cs = P.csOf e := by
  by_cases hc : P.c ≤ cs
  · simp only [hc, ite_true] at h
    have h0 : 0 < P.r + e + P.a := by linarith [P.hr, P.ha]
    have hcs : cs = P.cstar e := by unfold cstar; rw [eq_div_iff h0.ne']; linarith
    have hp : P.r * P.c ≤ e * (P.y - P.c) := (P.c_le_cstar_iff' he).1 (hcs ▸ hc)
    simp only [csOf, hp, ite_true]; exact hcs
  · simp only [hc, ite_false, mul_zero, sub_zero] at h
    have h0 : 0 < P.r + e := by linarith [P.hr]
    have hp : ¬ P.r * P.c ≤ e * (P.y - P.c) := fun hp => by
      have := (P.produce_iff he).2 hp
      simp only [csOf, hp, ite_true] at this
      have hcs : cs = P.cstar e := by
        exfalso
        have : P.c ≤ e * P.y / (P.r + e) := by
          rw [le_div_iff₀ h0]; linarith
        apply hc
        rw [le_div_iff₀ h0] at this
        nlinarith
      exact hc (hcs ▸ this)
    simp only [csOf, hp, ite_false]
    rw [eq_div_iff h0.ne']; linarith

/-- In any steady state the reservation cost is `csOf e`. -/
theorem isSS_cs {e cs : ℝ} (h : P.IsSS e cs) : cs = P.csOf e := P.csOf_unique h.1 h.2.2.2

/-- The production decision is monotone in employment. -/
theorem produce_mono {e e' : ℝ} (he : 0 ≤ e) (hee : e ≤ e') (h : P.c ≤ P.csOf e) :
    P.c ≤ P.csOf e' := by
  have hyc : 0 < P.y - P.c := by linarith [P.hcy]
  rw [P.produce_iff (he.trans hee)]
  have := (P.produce_iff he).1 h
  nlinarith

/-- **Strategic complementarity**: the reservation cost rises with employment. -/
theorem csOf_strictMonoOn : StrictMonoOn P.csOf (Set.Ici 0) := by
  intro e₁ he₁ e₂ he₂ hlt
  have he₁' : 0 ≤ e₁ := he₁
  have he₂' : 0 ≤ e₂ := he₂
  have hyc : 0 < P.y - P.c := by linarith [P.hcy]
  by_cases h1 : P.r * P.c ≤ e₁ * (P.y - P.c)
  · have h2 : P.r * P.c ≤ e₂ * (P.y - P.c) := by nlinarith
    simp only [csOf, h1, h2, ite_true]
    exact P.cstar_strictMonoOn he₁ he₂ hlt
  · have hlt1 : P.csOf e₁ < P.c := lt_of_not_ge fun h => h1 ((P.produce_iff he₁').1 h)
    by_cases h2 : P.r * P.c ≤ e₂ * (P.y - P.c)
    · exact lt_of_lt_of_le hlt1 ((P.produce_iff he₂').2 h2)
    · simp only [csOf, h1, h2, ite_false]
      have a1 : 0 < P.r + e₁ := by linarith [P.hr]
      have a2 : 0 < P.r + e₂ := by linarith [P.hr]
      rw [div_lt_div_iff₀ a1 a2]
      have : 0 < (e₂ - e₁) * (P.y * P.r) := mul_pos (by linarith) (by nlinarith [P.hr, P.hc])
      nlinarith

open Classical in
/-- Flow value of an unemployed agent, `r W_u = a max(cs − c, 0)`. -/
def rWu (cs : ℝ) : ℝ := P.a * (if P.c ≤ cs then cs - P.c else 0)

/-- Flow value of an employed agent, `r W_e = e (y − cs)`. -/
def rWe (e cs : ℝ) : ℝ := e * (P.y - cs)

theorem rWu_no_trade : P.rWu 0 = 0 := by
  have : ¬ P.c ≤ 0 := not_le.2 P.hc
  simp [rWu, this]

theorem rWe_no_trade : P.rWe 0 0 = 0 := by simp [rWe]

theorem cstar_lt_y {e : ℝ} (he : 0 ≤ e) : P.cstar e < P.y := by
  have : 0 < P.r + e + P.a := by linarith [P.hr, P.ha]
  unfold cstar; rw [div_lt_iff₀ this]; nlinarith [P.hr, P.ha, P.hcy, P.hc]

/-- **Weak Pareto dominance**: whenever the active steady state exists, the
unemployed are weakly and the employed strictly better off than with no
trade. -/
theorem active_pareto (h : P.r * P.c ≤ P.eH * (P.y - P.c)) :
    P.rWu 0 ≤ P.rWu (P.cstar P.eH) ∧ P.rWe 0 0 < P.rWe P.eH (P.cstar P.eH) := by
  have hc := P.c_le_cstar_iff.2 h
  refine ⟨?_, ?_⟩
  · rw [P.rWu_no_trade]; unfold rWu; simp only [hc, ite_true]
    exact mul_nonneg P.ha.le (by linarith)
  · rw [P.rWe_no_trade]; unfold rWe
    exact mul_pos P.eH_pos (by linarith [P.cstar_lt_y P.eH_pos.le])

/-- **Strict gains for the unemployed** when `r c < eH (y − c)`. -/
theorem active_better (h : P.r * P.c < P.eH * (P.y - P.c)) :
    P.rWu 0 < P.rWu (P.cstar P.eH) := by
  have : P.c < P.cstar P.eH := by
    have h0 : 0 < P.r + P.eH + P.a := by linarith [P.hr, P.eH_pos, P.ha]
    unfold cstar; rw [lt_div_iff₀ h0]; linarith
  rw [P.rWu_no_trade]; unfold rWu; simp only [this.le, ite_true]
  exact mul_pos P.ha (by linarith)

end Params
end Coconut
end Econ

end
