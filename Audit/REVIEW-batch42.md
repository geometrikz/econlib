# Review: batch 42, Myerson–Satterthwaite with ex post budget balance (AGV)

## Files
- `EconLean/Mechanism/MyersonSatterthwaiteExPost.lean` (new)
- `EconLean/Mechanism/MyersonSatterthwaiteConverse.lean` (docstring only: removes the "ex post not formalized" note)
- `EconLean/Audit/Statements/Batch42.lean` (frozen statements)
- Blueprint entry `thm:ms-expost` in `mechanism.tex`

## What is formalized
- **`TradeMechanism.agv M`: AGV-style balancing.** It keeps the allocation and sets tB = tS = PB(v) + RS(c) − E[PB].
- **Interim effect on each trader.**
  - `agv_PB`: the buyer's interim payment falls by E[PB] − E[RS].
  - `agv_RS`: the seller's interim receipt is unchanged.
- **Properties carried over from `M`.**
  - `agv_isEfficientOn` and `agv_isBICOn`: efficiency and Bayesian IC are kept.
  - `agv_isInterimIROn`: interim IR is kept when `M` is ex ante budget balanced.
  - `agv_integrable` and `agv_sections_integrable`: the transfers are jointly integrable, and so is every section.
- **`exists_efficient_mechanism_expost_iff`.** With atomless types, a mechanism that is efficient, BIC and interim IR, has tB = tS at every profile, and has integrable transfers exists iff E[(v−c)⁺] ≤ E[(aB−c)⁺] + E[(v−bS)⁺].
  - The ⇐ direction is AGV applied to VCG with fees (`_of_le`, which needs no atomlessness and also returns sectionwise integrability).
  - The ⇒ direction is `myerson_satterthwaite_supports_expost`.

## Check 1: context-isolated adversarial statement review
Two reviewers saw the proof-stripped files only. Both returned OK.

- **Reviewer A: OK.**
  - (minor) Joint integrability makes sections integrable only for μB-almost every v. Off-support types could therefore carry junk zero values of PB. **Fixed:** `_of_le` now also returns integrability of every section (`agv_sections_integrable`).
  - (minor, optional) Measurability of `x` is not stated. It is harmless here, so this was not done.
  - (cosmetic) Mention integrability in the docstring. **Done.**
- **Reviewer B: OK.** It sanity-checked two cases:
  - U[0,1]²: the condition fails, so no mechanism exists.
  - v~U[2,3], c~U[0,1]: 2 ≤ 3, so a mechanism exists, consistent with `postedPrice_ok`.
  
  Its findings:
  - (cosmetic) Call it "AGV-style" balancing, the ex ante to ex post step. **Done.**
  - (minor) Budget balance is imposed on all of ℝ², not only on the supports. This weakens the impossibility side slightly. **Documented** in the module docstring.
  - (minor) Document joint integrability as a regularity condition. **Done.**

## Check 2: mechanical
- Full `lake build`: 8680 jobs, 0 warnings.
- `#print axioms` on the headline declarations shows only propext, Classical.choice and Quot.sound.
- `leanchecker EconLean.Mechanism.MyersonSatterthwaiteExPost` exits 0.
- nanoda checked 36940 declarations with no typechecker errors. There is one "Unable to print axioms" pretty-printer error, which is expected.
- `leanblueprint pdf` builds.
- Frozen statements: `expost_iff`, `expost_of_le`, `agv_isBICOn`, `agv_isInterimIROn`, `agv_RS`.

## Not formalized
- Ex post IR. AGV transfers can make a trader lose ex post.
- Budget balance restricted to the type intervals.
