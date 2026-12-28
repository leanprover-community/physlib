/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import PhyslibAlpha.Relativity.Modified.Common.StandardMu
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# MOND interpolating functions

The simple and exponential interpolating functions with their bounds and limits.

## i. Overview

The simple interpolating function `μ(x) = x / (1 + x)` and the exponential interpolating
function `μ(x) = 1 - exp(-x)` interpolate between `μ(x) ~ x` at low accelerations and
`μ(x) → 1` in the Newtonian regime `x → ∞`. The standard interpolating function `standardMu` is
defined in `Modified.Common.StandardMu`.

## ii. Key results

- `simpleMu`, `exponentialMu` : the simple and exponential interpolating functions.
- `simpleMu_zero`, `simpleMu_div`, `simpleMu_bounds`, `simpleMu_le_self`,
  `tendsto_simpleMu_div_self`, `tendsto_simpleMu_atTop` : algebraic identities, bounds, and limits
  of the simple interpolating function.
- `exponentialMu_zero`, `exponentialMu_pos`, `exponentialMu_bounds`, `exponentialMu_le_self`,
  `tendsto_exponentialMu_div_self`, `tendsto_exponentialMu_atTop` : bounds and limits of the
  exponential interpolating function.

## iii. Table of contents

- A. Interpolating functions

## iv. References

* Mordehai Milgrom, *A Modification of the Newtonian Dynamics as a Possible Alternative to the
  Hidden Mass Hypothesis*, *The Astrophysical Journal* 270, pp. 365-370 (1983), Sec. II
  (https://doi.org/10.1086/161130). [ref: Milgrom1983a]
* Benoit Famaey and Stacy S. McGaugh, *Modified Newtonian Dynamics (MOND): Observational
  Phenomenology and Relativistic Extensions*, *Living Reviews in Relativity* 15, 10 (2012),
  Sec. 6.2 (https://arxiv.org/pdf/1112.3960#page=47). [ref: FamaeyMcGaugh2012]
-/

@[expose] public section

namespace GeneralRelativity.Modified

namespace MOND

open GeneralRelativity.Modified.Common

/-!

## A. Interpolating functions

Bounds, deep-MOND asymptotics (`x → 0`), and Newtonian limits (`x → ∞`) for `simpleMu` and
`exponentialMu`.

-/

/-- The simple MOND interpolating function `simpleMu x = x / (1 + x)`. -/
noncomputable def simpleMu (x : ℝ) : ℝ := x / (1 + x)

/-- The simple interpolating function vanishes at zero. -/
lemma simpleMu_zero : simpleMu 0 = 0 := by
  simp [simpleMu]

/-- Evaluating `simpleMu` on an acceleration ratio `x / a0` gives `x / (a0 + x)`. -/
lemma simpleMu_div {x a0 : ℝ} (ha0 : a0 ≠ 0) (hden : a0 + x ≠ 0) :
    simpleMu (x / a0) = x / (a0 + x) := by
  simp only [simpleMu]
  field_simp [ha0, hden]

/-- For positive acceleration ratio `x`, `simpleMu x` lies strictly between `0` and `1`. -/
lemma simpleMu_bounds {x : ℝ} (hx : 0 < x) : 0 < simpleMu x ∧ simpleMu x < 1 := by
  have h1 : 0 < 1 + x := by linarith
  refine ⟨div_pos hx h1, ?_⟩
  rw [simpleMu, div_lt_one h1]
  linarith

/-- The simple interpolating function is bounded by the identity on the nonnegative axis. -/
lemma simpleMu_le_self {x : ℝ} (hx : 0 ≤ x) : simpleMu x ≤ x := by
  have h1 : 0 < 1 + x := by linarith
  rw [simpleMu, div_le_iff₀ h1]
  nlinarith [sq_nonneg x]

/-- In the deep-MOND limit `x → 0` through nonzero values, `simpleMu x / x` approaches `1`. -/
lemma tendsto_simpleMu_div_self :
    Filter.Tendsto (fun x => simpleMu x / x) (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds 1) := by
  have h : (fun x => simpleMu x / x) =ᶠ[nhdsWithin 0 ({0}ᶜ : Set ℝ)]
      (fun x => 1 / (1 + x)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := by simpa using hx
    simp only [simpleMu]
    field_simp [hx0]
  have h' : Filter.Tendsto (fun x : ℝ => 1 / (1 + x))
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds 1) := by
    have hc : ContinuousAt (fun x : ℝ => 1 / (1 + x)) 0 :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
    simpa using (hc.tendsto.mono_left (nhdsWithin_le_nhds (a := 0) (s := ({0}ᶜ : Set ℝ))))
  exact h'.congr' h.symm

/-- In the Newtonian regime `x → ∞`, `simpleMu x` approaches `1`. -/
lemma tendsto_simpleMu_atTop :
    Filter.Tendsto simpleMu Filter.atTop (nhds 1) := by
  have hden : Filter.Tendsto (fun x : ℝ => 1 + x) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.2 fun b => Filter.eventually_atTop.2 ⟨b - 1, fun x hx => by linarith⟩
  have h1 : Filter.Tendsto (fun x : ℝ => 1 / (1 + x)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  have hsub : Filter.Tendsto (fun x : ℝ => 1 - 1 / (1 + x)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub h1
  refine Filter.Tendsto.congr' ?_ hsub
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
  have hden : 1 + x ≠ 0 := by linarith
  simp only [simpleMu]
  field_simp
  ring

/-- The exponential MOND interpolating function `exponentialMu x = 1 - exp (-x)`. -/
noncomputable def exponentialMu (x : ℝ) : ℝ := 1 - Real.exp (-x)

/-- The exponential interpolating function vanishes at zero. -/
lemma exponentialMu_zero : exponentialMu 0 = 0 := by
  simp [exponentialMu]

/-- For positive acceleration ratio `x`, `exponentialMu x` is positive. -/
lemma exponentialMu_pos {x : ℝ} (hx : 0 < x) : 0 < exponentialMu x := by
  simp only [exponentialMu]
  have h : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- For positive acceleration ratio `x`, `exponentialMu x` lies strictly between `0` and `1`. -/
lemma exponentialMu_bounds {x : ℝ} (hx : 0 < x) :
    0 < exponentialMu x ∧ exponentialMu x < 1 := by
  refine ⟨exponentialMu_pos hx, ?_⟩
  simp only [exponentialMu]
  have hpos : 0 < Real.exp (-x) := Real.exp_pos _
  linarith

/-- The exponential interpolating function is bounded by the identity everywhere. -/
lemma exponentialMu_le_self (x : ℝ) : exponentialMu x ≤ x := by
  have h := Real.add_one_le_exp (-x)
  simp only [exponentialMu]
  linarith

/-- In the deep-MOND limit `x → 0` through nonzero values, `exponentialMu x / x` approaches
`1`. -/
lemma tendsto_exponentialMu_div_self :
    Filter.Tendsto (fun x => exponentialMu x / x) (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds 1) := by
  have hlin : HasDerivAt (fun x : ℝ => -x) (-1) 0 := hasDerivAt_neg' (0 : ℝ)
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-1) 0 := by
    have h := hlin.exp
    simpa only [neg_zero, Real.exp_zero, one_mul] using h
  have hderiv : HasDerivAt exponentialMu 1 0 := by
    have h := hexp.const_sub (1 : ℝ)
    have h' : HasDerivAt (fun x : ℝ => exponentialMu x) 1 0 := by
      simpa [exponentialMu] using h
    exact h'
  have hslope := hderiv.tendsto_slope_zero
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := by simpa using hx
  simp only [exponentialMu, smul_eq_mul]
  field_simp [hx0]
  simp only [neg_zero, zero_add, Real.exp_zero]
  ring

/-- In the Newtonian regime `x → ∞`, `exponentialMu x` approaches `1`. -/
lemma tendsto_exponentialMu_atTop :
    Filter.Tendsto exponentialMu Filter.atTop (nhds 1) := by
  have hexp : Filter.Tendsto (fun x : ℝ => Real.exp (-x)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hsub : Filter.Tendsto (fun x : ℝ => exponentialMu x) Filter.atTop (nhds 1) := by
    simpa [exponentialMu] using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
  exact hsub

end MOND

end GeneralRelativity.Modified
