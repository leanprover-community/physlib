/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!

# The standard MOND interpolating function

The standard interpolating function `μ(x) = x / √(1 + x²)` shared by the MOND branches.

## i. Overview

The standard interpolating function interpolates between the deep-MOND regime `μ(x) ~ x` at small
acceleration and the Newtonian regime `μ(x) → 1` at large acceleration. Keeping the definition
and its elementary bounds and limits in one place lets the MOND phenomenology and the MOND field
theory use the same function without repeating its properties.

## ii. Key results

- `standardMu` : the standard interpolating function `μ(x) = x / √(1 + x²)`.
- `standardMu_zero`, `standardMu_pos`, `standardMu_bounds` : the value at zero, positivity, and the
  bounds `0 < μ(x) < 1` for positive acceleration.
- `standardMu_le_self` : `μ(x) ≤ x` on the nonnegative axis.
- `tendsto_standardMu_div_self` : the deep-MOND limit `μ(x) / x → 1` as `x → 0`.
- `tendsto_standardMu_atTop` : the Newtonian limit `μ(x) → 1` as `x → ∞`.

## iii. Table of contents

- A. Definition
- B. Elementary bounds and limits

## iv. References

* Mordehai Milgrom, *A Modification of the Newtonian Dynamics as a Possible Alternative to the
  Hidden Mass Hypothesis*, *The Astrophysical Journal* 270, pp. 365-370 (1983), Sec. II
  (https://doi.org/10.1086/161130). [ref: Milgrom1983a]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace Common

/-!

## A. Definition

The standard interpolating function is the rational-square-root profile used in the MOND
phenomenology and in the AQUAL field equation.

-/

/-- The standard MOND interpolating function `μ(x) = x / √(1 + x²)`. -/
noncomputable def standardMu (x : ℝ) : ℝ := x / Real.sqrt (1 + x ^ 2)

/-- The standard MOND interpolating function vanishes at zero acceleration. -/
lemma standardMu_zero : standardMu 0 = 0 := by
  simp [standardMu]

/-- The standard MOND interpolating function is positive for positive acceleration. -/
lemma standardMu_pos {x : ℝ} (hx : 0 < x) : 0 < standardMu x := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hsq : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hpos
  exact div_pos hx hsq

/-- For positive acceleration, the standard interpolating function lies strictly between `0`
and `1`. -/
lemma standardMu_bounds {x : ℝ} (hx : 0 < x) : 0 < standardMu x ∧ standardMu x < 1 := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hsq : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hpos
  refine ⟨standardMu_pos hx, ?_⟩
  rw [standardMu, div_lt_one hsq, Real.lt_sqrt hx.le]
  linarith

/-!

## B. Elementary bounds and limits

The standard interpolating function is bounded by the identity on the nonnegative axis, approaches
`μ(x) ~ x` in the deep-MOND regime at small arguments, and approaches `1` in the Newtonian regime
at large arguments.

-/

/-- The standard interpolating function is bounded by the identity on the nonnegative axis:
`μ(x) ≤ x` for `x ≥ 0`. -/
lemma standardMu_le_self {x : ℝ} (hx : 0 ≤ x) : standardMu x ≤ x := by
  simp only [standardMu]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < Real.sqrt (1 + x ^ 2))]
  simpa using mul_le_mul_of_nonneg_left
    (Real.one_le_sqrt (x := 1 + x ^ 2) |>.mpr (by nlinarith : (1 : ℝ) ≤ 1 + x ^ 2)) hx

/-- Deep-MOND (small-argument) limit of the standard interpolating function: `μ(x) / x → 1` as
`x → 0` through nonzero values, so `μ(x) ~ x` at small arguments. -/
lemma tendsto_standardMu_div_self :
    Filter.Tendsto (fun x => standardMu x / x) (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds 1) := by
  have h : (fun x => standardMu x / x) =ᶠ[nhdsWithin 0 ({0}ᶜ : Set ℝ)]
      (fun x => 1 / Real.sqrt (1 + x ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [standardMu]
    field_simp [hx]
    exact div_self (by simpa using hx)
  have h' : Filter.Tendsto (fun x => 1 / Real.sqrt (1 + x ^ 2))
      (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds 1) := by
    have h2c : Continuous (fun x : ℝ => Real.sqrt (1 + x ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
    have h3c : Continuous (fun x : ℝ => 1 / Real.sqrt (1 + x ^ 2)) :=
      continuous_const.div h2c (fun x => by positivity)
    simpa using (h3c.tendsto 0).mono_left (nhdsWithin_le_nhds (a := 0) (s := ({0}ᶜ : Set ℝ)))
  exact h'.congr' h.symm

/-- Newtonian (large-argument) limit of the standard interpolating function: `μ(x) → 1` as
`x → ∞`. -/
lemma tendsto_standardMu_atTop : Filter.Tendsto standardMu Filter.atTop (nhds 1) := by
  have heq : ∀ᶠ x : ℝ in Filter.atTop,
      standardMu x = 1 / Real.sqrt (1 + (1 / x) ^ 2) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    have hsqrt : Real.sqrt (1 + (1 / x) ^ 2) = Real.sqrt (1 + x ^ 2) / x := by
      have hleft : 0 ≤ Real.sqrt (1 + (1 / x) ^ 2) := Real.sqrt_nonneg _
      have hright : 0 ≤ Real.sqrt (1 + x ^ 2) / x := by positivity
      refine (sq_eq_sq₀ hleft hright).mp ?_
      calc
        (Real.sqrt (1 + (1 / x) ^ 2)) ^ 2 = 1 + (1 / x) ^ 2 :=
          Real.sq_sqrt (by positivity)
        _ = (1 + x ^ 2) / x ^ 2 := by
          field_simp [ne_of_gt hx]
          ring
        _ = (Real.sqrt (1 + x ^ 2)) ^ 2 / x ^ 2 := by
          rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + x ^ 2)]
        _ = (Real.sqrt (1 + x ^ 2) / x) ^ 2 := by
          rw [div_pow]
    rw [standardMu, hsqrt]
    have hsqrtpos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [ne_of_gt hx, ne_of_gt hsqrtpos]
  have hinv : Filter.Tendsto (fun x : ℝ => 1 / x) Filter.atTop (nhds 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hsq : Filter.Tendsto (fun x : ℝ => (1 / x) ^ 2) Filter.atTop (nhds 0) := by
    simpa using hinv.pow 2
  have harg : Filter.Tendsto (fun x : ℝ => 1 + (1 / x) ^ 2) Filter.atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hsq
    simpa using h
  have hcont : ContinuousAt (fun y : ℝ => 1 / Real.sqrt y) 1 :=
    continuousAt_const.div Real.continuous_sqrt.continuousAt (by norm_num)
  have hlim : Filter.Tendsto (fun x : ℝ => 1 / Real.sqrt (1 + (1 / x) ^ 2))
      Filter.atTop (nhds 1) := by
    have hcont_t : Filter.Tendsto (fun y : ℝ => 1 / Real.sqrt y) (nhds 1) (nhds 1) := by
      simpa using hcont.tendsto
    simpa only [Function.comp_def] using hcont_t.comp harg
  have heq' : (fun x : ℝ => 1 / Real.sqrt (1 + (1 / x) ^ 2)) =ᶠ[Filter.atTop] standardMu := by
    filter_upwards [heq] with x hx
    exact hx.symm
  exact Filter.Tendsto.congr' heq' hlim

end Common

end Modified

end GeneralRelativity
