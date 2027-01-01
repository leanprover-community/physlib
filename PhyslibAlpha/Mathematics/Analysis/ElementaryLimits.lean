/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.Tactic.FieldSimp

/-!

# Limits near zero

Limits of `sinh` and `sin` near zero and simple scaling limits.

## i. Overview

The limits `sinh (x c) / x → c` and `sin (x c) / x → c` as `x → 0`, together with their squared
forms, arise when coordinates are rescaled near zero. The limit `c + a² d → c` records the leading
correction in the focal parameter `a`.

## ii. Key results

- `Real.tendsto_sinh_mul_div`, `Real.tendsto_sin_mul_div` : `sinh (x c) / x → c` and
  `sin (x c) / x → c` as `x → 0`, `x ≠ 0`.
- `Real.tendsto_sinh_sq_div_sq`, `Real.tendsto_sin_sq_div_sq` : the squared forms
  `sinh (x c)² / x² → c²` and `sin (x c)² / x² → c²`.
- `Real.tendsto_const_add_sq_mul` : `c + a² d → c` as `a → 0`, `a ≠ 0`.

## iii. Table of contents

- A. Limits near zero

## iv. References

* NIST Digital Library of Mathematical Functions, Ch. 4 (elementary functions).
  [ref: nist_dlmf]
-/

@[expose] public section

open scoped Topology
open Filter

namespace Real

/-!

## A. Limits near zero

The limits `sinh (x c) / x → c` and `sin (x c) / x → c` as `x → 0`, together with their squared
forms, arise when coordinates are rescaled near zero.

-/

/-- Scaling by a nonzero constant preserves the punctured neighbourhood of zero. -/
private lemma tendsto_mul_right_nhdsNE_zero {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun x : ℝ => x * c) (𝓝[≠] 0) (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun x : ℝ => x * c) := continuous_id.mul continuous_const
    have h0 : Tendsto (fun x : ℝ => x * c) (𝓝 0) (𝓝 0) := by
      simpa using hcont.tendsto (0 : ℝ)
    exact h0.mono_left nhdsWithin_le_nhds
  · filter_upwards [eventually_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by simpa using hx) hc

/-- If `f(x)/x → 1` near zero, then `f(x c)/x → c` for any `c`. -/
private lemma tendsto_comp_mul_div {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf : Tendsto (fun x : ℝ => f x / x) (𝓝[≠] 0) (𝓝 1)) (c : ℝ) :
    Tendsto (fun x : ℝ => f (x * c) / x) (𝓝[≠] 0) (𝓝 c) := by
  by_cases hc : c = 0
  · subst c
    simp [hf0]
  · have hmap : Tendsto (fun x : ℝ => x * c) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_mul_right_nhdsNE_zero hc
    have h1 : Tendsto (fun x : ℝ => f (x * c) / (x * c)) (𝓝[≠] 0) (𝓝 1) := by
      simpa [Function.comp_def] using hf.comp hmap
    have h2 : Tendsto (fun x : ℝ => c * (f (x * c) / (x * c)))
        (𝓝[≠] 0) (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := c)).mul h1
    refine h2.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := by simpa using hx
    field_simp [hc, hx0]

/-- The limit `sinh x / x → 1` as `x → 0`, `x ≠ 0`. -/
lemma tendsto_sinh_div_nhdsNE_zero :
    Tendsto (fun x : ℝ => sinh x / x) (𝓝[≠] 0) (𝓝 1) :=
  (hasDerivAt_iff_tendsto_slope.mp (by simpa using hasDerivAt_sinh 0)).congr
    fun _ => by simp [slope_def_field]

/-- The limit `sinh (x c) / x → c` as `x → 0`, `x ≠ 0`. -/
lemma tendsto_sinh_mul_div (c : ℝ) :
    Tendsto (fun x : ℝ => sinh (x * c) / x) (𝓝[≠] 0) (𝓝 c) :=
  tendsto_comp_mul_div (by simp) tendsto_sinh_div_nhdsNE_zero c

/-- The limit `sin (x c) / x → c` as `x → 0`, `x ≠ 0`. -/
lemma tendsto_sin_mul_div (c : ℝ) :
    Tendsto (fun x : ℝ => sin (x * c) / x) (𝓝[≠] 0) (𝓝 c) :=
  tendsto_comp_mul_div (by simp) tendsto_sin_div_nhdsNE_zero c

/-- If `f(x)/x → c` near zero, then `f(x)²/x² → c²`. -/
private lemma tendsto_sq_div_sq_of {f : ℝ → ℝ} {c : ℝ}
    (hf : Tendsto (fun x : ℝ => f x / x) (𝓝[≠] 0) (𝓝 c)) :
    Tendsto (fun x : ℝ => f x ^ 2 / x ^ 2) (𝓝[≠] 0) (𝓝 (c ^ 2)) := by
  have h := hf.pow 2
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := by simpa using hx
  field_simp [hx0]

/-- The limit `sinh (x c)² / x² → c²` as `x → 0`, `x ≠ 0`. -/
lemma tendsto_sinh_sq_div_sq (c : ℝ) :
    Tendsto (fun x : ℝ => sinh (x * c) ^ 2 / x ^ 2) (𝓝[≠] 0) (𝓝 (c ^ 2)) :=
  tendsto_sq_div_sq_of (tendsto_sinh_mul_div c)

/-- The limit `sin (x c)² / x² → c²` as `x → 0`, `x ≠ 0`. -/
lemma tendsto_sin_sq_div_sq (c : ℝ) :
    Tendsto (fun x : ℝ => sin (x * c) ^ 2 / x ^ 2) (𝓝[≠] 0) (𝓝 (c ^ 2)) :=
  tendsto_sq_div_sq_of (tendsto_sin_mul_div c)

/-- For any `c` and `d`, `c + a² d → c` as `a → 0` through nonzero values. -/
lemma tendsto_const_add_sq_mul (c d : ℝ) :
    Tendsto (fun a : ℝ => c + a ^ 2 * d) (𝓝[≠] 0) (𝓝 c) := by
  have hid : Tendsto (fun a : ℝ => a) (𝓝[≠] 0) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := (tendsto_const_nhds (x := c)).add
    ((hid.pow 2).mul (tendsto_const_nhds (x := d)))
  simpa using h

end Real
