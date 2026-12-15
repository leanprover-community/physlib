/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Variation of parameters for scalar waves

Build a complex solution of a driven second-order equation from two free waves.

## i. Overview

Use the convention W = u'v − v'u. Two integration endpoints allow a split
propagator as well as an initial value problem. All hypotheses are local to
an open interval, so the coefficients can be singular at its endpoints.

## ii. Key results

- `solution` gives both derivatives and the source with its sign.
- `initial` fixes the two homogeneous constants from initial data.

## iii. Table of contents

- A. Free waves and their integrals
- B. Source and initial data

## iv. References

- Mathlib, `intervalIntegral.integral_hasDerivAt_right` and
  `intervalIntegral.integral_hasDerivAt_left`.
-/

open Set MeasureTheory
@[expose] public noncomputable section
namespace VariationOfParameters

/-!
## A. Free waves and their integrals
-/

/-- A wave and its velocity solve u'' = P u' + Q u. -/
structure Free (s : Set ℝ) (P Q u du : ℝ → ℂ) : Prop where
  d : ∀ x ∈ s, HasDerivAt u (du x) x
  dd : ∀ x ∈ s, HasDerivAt du (P x * du x + Q x * u x) x

/-- Signed Wronskian with the derivative on the first wave in the positive term. -/
def signedWronskian (u du v dv : ℝ → ℂ) (x : ℝ) := du x * v x - dv x * u x

/-- Coefficient obtained by integrating up to the observation time. -/
def left (a : ℝ) (A : ℂ) (v f : ℝ → ℂ) (x : ℝ) := A + ∫ t in a..x, v t * f t

/-- Coefficient obtained by integrating from the observation time. -/
def right (b : ℝ) (B : ℂ) (u f : ℝ → ℂ) (x : ℝ) := B + ∫ t in x..b, u t * f t

/-- Linear combination with time-dependent coefficients. -/
def combine (u v L R : ℝ → ℂ) (x : ℝ) := u x * L x + v x * R x

/-!
## B. Source and initial data
-/

variable {s : Set ℝ} {a b : ℝ} {P Q u du v dv F : ℝ → ℂ}

/-- The two moving boundaries cancel in the first derivative and give F in the second. -/
lemma solution (hs : IsOpen s) (hc : OrdConnected s) (ha : a ∈ s) (hb : b ∈ s)
    (hu : Free s P Q u du) (hv : Free s P Q v dv)
    (hw : ∀ x ∈ s, signedWronskian u du v dv x ≠ 0) (hF : ContinuousOn F s)
    (A B : ℂ) (x : ℝ) (hx : x ∈ s) :
    let f := fun t => F t / signedWronskian u du v dv t
    let L := left a A v f
    let R := right b B u f
    let G := combine u v L R
    let dG := combine du dv L R
    HasDerivAt G (dG x) x ∧ HasDerivAt dG (P x * dG x + Q x * G x + F x) x := by
  intro f L R G dG
  have cu : ContinuousOn u s := fun y hy => (hu.d y hy).continuousAt.continuousWithinAt
  have cv : ContinuousOn v s := fun y hy => (hv.d y hy).continuousAt.continuousWithinAt
  have cd : ContinuousOn du s := fun y hy => (hu.dd y hy).continuousAt.continuousWithinAt
  have ce : ContinuousOn dv s := fun y hy => (hv.dd y hy).continuousAt.continuousWithinAt
  have cf : ContinuousOn f s := hF.div ((cd.mul cv).sub (ce.mul cu)) hw
  have dl : HasDerivAt L (v x * f x) x :=
    (intervalIntegral.integral_hasDerivAt_right
      (((cv.mul cf).mono (hc.uIcc_subset ha hx)).intervalIntegrable)
      ((cv.mul cf).stronglyMeasurableAtFilter hs x hx)
      ((cv.mul cf).continuousAt (hs.mem_nhds hx))).const_add A
  have dr : HasDerivAt R (-(u x * f x)) x :=
    (intervalIntegral.integral_hasDerivAt_left
      (((cu.mul cf).mono (hc.uIcc_subset hx hb)).intervalIntegrable)
      ((cu.mul cf).stronglyMeasurableAtFilter hs x hx)
      ((cu.mul cf).continuousAt (hs.mem_nhds hx))).const_add B
  constructor
  · apply (((hu.d x hx).mul dl).add ((hv.d x hx).mul dr)).congr_deriv
    unfold dG combine
    ring
  · apply (((hu.dd x hx).mul dl).add ((hv.dd x hx).mul dr)).congr_deriv
    have e : (du x * v x - dv x * u x) * f x = F x :=
      mul_div_cancel₀ _ (hw x hx)
    unfold G dG combine
    linear_combination e

/-- With common endpoint a the constructed position and velocity equal the requested data. -/
lemma initial (hw : signedWronskian u du v dv a ≠ 0) (y dy : ℂ) (f : ℝ → ℂ) :
    let A := (dy * v a - y * dv a) / signedWronskian u du v dv a
    let B := (y * du a - dy * u a) / signedWronskian u du v dv a
    let L := left a A v f
    let R := right a B u f
    combine u v L R a = y ∧ combine du dv L R a = dy := by
  simp only [combine, left, right, intervalIntegral.integral_same, add_zero]
  constructor <;> field_simp <;> unfold signedWronskian <;> ring

end VariationOfParameters
