/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Mathematics.Analysis.VariationOfParameters

/-!
# Green's identity and reconstruction on a finite interval

## i. Overview

For the operator L y = y'' − P y' − Q y, a nonvanishing solution of J' = P J
converts the signed Wronskian into a boundary flux. In a basis of free waves
one can take J to be their Wronskian. The projections at two independently
chosen times then determine the homogeneous part of any driven wave.

## ii. Key results

- `green` integrates the difference of the two source pairings.
- `reconstruct` compares the integral solution with any particular solution,
  for both position and velocity.
- `difference` recovers the difference of two solutions from their endpoint data.

## iii. Table of contents

- A. The boundary flux
- B. Reconstruction in a free basis

## iv. References

- Mathlib, `intervalIntegral.integral_eq_sub_of_hasDerivAt`.
-/

open Set
@[expose] public noncomputable section
namespace VariationOfParameters

/-!
## A. The boundary flux
-/

/-- A wave with prescribed source F in the equation y'' = P y' + Q y + F. -/
structure Driven (s : Set ℝ) (P Q F y dy : ℝ → ℂ) : Prop where
  /-- Velocity of the wave. -/
  d : ∀ x ∈ s, HasDerivAt y (dy x) x
  /-- Acceleration including the source. -/
  dd : ∀ x ∈ s, HasDerivAt dy (P x * dy x + Q x * y x + F x) x

variable {s : Set ℝ} {a b : ℝ} {P Q F H J y dy z dz u du v dv : ℝ → ℂ}

/-- Free waves have zero source. -/
lemma Free.driven (hu : Free s P Q u du) : Driven s P Q (fun _ => 0) u du :=
  ⟨hu.d, fun x hx => by simpa only [add_zero] using hu.dd x hx⟩

/-- Abel's identity for the signed Wronskian of two free waves. -/
lemma Free.wronskian (hu : Free s P Q u du) (hv : Free s P Q v dv) (x : ℝ) (hx : x ∈ s) :
    HasDerivAt (signedWronskian u du v dv) (P x * signedWronskian u du v dv x) x := by
  apply (((hu.dd x hx).mul (hv.d x hx)).sub ((hv.dd x hx).mul (hu.d x hx))).congr_deriv
  unfold signedWronskian
  ring

/-- Green's identity for two complex waves, with a bilinear pairing and oriented endpoints. -/
lemma green (hab : uIcc a b ⊆ s) (hy : Driven s P Q F y dy) (hz : Driven s P Q H z dz)
    (hJ : ∀ x ∈ s, HasDerivAt J (P x * J x) x) (hn : ∀ x ∈ s, J x ≠ 0)
    (hF : ContinuousOn F s) (hH : ContinuousOn H s) :
    (∫ t in a..b, (F t * z t - H t * y t) / J t) =
      signedWronskian y dy z dz b / J b - signedWronskian y dy z dz a / J a := by
  have cy : ContinuousOn y s := fun x hx => (hy.d x hx).continuousAt.continuousWithinAt
  have cz : ContinuousOn z s := fun x hx => (hz.d x hx).continuousAt.continuousWithinAt
  have cj : ContinuousOn J s := fun x hx => (hJ x hx).continuousAt.continuousWithinAt
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => signedWronskian y dy z dz x / J x) _
    (((((hF.mul cz).sub (hH.mul cy)).div cj hn).mono hab).intervalIntegrable)
  intro x hx
  have h := hab hx
  have n := hn x h
  apply ((((hy.dd x h).mul (hz.d x h)).sub ((hz.dd x h).mul (hy.d x h))).div
    (hJ x h) n).congr_deriv
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.div_apply]
  field_simp
  ring

/-!
## B. Reconstruction in a free basis
-/

/-- Projection on a free wave integrates one coefficient of variation of parameters. -/
lemma projection (hab : uIcc a b ⊆ s) (hy : Driven s P Q F y dy) (hz : Free s P Q z dz)
    (hu : Free s P Q u du) (hv : Free s P Q v dv)
    (hw : ∀ x ∈ s, signedWronskian u du v dv x ≠ 0) (hF : ContinuousOn F s) :
    (∫ t in a..b, z t * (F t / signedWronskian u du v dv t)) =
      signedWronskian y dy z dz b / signedWronskian u du v dv b -
      signedWronskian y dy z dz a / signedWronskian u du v dv a := by
  rw [← green hab hy hz.driven (hu.wronskian hv) hw hF continuousOn_const]
  apply intervalIntegral.integral_congr
  intro t _
  ring

/-- The projection on v is fixed at a, and the negative projection on u at b.
The same two constants correct both the position and the velocity. -/
lemma reconstruct (hc : OrdConnected s) (ha : a ∈ s) (hb : b ∈ s)
    (hu : Free s P Q u du) (hv : Free s P Q v dv)
    (hw : ∀ x ∈ s, signedWronskian u du v dv x ≠ 0) (hF : ContinuousOn F s)
    (hy : Driven s P Q F y dy) (A B : ℂ) (x : ℝ) (hx : x ∈ s) :
    let W := signedWronskian u du v dv
    let f := fun t => F t / W t
    let L := left a A v f
    let R := right b B u f
    let C := A - signedWronskian y dy v dv a / W a
    let D := B + signedWronskian y dy u du b / W b
    combine u v L R x = y x + u x * C + v x * D ∧
    combine du dv L R x = dy x + du x * C + dv x * D := by
  simp only [combine, left, right, projection (hc.uIcc_subset ha hx) hy hv hu hv hw hF,
    projection (hc.uIcc_subset hx hb) hy hu hu hv hw hF]
  have h := initial (hw x hx) (y x) (dy x) F
  simp only [combine, left, right, intervalIntegral.integral_same, add_zero] at h
  unfold signedWronskian
  unfold signedWronskian at h
  constructor
  · linear_combination h.1
  · linear_combination h.2

/-- Two representations of a common source differ by the free waves with
coefficients determined at a and b, even when the representations use different bases. -/
lemma difference (hc : OrdConnected s) (ha : a ∈ s) (hb : b ∈ s)
    (hu : Free s P Q u du) (hv : Free s P Q v dv)
    (hw : ∀ x ∈ s, signedWronskian u du v dv x ≠ 0) (hF : ContinuousOn F s)
    (hy : Driven s P Q F y dy) (hz : Driven s P Q F z dz) (x : ℝ) (hx : x ∈ s) :
    let W := signedWronskian u du v dv
    let C := (signedWronskian y dy v dv a - signedWronskian z dz v dv a) / W a
    let D := (signedWronskian z dz u du b - signedWronskian y dy u du b) / W b
    y x - z x = u x * C + v x * D ∧ dy x - dz x = du x * C + dv x * D := by
  have r := reconstruct hc ha hb hu hv hw hF hy 0 0 x hx
  have t := reconstruct hc ha hb hu hv hw hF hz 0 0 x hx
  intro W C D
  unfold C D W
  constructor
  · linear_combination t.1 - r.1
  · linear_combination t.2 - r.2

/-- The integral construction as a driven wave, ready for comparison by `difference`. -/
lemma drivenSolution (hs : IsOpen s) (hc : OrdConnected s) (ha : a ∈ s) (hb : b ∈ s)
    (hu : Free s P Q u du) (hv : Free s P Q v dv)
    (hw : ∀ x ∈ s, signedWronskian u du v dv x ≠ 0) (hF : ContinuousOn F s) (A B : ℂ) :
    let f := fun t => F t / signedWronskian u du v dv t
    let L := left a A v f
    let R := right b B u f
    Driven s P Q F (combine u v L R) (combine du dv L R) := by
  have h := solution hs hc ha hb hu hv hw hF A B
  exact ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩

end VariationOfParameters
