/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Nikolai Kashcheev, Joseph Tooby-Smith
-/
module

public import Physlib.SpaceAndTime.SpaceTime.Basic
public import Physlib.Relativity.Causality.LightLike
public import Physlib.Relativity.Causality.TimeLike
/-!
# Proper time in Minkowski spacetime

Elapsed time along straight segments and parametrized worldlines.

## i. Overview

A clock measures elapsed time along its worldline. The integral below allows us to compare
clock readings even when the motion varies along the path. For straight motion it recovers
the proper time calculated from the two endpoints.

## ii. Key results

- `SpaceTime.properTimeAlong`: proper time along a curve.
- `SpaceTime.properTimeAlong_affine`: proper time along the straight segment.
- `SpaceTime.properTimeAlong_reparametrization`:
  invariance under a nondecreasing C¹ change of parameter.

## iii. Table of contents

- A. Proper time between events
- B. Proper time along a curve

## iv. References

* None.
-/

@[expose] public section

noncomputable section

namespace SpaceTime

open Manifold
open Matrix
open Real
open ComplexConjugate
open Lorentz
open Vector Set

/-!
## A. Proper time between events
-/

/-- The proper time along the straight segment between `p` and `q`.
For spacelike separation the function returns zero. -/
def properTime {d : ℕ} (q p : SpaceTime d) : ℝ :=
  √⟪p - q, p - q⟫ₘ

lemma properTime_pos_ofTimeLike {d : ℕ} (q p : SpaceTime d)
    (h : causalCharacter (p - q) = .timeLike) :
    0 < properTime q p := by
  rw [properTime]
  refine sqrt_pos_of_pos ?_
  exact (timeLike_iff_norm_sq_pos (p - q)).mp h

lemma properTime_zero_ofLightLike {d : ℕ} (q p : SpaceTime d)
    (h : causalCharacter (p - q) = .lightLike) :
    properTime q p = 0 := by
  rw [properTime]
  rw [lightLike_iff_norm_sq_zero] at h
  simp only [h, sqrt_zero]

lemma properTime_zero_ofSpaceLike {d : ℕ} (q p : SpaceTime d)
    (h : causalCharacter (p - q) = .spaceLike) :
    properTime q p = 0 := by
  rw [properTime]
  rw [spaceLike_iff_norm_sq_neg] at h
  exact sqrt_eq_zero'.mpr (le_of_lt h)

lemma continuous_properTime_zero {d : ℕ} : Continuous (properTime (0 : SpaceTime d)) := by
  show Continuous (fun v : SpaceTime d => properTime 0 v)
  rw [show (fun v : SpaceTime d => properTime 0 v) =
    (Real.sqrt ∘ fun v => minkowskiProduct v v) from by
      funext v
      simp [properTime]]
  exact Real.continuous_sqrt.comp (minkowskiProduct.continuous.clm_apply continuous_id)

/-- Scaling a displacement by a nonnegative factor scales its proper time by that factor. -/
lemma properTime_zero_smul {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (v : SpaceTime d) :
    properTime 0 (r • v) = r * properTime 0 v := by
  simpa only [properTime, sub_zero] using sqrt_minkowskiProduct_smul_self hr v

/-!
## B. Proper time along a curve

On a future-directed timelike worldline, the Minkowski length of the tangent gives the
proper time gained per unit of the curve parameter. Its integral gives the elapsed time in the
units of `properTime`. The derivative uses only the trajectory between the two readings.
A lightlike tangent contributes zero.
-/

/-- Integrate the proper-time rate along a worldline on the ordered interval `[a, b]`. -/
def properTimeAlong {d : ℕ} (γ : ℝ → SpaceTime d) (a b : ℝ) : ℝ :=
  ∫ t in a..b, properTime 0 (derivWithin γ (Icc a b) t)

/-- Use a supplied derivative of the worldline with respect to its parameter in the integral. -/
lemma properTimeAlong_eq_integral {d : ℕ} {a b : ℝ} {γ v : ℝ → SpaceTime d}
    (hab : a < b) (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t) :
    properTimeAlong γ a b = ∫ t in a..b, properTime 0 (v t) := by
  rw [properTimeAlong]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab.le]
  intro t ht
  exact congrArg (properTime 0) ((hγ t ht).derivWithin (uniqueDiffOn_Icc hab t ht))

/-- Integrating along the straight segment recovers the proper time between its endpoints. -/
lemma properTimeAlong_affine {d : ℕ} {a b : ℝ} (hab : a < b) (p q : SpaceTime d) :
    properTimeAlong (fun t => p + ((t - a) / (b - a)) • (q - p)) a b = properTime p q := by
  have hder (t : ℝ) :
      HasDerivAt (fun x => (x - a) / (b - a)) (b - a)⁻¹ t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const a).mul_const ((b - a)⁻¹)
  have hpath (t : ℝ) :
      HasDerivWithinAt (fun x => p + ((x - a) / (b - a)) • (q - p))
        ((b - a)⁻¹ • (q - p)) (Icc a b) t := by
    exact (((hder t).smul_const (q - p)).const_add p).hasDerivWithinAt
  rw [properTimeAlong_eq_integral hab (fun t _ => hpath t),
    intervalIntegral.integral_const, properTime_zero_smul (by positivity), smul_eq_mul,
    ← _root_.mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hab.ne'), one_mul]
  simp [properTime]

/-- A C¹ worldline has the same proper time under a nondecreasing C¹ change of parameter with
distinct endpoint values. -/
lemma properTimeAlong_reparametrization {d : ℕ} {a b : ℝ} {γ v : ℝ → SpaceTime d} {φ w : ℝ → ℝ}
    (hab : a < b) (hφab : φ a < φ b)
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (w t) (Icc a b) t)
    (hw : ContinuousOn w (Icc a b)) (hw₀ : ∀ t ∈ Icc a b, 0 ≤ w t)
    (hγ : ∀ s ∈ Icc (φ a) (φ b), HasDerivWithinAt γ (v s) (Icc (φ a) (φ b)) s)
    (hv : ContinuousOn v (Icc (φ a) (φ b))) :
    properTimeAlong (γ ∘ φ) a b = properTimeAlong γ (φ a) (φ b) := by
  have hc : ContinuousOn φ (Icc a b) := fun t ht => (hφ t ht).continuousWithinAt
  have hm : MonotoneOn φ (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hc
      (fun t ht => (hφ t (interior_subset ht)).mono interior_subset)
      (fun t ht => hw₀ t (interior_subset ht))
  have hmap : MapsTo φ (Icc a b) (Icc (φ a) (φ b)) := fun t ht =>
    ⟨hm ⟨le_rfl, hab.le⟩ ht ht.1, hm ht ⟨hab.le, le_rfl⟩ ht.2⟩
  rw [properTimeAlong_eq_integral hab (v := fun t => w t • v (φ t))
      (fun t ht => (hγ (φ t) (hmap ht)).scomp t (hφ t ht) hmap),
    properTimeAlong_eq_integral hφab hγ]
  calc
    _ = ∫ t in a..b, (properTime 0 ∘ v ∘ φ) t * w t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab.le]
      intro t ht
      simp only [Function.comp_apply, properTime_zero_smul (hw₀ t ht), _root_.mul_comm]
    _ = _ := by
      refine intervalIntegral.integral_comp_mul_deriv'' (f := φ) (f' := w)
        (g := fun t => properTime 0 (v t)) ?_ ?_ ?_ ?_
      · simpa only [uIcc_of_le hab.le] using hc
      · intro t ht
        rw [min_eq_left hab.le, max_eq_right hab.le] at ht
        exact ((hφ t (Ioo_subset_Icc_self ht)).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
      · simpa only [uIcc_of_le hab.le] using hw
      · rw [uIcc_of_le hab.le]
        exact (continuous_properTime_zero.comp_continuousOn hv).mono (image_subset_iff.mpr hmap)

TODO "Prove additivity of `properTimeAlong` for piecewise C¹ worldlines."

end SpaceTime

end
