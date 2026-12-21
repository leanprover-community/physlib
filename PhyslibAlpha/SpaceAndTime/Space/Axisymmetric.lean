/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.SpaceAndTime.Space.Derivatives.Basic
/-!

# Fields with rotational symmetry about an axis

Scalar and vector fields on space with rotational symmetry about the `z` axis.

## i. Overview

A scalar field has rotational symmetry about the `z` axis if its derivative with respect to the
angle is zero. The Cartesian components of a vector field with this symmetry rotate with the angle.
The moment about the axis of a vector `v` at the position `x` is `x v_y - y v_x`.

## ii. Key results

- `Space.angularDeriv` : The derivative with respect to the angle about the axis.
- `Space.IsAxisymmetricScalar`, `Space.IsAxisymmetricVector` : Fields with rotational symmetry.
- `Space.axialMoment` : The moment of a vector about the axis.
- `Space.abs_axialMoment_le` : The bound by the distance from the axis and the length.

## iii. Table of contents

- A. Rotational symmetry
- B. The moment about the axis

## iv. References

The results are elementary.
-/

@[expose] public section

namespace Space

open InnerProductSpace

/-!

## A. Rotational symmetry

-/

/-- The derivative `x ∂_y f - y ∂_x f` of a function with respect to the angle about the `z` axis.
-/
noncomputable def angularDeriv (f : Space → ℝ) (x : Space) : ℝ :=
  x 0 * ∂[1] f x - x 1 * ∂[0] f x

/-- The scalar field `f` has rotational symmetry about the `z` axis. -/
def IsAxisymmetricScalar (f : Space → ℝ) : Prop := ∀ x, angularDeriv f x = 0

/-- The vector field `v` has rotational symmetry about the `z` axis. Its Cartesian components rotate
with the angle. -/
structure IsAxisymmetricVector (v : Space → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The rotation of the first component. -/
  zero : ∀ x, angularDeriv (fun x => v x 0) x = -v x 1
  /-- The rotation of the second component. -/
  one : ∀ x, angularDeriv (fun x => v x 1) x = v x 0
  /-- The third component does not change. -/
  two : ∀ x, angularDeriv (fun x => v x 2) x = 0

/-!

## B. The moment about the axis

-/

/-- The moment `x v_y - y v_x` of a vector about the `z` axis. For the vector potential this is the
poloidal flux function `R A_φ`. -/
noncomputable def axialMoment (x : Space) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x 0 * v 1 - x 1 * v 0

/-- The moment about the axis is at most the product of the distance from the axis and the length of
the vector. -/
lemma abs_axialMoment_le (x : Space) (v : EuclideanSpace ℝ (Fin 3)) :
    |axialMoment x v| ≤ √(x 0 ^ 2 + x 1 ^ 2) * ‖v‖ := by
  have h1 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    ring
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), h1, axialMoment]
  nlinarith [sq_nonneg (x 0 * v 0 + x 1 * v 1), mul_nonneg (sq_nonneg (x 0)) (sq_nonneg (v 2)),
    mul_nonneg (sq_nonneg (x 1)) (sq_nonneg (v 2))]

end Space
