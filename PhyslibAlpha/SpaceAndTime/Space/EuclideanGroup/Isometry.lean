/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import Physlib.SpaceAndTime.Space.EuclideanGroup.AffineGroup
public import Physlib.SpaceAndTime.Space.Module

/-!

# Orthogonal matrices as linear isometries of space

Every orthogonal matrix gives a linear isometry of space, and every linear isometry of space is of
this form.

## i. Overview

The Euclidean group of Physlib describes rotations and reflections of space by orthogonal matrices.
Mathlib describes them as linear isometries. This module relates the two descriptions on `Space d`.

## ii. Key results

- `EuclideanGroup.isometryOfOrthogonal` : The linear isometry of space given by an orthogonal
  matrix.
- `EuclideanGroup.det_isometryOfOrthogonal` : It has the same determinant as the matrix.
- `EuclideanGroup.isometryOfOrthogonal_surjective` : Every linear isometry of space is of this
  form.

## iii. Table of contents

- A. The linear isometry of an orthogonal matrix

## iv. References

* None.

-/

@[expose] public section

namespace EuclideanGroup

variable {d : ℕ}

/-!

## A. The linear isometry of an orthogonal matrix

-/

/-- The linear isometry of space given by an orthogonal matrix. -/
noncomputable def isometryOfOrthogonal (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    Space d ≃ₗᵢ[ℝ] Space d :=
  Space.basis.repr.trans
    ((orthogonalToLinearIsometryEquiv Q).trans Space.basis.repr.symm)

lemma isometryOfOrthogonal_apply (Q : Matrix.orthogonalGroup (Fin d) ℝ) (x : Space d)
    (i : Fin d) : isometryOfOrthogonal Q x i = (Q • (x -ᵥ (0 : Space d))) i := by
  have h : Space.basis.repr x = x -ᵥ (0 : Space d) := by ext j; simp
  simp [isometryOfOrthogonal, h]

lemma det_isometryOfOrthogonal (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    LinearMap.det (isometryOfOrthogonal Q).toLinearMap = Q.val.det := by
  rw [← LinearMap.det_toMatrix Space.basis.toBasis]
  congr 1
  ext i j
  have h : (Space.basis j -ᵥ (0 : Space d)) = EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Space.basis_apply, eq_comm]
  rw [LinearMap.toMatrix_apply]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
    Space.basis_repr_apply]
  rw [LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
    isometryOfOrthogonal_apply, h]
  exact congrFun (Matrix.mulVec_single_one Q.val j) i

/-- Every linear isometry of space is given by an orthogonal matrix. -/
lemma isometryOfOrthogonal_surjective :
    Function.Surjective (isometryOfOrthogonal (d := d)) := by
  intro R
  refine ⟨linearIsometryEquivToOrthogonal
    (Space.basis.repr.symm.trans (R.trans Space.basis.repr)), ?_⟩
  ext x
  simp [isometryOfOrthogonal]

end EuclideanGroup
