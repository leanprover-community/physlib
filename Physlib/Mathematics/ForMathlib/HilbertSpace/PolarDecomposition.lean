/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Tom Ole Diem
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Polar decomposition

Every bounded operator on a Hilbert space is the product of a contraction and its absolute value.

## i. Overview

Let `A` and `T` be bounded operators with `‖T x‖ = ‖A x‖` for every vector `x`. Then there is a
contraction `V` that maps `A x` to `T x` for every `x`. Its adjoint maps `T x` back to `A x`.

A bounded operator `T` and its absolute value `|T|` have the same norm on every vector. The
contraction from `|T|` to `T` is the polar factor of `T`. It satisfies `V |T| = T` and
`V⋆ T = |T|`.

The construction of the contraction is adapted from Tau Ceti.

## ii. Key results

- `ContinuousLinearMap.exists_contraction_of_norm_eq` : operators with the same norm on every
  vector are related by a contraction.
- `ContinuousLinearMap.polarFactor` : the polar factor of a bounded operator.
- `ContinuousLinearMap.polarFactor_mul_abs` : the polar decomposition `V |T| = T`.
- `ContinuousLinearMap.star_polarFactor_mul_self` : the absolute value is `V⋆ T = |T|`.

## iii. Table of contents

- A. Operators with the same norm on every vector
- B. The polar factor

## iv. References

* None.

-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E F G H : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. Operators with the same norm on every vector -/

/-- If `‖T x‖ = ‖A x‖` for every `x`, then a contraction `V` maps `A x` to `T x` and its adjoint
maps `T x` back to `A x`. -/
lemma exists_contraction_of_norm_eq {T : E →L[𝕜] F} {A : E →L[𝕜] G} (h : ∀ x, ‖T x‖ = ‖A x‖) :
    ∃ V : G →L[𝕜] F, ‖V‖ ≤ 1 ∧ V ∘L A = T ∧ V.adjoint ∘L T = A := by
  -- `V` projects onto the closed range of `A` and then extends the isometry `A x ↦ T x`.
  let K := A.range.topologicalClosure
  let i : E →ₗ[𝕜] K := A.toLinearMap.codRestrict K fun x ↦ A.range.le_topologicalClosure ⟨x, rfl⟩
  have hi : DenseRange i := by
    rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
    exact (Submodule.topologicalClosure_coe _).subset
  let W := T.toLinearMap.extendOfIsometry hi h
  have hW (x : E) : W (i x) = T x := LinearMap.extendOfIsometry_eq _ hi h x
  have hK (x : E) : K.orthogonalProjectionOnto (A x) = i x :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (i x)
  refine ⟨W.toContinuousLinearMap ∘L K.orthogonalProjectionOnto, ?_, ?_, ?_⟩
  · refine opNorm_le_bound _ zero_le_one fun y ↦ ?_
    simpa using K.norm_orthogonalProjectionOnto_apply_le y
  · ext x
    simp [hK, hW]
  · refine ContinuousLinearMap.ext fun x ↦ ext_inner_right 𝕜 fun y ↦ ?_
    rw [comp_apply, adjoint_inner_left, comp_apply, ← hW]
    exact (W.inner_map_map _ _).trans (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _)

/-! ## B. The polar factor -/

/-- A bounded operator and its absolute value have the same norm on every vector. -/
lemma norm_apply_eq_norm_abs_apply (T : H →L[ℂ] H) (x : H) : ‖T x‖ = ‖CFC.abs T x‖ := by
  have hA : (CFC.abs T).adjoint = CFC.abs T := (CFC.abs_nonneg T).isSelfAdjoint.adjoint_eq
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), apply_norm_sq_eq_inner_adjoint_right,
    apply_norm_sq_eq_inner_adjoint_right, hA, ← mul_def, ← mul_def, CFC.abs_mul_abs,
    star_eq_adjoint]

/-- The polar factor of `T` is a contraction that maps `|T| x` to `T x`. -/
noncomputable def polarFactor (T : H →L[ℂ] H) : H →L[ℂ] H :=
  (exists_contraction_of_norm_eq (norm_apply_eq_norm_abs_apply T)).choose

/-- The polar factor is a contraction. -/
lemma norm_polarFactor_le (T : H →L[ℂ] H) : ‖polarFactor T‖ ≤ 1 :=
  (exists_contraction_of_norm_eq (norm_apply_eq_norm_abs_apply T)).choose_spec.1

/-- The polar decomposition of a bounded operator. -/
lemma polarFactor_mul_abs (T : H →L[ℂ] H) : polarFactor T * CFC.abs T = T :=
  (exists_contraction_of_norm_eq (norm_apply_eq_norm_abs_apply T)).choose_spec.2.1

/-- The adjoint of the polar factor maps `T x` back to `|T| x`. -/
lemma star_polarFactor_mul_self (T : H →L[ℂ] H) : star (polarFactor T) * T = CFC.abs T :=
  (exists_contraction_of_norm_eq (norm_apply_eq_norm_abs_apply T)).choose_spec.2.2

end ContinuousLinearMap
