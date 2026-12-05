/-
Copyright (c) 2026 Robert Sneiderman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Sneiderman
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
/-!

# The special orthogonal group is path connected

The real special orthogonal group `SO(n)` is path connected.

## i. Overview

This file proves that `Matrix.specialOrthogonalGroup n ℝ` is path connected, for every finite
index type `n`.

By the Cartan–Dieudonné theorem (`LinearIsometryEquiv.reflections_generate_dim`), every
orthogonal matrix is a product of matrices of reflections in hyperplanes `(ℝ ∙ v)ᗮ`. The
reflection in `(ℝ ∙ v)ᗮ` has determinant `-1` when `v ≠ 0`, so a special orthogonal matrix is
a product of an even number of them.

It therefore suffices to join a product of two reflections, in `(ℝ ∙ v)ᗮ` and in `(ℝ ∙ w)ᗮ`,
to the identity. If the segment from `w` to `v` avoids the origin, we move `w` to `v` along
that segment, and use that a reflection squares to the identity. Otherwise `w` is a multiple
of `v`, the two reflections agree, and their product is already the identity.

## ii. Key results

- `Matrix.reflectionMatrix` is the matrix of the reflection in the hyperplane `(ℝ ∙ v)ᗮ`.
- `Matrix.exists_list_prod_reflectionMatrix_of_mem_orthogonalGroup` writes every orthogonal
  matrix as a product of reflection matrices of non-zero vectors.
- `Matrix.isPathConnected_specialOrthogonalGroup` states that the special orthogonal group is
  path connected as a subset of the matrices.
- `Matrix.instPathConnectedSpaceSpecialOrthogonalGroup` is the corresponding instance.

## iii. Table of contents

- A. Reflections in hyperplanes as continuous linear maps
- B. Matrices of reflections
  - B.1. Basic properties
  - B.2. Determinant, orthogonality and continuity
  - B.3. Orthogonal matrices as products of reflection matrices
- C. Joining products of reflection matrices to the identity
  - C.1. Products of two reflection matrices
  - C.2. Products of lists of reflection matrices
- D. The special orthogonal group is path connected

## iv. References

* None.
-/

@[expose] public section

open scoped RealInnerProductSpace

/-!

## A. Reflections in hyperplanes as continuous linear maps

-/

namespace Submodule

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The reflection in the hyperplane `(ℝ ∙ v)ᗮ` sends `x` to `x - (2 / ‖v‖ ^ 2) • ⟪v, x⟫ • v`,
as an equality of continuous linear maps. -/
lemma reflection_orthogonal_span_singleton_eq (v : F) :
    ((ℝ ∙ v)ᗮ.reflection : F →L[ℝ] F) =
    ContinuousLinearMap.id ℝ F - (2 / ‖v‖ ^ 2) • (innerSL ℝ v).smulRight v := by
  ext x
  simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    reflection_orthogonal_apply, reflection_singleton_apply, RCLike.ofReal_real_eq_id, id_eq,
    neg_sub, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, coe_innerSL_apply, sub_right_inj]
  module

/-- The reflection in the hyperplane `(ℝ ∙ v)ᗮ`, as a continuous linear map, depends
continuously on `v` away from the origin. -/
lemma continuousOn_reflection_orthogonal_span_singleton :
    ContinuousOn (fun v : F => ((ℝ ∙ v)ᗮ.reflection : F →L[ℝ] F)) {0}ᶜ := by
  simp only [reflection_orthogonal_span_singleton_eq]
  refine continuousOn_const.sub (ContinuousOn.smul (f := fun v : F => 2 / ‖v‖ ^ 2)
    (g := fun v : F => (innerSL ℝ v).smulRight v) ?_ ?_)
  · exact continuousOn_const.div (continuous_norm.pow 2).continuousOn
      fun v hv => pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  · have h : Continuous fun v : F => ContinuousLinearMap.smulRightL ℝ F F (innerSL ℝ v) v :=
      (ContinuousLinearMap.smulRightL ℝ F F).continuous₂.comp
        ((innerSL ℝ).continuous.prodMk continuous_id)
    exact h.continuousOn

end Submodule

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-!

## B. Matrices of reflections

-/

/-- The matrix of the reflection in the hyperplane `(ℝ ∙ v)ᗮ` of `EuclideanSpace ℝ n`. It is the
identity when `v = 0`, and the Householder matrix `1 - 2 v vᵀ / ‖v‖ ^ 2` otherwise. -/
noncomputable def reflectionMatrix (v : EuclideanSpace ℝ n) : Matrix n n ℝ :=
  (toEuclideanCLM (n := n) (𝕜 := ℝ)).symm
    ((ℝ ∙ v)ᗮ.reflection : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)

/-!

### B.1. Basic properties

-/

@[simp]
lemma toEuclideanCLM_reflectionMatrix (v : EuclideanSpace ℝ n) :
    toEuclideanCLM (n := n) (𝕜 := ℝ) (reflectionMatrix v) =
    ((ℝ ∙ v)ᗮ.reflection : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) := by
  simp [reflectionMatrix]

@[simp]
lemma reflectionMatrix_zero : reflectionMatrix (0 : EuclideanSpace ℝ n) = 1 := by
  have h : (ℝ ∙ (0 : EuclideanSpace ℝ n))ᗮ.reflection = 1 :=
    LinearIsometryEquiv.ext fun x => Submodule.reflection_mem_subspace_eq_self (by simp)
  rw [reflectionMatrix, h]
  exact map_one (toEuclideanCLM (n := n) (𝕜 := ℝ)).symm

/-- The reflection matrix of `v` only depends on the line spanned by `v`. -/
lemma reflectionMatrix_smul {c : ℝ} (hc : c ≠ 0) (v : EuclideanSpace ℝ n) :
    reflectionMatrix (c • v) = reflectionMatrix v := by
  simp only [reflectionMatrix, Submodule.span_singleton_smul_eq hc.isUnit]

/-- A reflection matrix squares to the identity. -/
@[simp]
lemma reflectionMatrix_mul_self (v : EuclideanSpace ℝ n) :
    reflectionMatrix v * reflectionMatrix v = 1 := by
  have h : ((ℝ ∙ v)ᗮ.reflection : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) *
      ((ℝ ∙ v)ᗮ.reflection : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) = 1 := by
    ext x
    simp
  rw [reflectionMatrix, ← map_mul, h, map_one]

/-!

### B.2. Determinant, orthogonality and continuity

-/

lemma reflectionMatrix_mem_orthogonalGroup (v : EuclideanSpace ℝ n) :
    reflectionMatrix v ∈ orthogonalGroup n ℝ :=
  Unitary.map_mem (toEuclideanCLM (n := n) (𝕜 := ℝ)).symm
    (Unitary.linearIsometryEquiv.symm (ℝ ∙ v)ᗮ.reflection).2

/-- The determinant of a matrix is the determinant of the associated linear map on Euclidean
space. -/
lemma det_toEuclideanCLM (A : Matrix n n ℝ) :
    LinearMap.det (toEuclideanCLM (n := n) (𝕜 := ℝ) A).toLinearMap = A.det := by
  rw [coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.det_toLin]

/-- The reflection matrix of a non-zero vector has determinant `-1`. -/
lemma det_reflectionMatrix {v : EuclideanSpace ℝ n} (hv : v ≠ 0) :
    (reflectionMatrix v).det = -1 := by
  rw [← det_toEuclideanCLM, toEuclideanCLM_reflectionMatrix]
  change LinearMap.det (ℝ ∙ v)ᗮ.reflection.toLinearMap = -1
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hv,
    pow_one]

/-- A product of two reflection matrices of non-zero vectors is special orthogonal. -/
lemma reflectionMatrix_mul_reflectionMatrix_mem_specialOrthogonalGroup
    {v w : EuclideanSpace ℝ n} (hv : v ≠ 0) (hw : w ≠ 0) :
    reflectionMatrix v * reflectionMatrix w ∈ specialOrthogonalGroup n ℝ :=
  mem_specialOrthogonalGroup_iff.mpr ⟨mul_mem (reflectionMatrix_mem_orthogonalGroup v)
    (reflectionMatrix_mem_orthogonalGroup w),
    by rw [det_mul, det_reflectionMatrix hv, det_reflectionMatrix hw]; norm_num⟩

/-- The reflection matrix of `v` depends continuously on `v` away from the origin. -/
lemma continuousOn_reflectionMatrix :
    ContinuousOn (reflectionMatrix (n := n)) {0}ᶜ :=
  (LinearMap.continuous_of_finiteDimensional
    (toEuclideanCLM (n := n) (𝕜 := ℝ)).symm.toAlgEquiv.toLinearMap).comp_continuousOn
    Submodule.continuousOn_reflection_orthogonal_span_singleton

lemma det_list_prod_reflectionMatrix (l : List (EuclideanSpace ℝ n)) (hl : ∀ v ∈ l, v ≠ 0) :
    (l.map reflectionMatrix).prod.det = (-1) ^ l.length := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons, det_mul, det_reflectionMatrix (hl v (by simp)),
      ih fun u hu => hl u (by simp [hu]), List.length_cons, pow_succ, mul_comm]

/-!

### B.3. Orthogonal matrices as products of reflection matrices

-/

/-- The zero vectors can be removed from a product of reflection matrices. -/
lemma exists_list_ne_zero_prod_reflectionMatrix_eq (l : List (EuclideanSpace ℝ n)) :
    ∃ l' : List (EuclideanSpace ℝ n), (∀ v ∈ l', v ≠ 0) ∧
      (l'.map reflectionMatrix).prod = (l.map reflectionMatrix).prod := by
  induction l with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons v l ih =>
    obtain ⟨l', hl', h⟩ := ih
    by_cases hv : v = 0
    · exact ⟨l', hl', by simp [hv, h]⟩
    · refine ⟨v :: l', fun u hu => ?_, by simp [h]⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hv
      · exact hl' u hu

/-- Every orthogonal matrix is a product of matrices of reflections in the hyperplanes
orthogonal to non-zero vectors. -/
lemma exists_list_prod_reflectionMatrix_of_mem_orthogonalGroup {A : Matrix n n ℝ}
    (hA : A ∈ orthogonalGroup n ℝ) :
    ∃ l : List (EuclideanSpace ℝ n), (∀ v ∈ l, v ≠ 0) ∧ A = (l.map reflectionMatrix).prod := by
  /- The linear isometry equivalence of Euclidean space associated with `A`. -/
  let φ : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n :=
    Unitary.linearIsometryEquiv ⟨toEuclideanCLM (n := n) (𝕜 := ℝ) A, Unitary.map_mem _ hA⟩
  /- It is a product of reflections, by the Cartan–Dieudonné theorem. -/
  obtain ⟨l, -, hl⟩ := φ.reflections_generate_dim
  have h1 : toEuclideanCLM (n := n) (𝕜 := ℝ) A =
      ((Unitary.linearIsometryEquiv.symm φ : unitary _) :
        EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) := by
    simp [φ]
  rw [hl, map_list_prod, Submonoid.coe_list_prod, List.map_map, List.map_map] at h1
  /- Transporting this product back to matrices. -/
  have h2 := congrArg (toEuclideanCLM (n := n) (𝕜 := ℝ)).symm h1
  rw [StarAlgEquiv.symm_apply_apply, map_list_prod, List.map_map] at h2
  obtain ⟨l', hl', h⟩ := exists_list_ne_zero_prod_reflectionMatrix_eq l
  exact ⟨l', hl', h2.trans h.symm⟩

/-!

## C. Joining products of reflection matrices to the identity

-/

/-!

### C.1. Products of two reflection matrices

-/

/-- If the origin lies on the segment between two non-zero vectors, then their reflection
matrices agree. -/
lemma reflectionMatrix_eq_of_zero_mem_segment {v w : EuclideanSpace ℝ n}
    (hv : v ≠ 0) (hw : w ≠ 0) (h : (0 : EuclideanSpace ℝ n) ∈ segment ℝ w v) :
    reflectionMatrix w = reflectionMatrix v := by
  obtain ⟨a, b, -, -, hab, h0⟩ := h
  have ha : a ≠ 0 := by
    rintro rfl
    simp only [zero_add] at hab
    simp [hab, hv] at h0
  have hb : b ≠ 0 := by
    rintro rfl
    simp only [add_zero] at hab
    simp [hab, hw] at h0
  have hwv : w = (-(b / a)) • v := by
    have h1 : a • w = -(b • v) := eq_neg_of_add_eq_zero_left h0
    calc w = a⁻¹ • a • w := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      _ = (-(b / a)) • v := by rw [h1, smul_neg, smul_smul, neg_smul]; congr 2; field_simp
  rw [hwv, reflectionMatrix_smul (neg_ne_zero.mpr (div_ne_zero hb ha))]

/-- A product of two reflection matrices of non-zero vectors is joined to the identity within
the special orthogonal group. -/
lemma joinedIn_one_reflectionMatrix_mul_reflectionMatrix {v w : EuclideanSpace ℝ n}
    (hv : v ≠ 0) (hw : w ≠ 0) :
    JoinedIn (specialOrthogonalGroup n ℝ : Set (Matrix n n ℝ)) 1
      (reflectionMatrix v * reflectionMatrix w) := by
  by_cases h : segment ℝ w v ⊆ {0}ᶜ
  · /- The segment from `w` to `v` avoids the origin, and we move `w` to `v` along it. -/
    have hcont : ContinuousOn (fun u => reflectionMatrix v * reflectionMatrix u)
        ({0}ᶜ : Set (EuclideanSpace ℝ n)) :=
      continuousOn_const.mul continuousOn_reflectionMatrix
    have himage : (fun u => reflectionMatrix v * reflectionMatrix u) '' {0}ᶜ ⊆
        (specialOrthogonalGroup n ℝ : Set (Matrix n n ℝ)) := by
      rintro _ ⟨u, hu, rfl⟩
      exact reflectionMatrix_mul_reflectionMatrix_mem_specialOrthogonalGroup hv hu
    have hj := ((JoinedIn.of_segment_subset h).map hcont).mono himage
    rw [reflectionMatrix_mul_self] at hj
    exact hj.symm
  · /- The origin lies on the segment, and the two reflection matrices agree. -/
    obtain ⟨x, hx, hx0⟩ := Set.not_subset.mp h
    obtain rfl : x = 0 := by simpa using hx0
    rw [reflectionMatrix_eq_of_zero_mem_segment hv hw hx, reflectionMatrix_mul_self]
    exact JoinedIn.refl (one_mem _)

/-!

### C.2. Products of lists of reflection matrices

-/

/-- A product of an even number of reflection matrices of non-zero vectors is joined to the
identity within the special orthogonal group. For an odd number, the same holds after
multiplying by one more such reflection matrix. -/
lemma joinedIn_one_list_prod_reflectionMatrix (l : List (EuclideanSpace ℝ n))
    (hl : ∀ v ∈ l, v ≠ 0) :
    (Even l.length → JoinedIn (specialOrthogonalGroup n ℝ : Set (Matrix n n ℝ)) 1
      (l.map reflectionMatrix).prod) ∧
    (Odd l.length → ∀ u : EuclideanSpace ℝ n, u ≠ 0 →
      JoinedIn (specialOrthogonalGroup n ℝ : Set (Matrix n n ℝ)) 1
        (reflectionMatrix u * (l.map reflectionMatrix).prod)) := by
  induction l with
  | nil => exact ⟨fun _ => JoinedIn.refl (one_mem _), fun h => by simp at h⟩
  | cons v l ih =>
    have hv : v ≠ 0 := hl v (by simp)
    obtain ⟨ih_even, ih_odd⟩ := ih fun u hu => hl u (by simp [hu])
    refine ⟨fun h => ?_, fun h u hu => ?_⟩
    · rw [List.length_cons, Nat.even_add_one, Nat.not_even_iff_odd] at h
      simpa using ih_odd h v hv
    · rw [List.length_cons, Nat.odd_add_one, Nat.not_odd_iff_even] at h
      have hj := (joinedIn_one_reflectionMatrix_mul_reflectionMatrix hu hv).mul (ih_even h)
      rw [one_mul, mul_assoc] at hj
      simpa using hj.mono (Set.mul_subset_iff.mpr fun _ ha _ hb => mul_mem ha hb)

/-!

## D. The special orthogonal group is path connected

-/

/-- The real special orthogonal group is path connected, as a subset of the matrices. -/
lemma isPathConnected_specialOrthogonalGroup :
    IsPathConnected (specialOrthogonalGroup n ℝ : Set (Matrix n n ℝ)) := by
  refine ⟨1, one_mem _, fun A hA => ?_⟩
  obtain ⟨hA_orth, hA_det⟩ := mem_specialOrthogonalGroup_iff.mp hA
  obtain ⟨l, hl, rfl⟩ := exists_list_prod_reflectionMatrix_of_mem_orthogonalGroup hA_orth
  rw [det_list_prod_reflectionMatrix _ hl] at hA_det
  exact (joinedIn_one_list_prod_reflectionMatrix _ hl).1
    ((neg_one_pow_eq_one_iff_even (by norm_num)).mp hA_det)

/-- The real special orthogonal group is a path connected space. -/
instance instPathConnectedSpaceSpecialOrthogonalGroup :
    PathConnectedSpace (specialOrthogonalGroup n ℝ) :=
  isPathConnected_iff_pathConnectedSpace.mp isPathConnected_specialOrthogonalGroup

end Matrix
