/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order

/-!
# Positive maps into commutative C⋆-algebras are completely positive

A positive map into a commutative C⋆-algebra keeps positive matrices positive.

## i. Overview

Every character of a commutative C⋆-algebra turns a matrix over it into a scalar matrix. A matrix
is positive when all these scalar matrices are positive. A positive functional sends a positive
matrix to a positive scalar matrix. Composing a positive map with a character gives a positive
functional, so the map is completely positive.

## ii. Key results

- `CStarMatrix.map_nonneg_of_positiveLinearMap` : a positive functional keeps positive matrices
  positive.
- `CStarMatrix.nonneg_of_forall_map_nonneg` : a self-adjoint matrix over a commutative
  C⋆-algebra is positive when every character sends it to a positive scalar matrix.
- `PositiveLinearMap.toCompletelyPositiveMap` : a positive map into a commutative C⋆-algebra is
  completely positive.

## iii. Table of contents

- A. Positive functionals keep positive matrices positive
- B. Characters detect positive matrices
- C. Positive maps into commutative C⋆-algebras are completely positive

## iv. References

* None.

-/

@[expose] public section

open WeakDual
open scoped CStarAlgebra ComplexOrder

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {B : Type*} [CommCStarAlgebra B] {n : Type*} [Fintype n]

/-! ## A. Positive functionals keep positive matrices positive -/

/-- A scalar matrix is positive exactly when it is positive semidefinite. -/
lemma CStarMatrix.nonneg_iff_posSemidef {M : CStarMatrix n n ℂ} :
    0 ≤ M ↔ (CStarMatrix.ofMatrix.symm M).PosSemidef := by
  open scoped MatrixOrder in
  rw [← Matrix.nonneg_iff_posSemidef, StarOrderedRing.nonneg_iff, StarOrderedRing.nonneg_iff]
  rfl

/-- A positive functional keeps positive matrices positive. -/
lemma CStarMatrix.map_nonneg_of_positiveLinearMap (ω : A →ₚ[ℂ] ℂ) {M : CStarMatrix n n A}
    (hM : 0 ≤ M) : 0 ≤ M.map ω := by
  rw [StarOrderedRing.nonneg_iff] at hM
  induction hM using AddSubmonoid.closure_induction with
  | mem M hM =>
    obtain ⟨N, rfl⟩ := hM
    rw [CStarMatrix.nonneg_iff_posSemidef]
    convert Matrix.posSemidef_sum Finset.univ fun l _ ↦
      Matrix.posSemidef_gram ℂ (fun i ↦ ω.toPreGNS (N l i)) using 1
    ext i j
    simp [Matrix.gram, CStarMatrix.map_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
      PositiveLinearMap.preGNS_inner_def, map_sum]
  | zero =>
    have : (0 : CStarMatrix n n A).map ω = 0 := by ext; simp [CStarMatrix.map_apply]
    rw [this]
  | add M N _ _ hM hN =>
    have : (M + N).map ω = M.map ω + N.map ω := by ext i j; simp [CStarMatrix.map_apply]
    rw [this]
    exact add_nonneg hM hN

/-! ## B. Characters detect positive matrices -/

/-- A self-adjoint element within distance `r` of the scalar `r` is positive. -/
lemma nonneg_of_norm_algebraMap_sub_le {a : A} (ha : IsSelfAdjoint a) {r : ℝ}
    (h : ‖algebraMap ℝ A r - a‖ ≤ r) : 0 ≤ a :=
  sub_le_self_iff _ |>.mp
    ((((IsSelfAdjoint.algebraMap A (.all r)).sub ha).le_algebraMap_norm_self).trans
      (algebraMap_mono A h))

/-- An element between `0` and the scalar `r` stays within distance `r` of `r`. -/
lemma norm_algebraMap_sub_le {a : A} (ha : 0 ≤ a) {r : ℝ} (h : ‖a‖ ≤ r) :
    ‖algebraMap ℝ A r - a‖ ≤ r := by
  have hr := (norm_nonneg a).trans h
  have ha' := (CStarAlgebra.mem_Icc_algebraMap_iff_norm_le hr).mpr ⟨ha, h⟩
  exact ((CStarAlgebra.mem_Icc_algebraMap_iff_norm_le hr).mp
    ⟨sub_nonneg.mpr ha'.2, sub_le_self _ ha⟩).2

/-- The Gelfand transform of matrices sends a matrix to the continuous family of the scalar
matrices of its characters. -/
noncomputable def CStarMatrix.gelfandTransform :
    CStarMatrix n n B →⋆ₙₐ[ℂ] C(characterSpace ℂ B, CStarMatrix n n ℂ) where
  toFun N := ⟨fun χ ↦ N.map χ, continuous_pi fun i ↦ continuous_pi fun j ↦
    (WeakDual.gelfandTransform ℂ B (N i j)).continuous⟩
  map_smul' c N := by ext χ i j; exact map_smul χ c (N i j)
  map_zero' := by ext χ i j; exact map_zero χ
  map_add' N N' := by ext χ i j; exact map_add χ (N i j) (N' i j)
  map_mul' N N' := by
    ext χ i j
    show χ (∑ k, N i k * N' k j) = ∑ k, χ (N i k) * χ (N' k j)
    simp [map_sum, map_mul]
  map_star' N := by ext χ i j; exact map_star χ (N j i)

/-- A matrix over a commutative C⋆-algebra is determined by its character images. -/
lemma CStarMatrix.gelfandTransform_injective :
    Function.Injective (CStarMatrix.gelfandTransform (B := B) (n := n)) := by
  intro N N' h
  ext i j
  apply (gelfandTransform_isometry B).injective
  ext χ
  exact congrFun (congrFun (DFunLike.congr_fun h χ) i) j

variable [PartialOrder B] [StarOrderedRing B] [DecidableEq n]

/-- A self-adjoint matrix over a commutative C⋆-algebra is positive when every character sends it
to a positive scalar matrix. -/
lemma CStarMatrix.nonneg_of_forall_map_nonneg {N : CStarMatrix n n B} (hN : IsSelfAdjoint N)
    (h : ∀ χ : characterSpace ℂ B, 0 ≤ N.map χ) : 0 ≤ N := by
  apply nonneg_of_norm_algebraMap_sub_le hN (r := ‖N‖)
  have hinj := CStarMatrix.gelfandTransform_injective (B := B) (n := n)
  rw [← NonUnitalStarAlgHom.norm_map _ hinj, ← NonUnitalStarAlgHom.norm_map _ hinj N,
    ContinuousMap.norm_le _ (norm_nonneg (CStarMatrix.gelfandTransform N))]
  intro χ
  convert norm_algebraMap_sub_le (h χ)
    (ContinuousMap.norm_coe_le_norm (CStarMatrix.gelfandTransform N) χ) using 2
  ext i j
  show χ (algebraMap ℝ (CStarMatrix n n B) _ i j - N i j) =
    algebraMap ℝ (CStarMatrix n n ℂ) _ i j - χ (N i j)
  rw [map_sub, CStarMatrix.algebraMap_apply, CStarMatrix.algebraMap_apply, apply_ite χ, map_zero,
    IsScalarTower.algebraMap_apply ℝ ℂ B, AlgHomClass.commutes, Algebra.algebraMap_self_apply]

/-! ## C. Positive maps into commutative C⋆-algebras are completely positive -/

/-- A positive map into a commutative C⋆-algebra is completely positive. -/
noncomputable def PositiveLinearMap.toCompletelyPositiveMap (f : A →ₚ[ℂ] B) : A →CP B where
  toLinearMap := f.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    apply CStarMatrix.nonneg_of_forall_map_nonneg
    · ext i j
      show star (f (M j i)) = f (M i j)
      rw [← map_star f]
      exact congrArg f (congrFun (congrFun hM.isSelfAdjoint.star_eq i) j)
    · intro χ
      exact CStarMatrix.map_nonneg_of_positiveLinearMap ((PositiveLinearMap.ofClass χ).comp f) hM
