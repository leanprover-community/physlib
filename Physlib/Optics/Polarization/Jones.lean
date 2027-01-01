/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Algebra.TransferInstance

/-!

# Jones calculus

Jones vectors, their intensity, and the linear action of optical elements.

## i. Overview

A Jones vector records the complex amplitudes of the electric field in a fixed pair
of transverse directions, modeled as a structure wrapping `EuclideanSpace ℂ (Fin 2)`.
Its vector space and Hilbert space structures are transferred along `equivEuclidean`,
and the intensity is the squared norm `‖v‖ ^ 2`.

A Jones matrix wraps `Matrix (Fin 2) (Fin 2) ℂ`, inheriting its `Ring` and `Algebra ℂ`
structures along `equivMatrix`, and acts on `JonesVector` as a left `JonesMatrix`-module
(`J • v`).

## ii. Key results

- `Optics.JonesVector` : A two-component complex Jones vector over `EuclideanSpace ℂ (Fin 2)`.
- `Optics.JonesVector.equivEuclidean` : Equivalence with `EuclideanSpace ℂ (Fin 2)`.
- `Optics.JonesVector.intensity` : Total intensity `‖v‖ ^ 2` of a Jones vector.
- `Optics.JonesVector.intensity_nonneg` : Nonnegativity of the intensity.
- `Optics.JonesVector.intensity_eq_inner` : Intensity as the Hermitian self-inner product.
- `Optics.JonesMatrix` : A `2 × 2` complex Jones matrix with transferred `Ring` and `Algebra ℂ`.
- `Optics.JonesMatrix.equivMatrix` : Equivalence with `Matrix (Fin 2) (Fin 2) ℂ`.
- `Optics.JonesMatrix.ringEquivMatrix` : Ring equivalence with `Matrix (Fin 2) (Fin 2) ℂ`.
- `Optics.JonesMatrix.algEquivMatrix` : `ℂ`-algebra equivalence with `Matrix (Fin 2) (Fin 2) ℂ`.
- `Optics.JonesMatrix.instStarRing` : Conjugate-transpose `StarRing` structure (`J†`).
- `Optics.JonesMatrix.instModuleJonesMatrix` : Linear module action `J • v` on `JonesVector`.

## iii. Table of contents

- A. Bundled Jones vectors
- B. Bundled Jones matrices and module action

## iv. References

- M. Born and E. Wolf, *Principles of Optics*, 7th expanded ed., §10.9. [ref: born_wolf_optics]
- D. H. Goldstein, *Polarized Light*, 3rd ed., Chapter 10. [ref: goldstein_polarized_light]

-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Optics

/-!

## A. Bundled Jones vectors

-/

/-- A bundled two-component complex Jones vector representing transverse electric field
amplitudes in `EuclideanSpace ℂ (Fin 2)`. -/
@[ext]
structure JonesVector where
  /-- Underlying element of `EuclideanSpace ℂ (Fin 2)`. -/
  val : EuclideanSpace ℂ (Fin 2)

namespace JonesVector

/-- The equivalence between `JonesVector` and `EuclideanSpace ℂ (Fin 2)` given by `val`. -/
def equivEuclidean : JonesVector ≃ EuclideanSpace ℂ (Fin 2) where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup JonesVector := equivEuclidean.addCommGroup

instance : Module ℂ JonesVector :=
  AddEquiv.module ℂ { equivEuclidean with map_add' := fun _ _ => rfl }

@[simp]
lemma val_add (u v : JonesVector) : (u + v).val = u.val + v.val := rfl

@[simp]
lemma val_neg (v : JonesVector) : (-v).val = -v.val := rfl

@[simp]
lemma val_sub (u v : JonesVector) : (u - v).val = u.val - v.val := rfl

@[simp]
lemma val_smul (c : ℂ) (v : JonesVector) : (c • v).val = c • v.val := rfl

@[simp]
lemma val_zero : (0 : JonesVector).val = 0 := rfl

/-- The `ℂ`-linear equivalence between `JonesVector` and `EuclideanSpace ℂ (Fin 2)`. -/
def linearEquivEuclidean : JonesVector ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  { equivEuclidean with
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

noncomputable instance : NormedAddCommGroup JonesVector :=
  NormedAddCommGroup.induced _ _ linearEquivEuclidean.toLinearMap linearEquivEuclidean.injective

@[simp]
lemma norm_eq_val (v : JonesVector) : ‖v‖ = ‖v.val‖ := rfl

noncomputable instance : InnerProductSpace ℂ JonesVector :=
  InnerProductSpace.induced linearEquivEuclidean.toLinearMap

@[simp]
lemma inner_eq_val (u v : JonesVector) : inner ℂ u v = inner ℂ u.val v.val := rfl

instance : FiniteDimensional ℂ JonesVector :=
  Module.Finite.equiv linearEquivEuclidean.symm

instance : CompleteSpace JonesVector := FiniteDimensional.completeSpace ℂ _

/-- The linear isometry equivalence between `JonesVector` and `EuclideanSpace ℂ (Fin 2)`. -/
def isometryEquivEuclidean : JonesVector ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toLinearEquiv := linearEquivEuclidean
  norm_map' _ := rfl

/-- Total intensity `‖v‖ ^ 2` of a Jones vector. -/
noncomputable def intensity (v : JonesVector) : ℝ :=
  ‖v‖ ^ 2

/-- The intensity of a Jones vector is nonnegative. -/
lemma intensity_nonneg (v : JonesVector) : 0 ≤ v.intensity :=
  sq_nonneg _

/-- The Hermitian inner product of a Jones vector with itself is its total intensity. -/
lemma intensity_eq_inner (v : JonesVector) :
    (v.intensity : ℂ) = ⟪v, v⟫_ℂ := by
  rw [intensity, Complex.ofReal_pow]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).symm

end JonesVector

/-!

## B. Bundled Jones matrices and module action

-/

/-- A bundled deterministic `2 × 2` complex Jones matrix acting on `JonesVector`. -/
@[ext]
structure JonesMatrix where
  /-- Underlying `2 × 2` complex transfer matrix. -/
  mat : Matrix (Fin 2) (Fin 2) ℂ

namespace JonesMatrix

/-- The equivalence between `JonesMatrix` and `Matrix (Fin 2) (Fin 2) ℂ` given by `mat`. -/
def equivMatrix : JonesMatrix ≃ Matrix (Fin 2) (Fin 2) ℂ where
  toFun := mat
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : Ring JonesMatrix := equivMatrix.ring

instance : Algebra ℂ JonesMatrix := equivMatrix.algebra ℂ

@[simp]
lemma mat_zero : (0 : JonesMatrix).mat = 0 := rfl

@[simp]
lemma mat_one : (1 : JonesMatrix).mat = 1 := rfl

@[simp]
lemma mat_add (A B : JonesMatrix) : (A + B).mat = A.mat + B.mat := rfl

@[simp]
lemma mat_neg (A : JonesMatrix) : (-A).mat = -A.mat := rfl

@[simp]
lemma mat_sub (A B : JonesMatrix) : (A - B).mat = A.mat - B.mat := rfl

@[simp]
lemma mat_smul (c : ℂ) (A : JonesMatrix) : (c • A).mat = c • A.mat := rfl

@[simp]
lemma mat_mul (A B : JonesMatrix) : (A * B).mat = A.mat * B.mat := rfl

instance : Star JonesMatrix where
  star J := ⟨J.matᴴ⟩

@[simp]
lemma mat_star (J : JonesMatrix) : (star J).mat = J.matᴴ := rfl

instance instStarRing : StarRing JonesMatrix where
  star_involutive J := by ext : 1; simp
  star_mul A B := by ext : 1; simp [Matrix.conjTranspose_mul]
  star_add A B := by ext : 1; simp [Matrix.conjTranspose_add]

/-- Adjoint (conjugate transpose) notation for a Jones matrix. -/
scoped postfix:1024 "†" => (star : JonesMatrix → JonesMatrix)

/-- The ring equivalence between `JonesMatrix` and `Matrix (Fin 2) (Fin 2) ℂ`. -/
def ringEquivMatrix : JonesMatrix ≃+* Matrix (Fin 2) (Fin 2) ℂ where
  toEquiv := equivMatrix
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- The `ℂ`-algebra equivalence between `JonesMatrix` and `Matrix (Fin 2) (Fin 2) ℂ`. -/
def algEquivMatrix : JonesMatrix ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toRingEquiv := ringEquivMatrix
  map_smul' _ _ := rfl

instance : SMul JonesMatrix JonesVector where
  smul J v := ⟨J.mat • v.val⟩

@[simp]
lemma val_smul (J : JonesMatrix) (v : JonesVector) :
    (J • v).val = J.mat • v.val := rfl

instance instModuleJonesMatrix : Module JonesMatrix JonesVector where
  one_smul v := by apply JonesVector.ext; exact one_smul _ _
  mul_smul A B v := by apply JonesVector.ext; exact mul_smul _ _ _
  smul_zero A := by apply JonesVector.ext; exact smul_zero _
  smul_add A u v := by apply JonesVector.ext; exact smul_add _ _ _
  add_smul A B v := by apply JonesVector.ext; exact add_smul _ _ _
  zero_smul v := by apply JonesVector.ext; exact zero_smul _ _

instance instSMulCommClassComplex : SMulCommClass ℂ JonesMatrix JonesVector where
  smul_comm c J v := by apply JonesVector.ext; exact smul_comm c J.mat v.val

instance instSMulCommClassJonesMatrix : SMulCommClass JonesMatrix ℂ JonesVector where
  smul_comm J c v := by apply JonesVector.ext; exact smul_comm J.mat c v.val

instance instIsScalarTowerComplex : IsScalarTower ℂ JonesMatrix JonesVector where
  smul_assoc c J v := by apply JonesVector.ext; exact smul_assoc c J.mat v.val

/-- The adjoint of a Jones matrix transposes its action in the Hermitian inner product. -/
lemma inner_smul_right (J : JonesMatrix) (u v : JonesVector) :
    ⟪u, J • v⟫_ℂ = ⟪J† • u, v⟫_ℂ := by
  change ⟪u.val, J.mat • v.val⟫_ℂ = ⟪J.matᴴ • u.val, v.val⟫_ℂ
  simp only [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_smul, Matrix.smul_eq_mulVec,
    Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]

end JonesMatrix

end Optics
