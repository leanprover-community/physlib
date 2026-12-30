/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Optics.Polarization.Jones
public import Mathlib.Analysis.Matrix.PosDef

/-!

# Polarization Coherency Matrices

Positive-semidefinite `2 × 2` complex coherency matrices for classical polarization optics,
together with the outer-product map from `Optics.JonesVector` and congruence action by
`Optics.JonesMatrix`.

## i. Overview

Following the bundled design of `Optics.StokesVector` and `Optics.JonesVector`, this module
introduces `CoherencyMatrix` as a structure bundling a `2 × 2` complex matrix with a proof of
positive semidefiniteness (`Matrix.PosSemidef`). Because `PosSemidef` matrices over `ℂ` are closed
under addition, nonnegative real scaling, and congruence `J C Jᴴ`, `CoherencyMatrix` forms an
`ℝ≥0`-module representing incoherent optical superposition.

## ii. Key results

- `Optics.CoherencyMatrix` : Bundled `2 × 2` complex positive-semidefinite coherency matrix.
- `Optics.CoherencyMatrix.intensity` : Total intensity `Re (Tr C)` of a coherency matrix.
- `Optics.CoherencyMatrix.intensity_nonneg` : Nonnegativity of coherency-matrix intensity.
- `Optics.JonesVector.toCoherencyMatrix` : Outer product of a Jones vector with itself.
- `Optics.JonesVector.toCoherencyMatrix_globalPhase` : Invariance under unit-norm global phase.
- `Optics.JonesMatrix.actCoherencyMatrix` : `ℝ≥0`-linear congruence action `J C Jᴴ`.
- `Optics.JonesMatrix.actCoherencyMatrix_one` : Identity Jones matrix acts trivially.
- `Optics.JonesMatrix.actCoherencyMatrix_mul` : Composition law for successive Jones matrices.
- `Optics.JonesMatrix.actCoherencyMatrix_toCoherencyMatrix` : Equivariance with `J • v`.

## iii. Table of contents

- A. Bundled positive-semidefinite coherency matrices
- B. Jones outer products and congruence action

## iv. References

- M. Born and E. Wolf, *Principles of Optics*, 7th expanded ed., §10.9. [ref: born_wolf_optics]
- D. H. Goldstein, *Polarized Light*, 3rd ed., Chapter 10. [ref: goldstein_polarized_light]

-/

@[expose] public section

open scoped ComplexOrder Matrix NNReal

namespace Optics

/-!

## A. Bundled positive-semidefinite coherency matrices

-/

/-- A bundled `2 × 2` complex coherency matrix carrying a positive-semidefiniteness proof. -/
@[ext]
structure CoherencyMatrix where
  /-- Underlying `2 × 2` complex coherency matrix. -/
  mat : Matrix (Fin 2) (Fin 2) ℂ
  /-- Physical positive-semidefiniteness (and hence Hermiticity) of the coherency matrix. -/
  posSemidef : mat.PosSemidef

namespace CoherencyMatrix

instance : Zero CoherencyMatrix where
  zero := ⟨0, Matrix.PosSemidef.zero⟩

@[simp]
lemma mat_zero : (0 : CoherencyMatrix).mat = 0 := rfl

instance : Add CoherencyMatrix where
  add C D := ⟨C.mat + D.mat, C.posSemidef.add D.posSemidef⟩

@[simp]
lemma mat_add (C D : CoherencyMatrix) : (C + D).mat = C.mat + D.mat := rfl

instance instAddCommMonoid : AddCommMonoid CoherencyMatrix where
  add_assoc C D E := CoherencyMatrix.ext (add_assoc C.mat D.mat E.mat)
  zero_add C := CoherencyMatrix.ext (zero_add C.mat)
  add_zero C := CoherencyMatrix.ext (add_zero C.mat)
  add_comm C D := CoherencyMatrix.ext (add_comm C.mat D.mat)
  nsmul := nsmulRec

instance : SMul ℝ≥0 CoherencyMatrix where
  smul a C :=
    ⟨(a : ℂ) • C.mat, C.posSemidef.smul (RCLike.ofReal_nonneg.mpr a.coe_nonneg)⟩

@[simp]
lemma mat_smul (a : ℝ≥0) (C : CoherencyMatrix) : (a • C).mat = (a : ℂ) • C.mat := rfl

instance instModuleNNReal : Module ℝ≥0 CoherencyMatrix where
  one_smul C := by ext : 1; simp
  mul_smul a b C := by ext : 1; simp [mul_smul]
  smul_zero a := by ext : 1; simp
  smul_add a C D := by ext : 1; simp
  add_smul a b C := by ext : 1; simp [add_smul]
  zero_smul C := by ext : 1; simp

/-- Total intensity `Re (Tr C)` of a coherency matrix. -/
def intensity (C : CoherencyMatrix) : ℝ :=
  (C.mat.trace).re

lemma intensity_eq (C : CoherencyMatrix) :
    C.intensity = (C.mat 0 0).re + (C.mat 1 1).re := by
  simp [intensity, Matrix.trace_fin_two]

lemma intensity_nonneg (C : CoherencyMatrix) : 0 ≤ C.intensity := by
  rw [intensity_eq]
  have h0 : (0 : ℝ) ≤ (C.mat 0 0).re :=
    (RCLike.nonneg_iff.mp (C.posSemidef.diag_nonneg (i := (0 : Fin 2)))).1
  have h1 : (0 : ℝ) ≤ (C.mat 1 1).re :=
    (RCLike.nonneg_iff.mp (C.posSemidef.diag_nonneg (i := (1 : Fin 2)))).1
  exact add_nonneg h0 h1

end CoherencyMatrix

/-!

## B. Jones outer products and congruence action

-/

/-- Outer product `v vᴴ`. Its rank is at most one, including the dark state. -/
def JonesVector.toCoherencyMatrix (v : JonesVector) : CoherencyMatrix where
  mat := Matrix.vecMulVec v.val.ofLp (star v.val.ofLp)
  posSemidef := Matrix.posSemidef_vecMulVec_self_star v.val.ofLp

@[simp]
lemma JonesVector.mat_toCoherencyMatrix (v : JonesVector) :
    v.toCoherencyMatrix.mat = Matrix.vecMulVec v.val.ofLp (star v.val.ofLp) := rfl

/-- Scaling a Jones vector by a complex amplitude scales its coherency matrix by `‖c‖₊ ^ 2`. -/
lemma JonesVector.toCoherencyMatrix_smul (c : ℂ) (v : JonesVector) :
    (c • v).toCoherencyMatrix = (‖c‖₊ ^ 2) • v.toCoherencyMatrix := by
  ext : 1
  simp [smul_smul, Complex.conj_mul']

/-- The coherency matrix forgets the common phase of a Jones vector. -/
lemma JonesVector.toCoherencyMatrix_globalPhase (v : JonesVector) (c : ℂ) (hc : ‖c‖ = 1) :
    (c • v).toCoherencyMatrix = v.toCoherencyMatrix := by
  simp [toCoherencyMatrix_smul, show ‖c‖₊ = 1 from NNReal.eq hc]

/-- Congruence action `J C Jᴴ` of a Jones matrix on a coherency matrix as an `ℝ≥0`-linear map,
preserving positive semidefiniteness. -/
def JonesMatrix.actCoherencyMatrix (J : JonesMatrix) :
    CoherencyMatrix →ₗ[ℝ≥0] CoherencyMatrix where
  toFun C := ⟨J.mat * C.mat * J.matᴴ, C.posSemidef.mul_mul_conjTranspose_same J.mat⟩
  map_add' C D := by ext : 1; simp [mul_add, add_mul]
  map_smul' a C := by ext : 1; simp

@[simp]
lemma JonesMatrix.mat_actCoherencyMatrix (J : JonesMatrix) (C : CoherencyMatrix) :
    (J.actCoherencyMatrix C).mat = J.mat * C.mat * J.matᴴ := rfl

@[simp]
lemma JonesMatrix.actCoherencyMatrix_one :
    (1 : JonesMatrix).actCoherencyMatrix = LinearMap.id := by
  ext : 2
  simp

lemma JonesMatrix.actCoherencyMatrix_mul (A B : JonesMatrix) :
    (A * B).actCoherencyMatrix = A.actCoherencyMatrix ∘ₗ B.actCoherencyMatrix := by
  ext : 2
  simp [Matrix.mul_assoc]

/-- Congruence action of a Jones matrix commutes with mapping a Jones vector to
`CoherencyMatrix`. -/
lemma JonesMatrix.actCoherencyMatrix_toCoherencyMatrix (J : JonesMatrix) (v : JonesVector) :
    J.actCoherencyMatrix v.toCoherencyMatrix = (J • v).toCoherencyMatrix := by
  ext : 1
  simp [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

end Optics
