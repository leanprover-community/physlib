/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul

/-!

# Jones calculus

Jones vectors, their intensity, and the linear action of optical elements.

## i. Overview

A Jones vector records the complex amplitudes of the electric field in a fixed pair
of transverse directions. Addition describes coherent superposition in this basis.
The intensity is the sum of the squared moduli of the two components.

A Jones matrix acts on column vectors. In a product `A * B`, light passes through
`B` first and then through `A`.

## ii. Key results

- `Optics.JonesVector` : A pair of complex transverse amplitudes.
- `Optics.JonesVector.intensity_nonneg` : Nonnegativity of the intensity.
- `Optics.JonesMatrix.act` : Action of an optical element on a Jones vector.
- `Optics.JonesMatrix.act_add` : Preservation of coherent superposition.
- `Optics.JonesMatrix.act_smul` : Compatibility with complex scaling.
- `Optics.JonesMatrix.mul_act` : Action of successive optical elements.

## iii. Table of contents

- A. Bundled Jones vectors
- B. Bundled Jones matrices

## iv. References

- M. Born and E. Wolf, *Principles of Optics*, 7th expanded ed., §10.9. [ref: born_wolf_optics]
- D. H. Goldstein, *Polarized Light*, 3rd ed., Chapter 10. [ref: goldstein_polarized_light]

-/

@[expose] public section

open scoped Matrix

namespace Optics

/-!

## A. Bundled Jones vectors

-/

/-- A bundled two-component complex Jones vector representing transverse electric field
amplitudes. -/
@[ext]
structure JonesVector where
  /-- Transverse complex amplitude components. -/
  val : Fin 2 → ℂ

namespace JonesVector

instance : Zero JonesVector where
  zero := ⟨0⟩

@[simp]
lemma zero_val : (0 : JonesVector).val = 0 := rfl

instance : Add JonesVector where
  add u v := ⟨u.val + v.val⟩

@[simp]
lemma add_val (u v : JonesVector) : (u + v).val = u.val + v.val := rfl

instance instAddCommMonoid : AddCommMonoid JonesVector where
  add_assoc u v w := by ext i; exact add_assoc _ _ _
  zero_add u := by ext i; exact zero_add _
  add_zero u := by ext i; exact add_zero _
  add_comm u v := by ext i; exact add_comm _ _
  nsmul := nsmulRec

instance : SMul ℂ JonesVector where
  smul c v := ⟨c • v.val⟩

@[simp]
lemma smul_val (c : ℂ) (v : JonesVector) : (c • v).val = c • v.val := rfl

instance instModuleComplex : Module ℂ JonesVector where
  one_smul v := by ext i; simp
  mul_smul a b v := by ext i; simp [mul_assoc]
  smul_zero a := by ext i; simp
  smul_add a u v := by ext i; simp [mul_add]
  add_smul a b v := by ext i; simp [add_mul]
  zero_smul v := by ext i; simp

/-- Total intensity `‖v 0‖² + ‖v 1‖²` of a Jones vector. -/
def intensity (v : JonesVector) : ℝ :=
  Complex.normSq (v.val 0) + Complex.normSq (v.val 1)

/-- The intensity of a Jones vector is nonnegative. -/
lemma intensity_nonneg (v : JonesVector) : 0 ≤ v.intensity :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

end JonesVector

/-!

## B. Bundled Jones matrices

-/

/-- A bundled deterministic `2 × 2` complex Jones matrix acting on `JonesVector`. -/
@[ext]
structure JonesMatrix where
  /-- Underlying `2 × 2` complex transfer matrix. -/
  mat : Matrix (Fin 2) (Fin 2) ℂ

namespace JonesMatrix

instance : One JonesMatrix where
  one := ⟨1⟩

@[simp]
lemma one_mat : (1 : JonesMatrix).mat = 1 := rfl

instance : Mul JonesMatrix where
  mul A B := ⟨A.mat * B.mat⟩

@[simp]
lemma mul_mat (A B : JonesMatrix) : (A * B).mat = A.mat * B.mat := rfl

instance instMonoid : Monoid JonesMatrix where
  mul_assoc A B C := by ext i j; simp [Matrix.mul_assoc]
  one_mul A := by ext i j; simp
  mul_one A := by ext i j; simp
  npow := npowRec

/-- Action of a Jones matrix on a Jones vector. -/
def act (J : JonesMatrix) (v : JonesVector) : JonesVector :=
  ⟨J.mat *ᵥ v.val⟩

/-- The identity Jones matrix acts trivially on any Jones vector. -/
@[simp]
lemma one_act (v : JonesVector) : (1 : JonesMatrix).act v = v := by
  ext i
  simp [act]

/-- An optical element preserves coherent superposition. -/
lemma act_add (J : JonesMatrix) (u v : JonesVector) :
    J.act (u + v) = J.act u + J.act v := by
  apply JonesVector.ext
  simp [act, Matrix.mulVec_add]

/-- Scaling both input amplitudes by a complex number scales the output by the same factor. -/
lemma act_smul (J : JonesMatrix) (c : ℂ) (v : JonesVector) :
    J.act (c • v) = c • J.act v := by
  apply JonesVector.ext
  simp [act, Matrix.mulVec_smul]

/-- In a product of Jones matrices, the rightmost element acts first. -/
lemma mul_act (A B : JonesMatrix) (v : JonesVector) :
    (A * B).act v = A.act (B.act v) := by
  ext i
  simp [act, Matrix.mulVec_mulVec]

end JonesMatrix

end Optics
