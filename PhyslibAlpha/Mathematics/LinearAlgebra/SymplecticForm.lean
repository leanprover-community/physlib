/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

/-!

# Almost complex structures and compatible symplectic forms

## i. Overview

This file records almost complex structures on real modules, symplectic bilinear forms, and the
standard tameness and compatibility predicates between them.

## ii. Key results

TODO

## iii. Table of contents

- A. Almost complex structures and compatible symplectic forms

## iv. References

- Adapted from the Tau Ceti library (`TauCeti.Geometry.Symplectic.AlmostComplex`).

-/

public section

open LinearMap

variable {V W X : Type*}

section CayleyFormula

variable {R : Type*} [Ring R]

end CayleyFormula

/-- A pointwise almost complex structure is a real-linear endomorphism whose square is `-1`.

This is the fiberwise object underlying an almost complex structure on a real vector bundle or
manifold. Smoothness is deliberately not bundled here: the linear algebra applies separately on each
tangent space. -/

structure AlmostComplexStructure (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The real-linear endomorphism usually denoted `J`. -/
  toLinearMap : V →ₗ[ℝ] V
  /-- The defining identity `J ∘ J = -1`. -/
  square_neg : toLinearMap.comp toLinearMap = -LinearMap.id

namespace AlmostComplexStructure

variable [AddCommGroup V] [Module ℝ V]

instance : CoeFun (AlmostComplexStructure V) fun _ => V → V :=
  ⟨fun J => J.toLinearMap⟩

/-- Applying `J` twice gives `-v`. -/

@[simp]

lemma apply_apply (J : AlmostComplexStructure V) (v : V) : J (J v) = -v := by
  have h := LinearMap.congr_fun J.square_neg v
  simpa using h

/-- The negation of an almost complex structure is again an almost complex structure. -/

@[expose] def neg (J : AlmostComplexStructure V) : AlmostComplexStructure V where
  toLinearMap := -J.toLinearMap
  square_neg := by
    ext v
    simp

instance : Neg (AlmostComplexStructure V) :=
  ⟨neg⟩

end AlmostComplexStructure

section ComplexLinearMap

variable [AddCommGroup V] [Module ℝ V]
variable [AddCommGroup W] [Module ℝ W]
variable [AddCommGroup X] [Module ℝ X]

end ComplexLinearMap

/-- A symplectic form on a real module is an alternating, nondegenerate bilinear form.

This is the pointwise linear-algebra notion. Closedness of a differential form belongs to the
manifold layer and is not bundled here. -/

structure SymplecticForm (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The underlying real bilinear form. -/
  toBilinForm : LinearMap.BilinForm ℝ V
  /-- Symplectic forms are alternating. -/
  isAlt : toBilinForm.IsAlt
  /-- Symplectic forms are nondegenerate. -/
  nondegenerate : toBilinForm.Nondegenerate

namespace SymplecticForm

variable [AddCommGroup V] [Module ℝ V]

instance : CoeFun (SymplecticForm V) fun _ => V → V → ℝ :=
  ⟨fun ω v w => ω.toBilinForm v w⟩

section OfTames

variable {B : LinearMap.BilinForm ℝ V} {J : AlmostComplexStructure V}

end OfTames

section TangentSpace

variable {ω : SymplecticForm V} {J : AlmostComplexStructure V} {Y : Module.End ℝ V}

end TangentSpace

end SymplecticForm

namespace IsComplexLinearMap

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
variable [AddCommGroup V] [Module ℝ V]
variable {J₀ : AlmostComplexStructure U} {J : AlmostComplexStructure V}
variable {F : U →ₗ[ℝ] V} {ω : SymplecticForm V}

end IsComplexLinearMap
