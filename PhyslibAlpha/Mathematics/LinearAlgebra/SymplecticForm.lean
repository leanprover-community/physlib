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

variable {V : Type*}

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

end SymplecticForm

