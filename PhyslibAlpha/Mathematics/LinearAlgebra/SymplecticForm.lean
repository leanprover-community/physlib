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

# Symplectic forms on a vector space

A symplectic form on a real vector space is an alternating nondegenerate bilinear form.

## i. Overview

A symplectic form on a real module `V` is an alternating nondegenerate bilinear form. It is the
linear model of the symplectic form on the phase space of a mechanical system. Closedness belongs
to differential forms on manifolds and is not part of this notion.

## ii. Key results

- `SymplecticForm` : alternating nondegenerate bilinear forms on a real module.

## iii. Table of contents

- A. Symplectic forms on a vector space

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Geometry.Symplectic.AlmostComplex`.

-/

/-! ## A. Symplectic forms on a vector space -/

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
