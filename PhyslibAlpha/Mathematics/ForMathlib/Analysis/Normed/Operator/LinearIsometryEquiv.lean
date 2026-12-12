/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.LinearAlgebra.Prod

/-!

# Reflections of a product of normed spaces

The reflection of `E × F` that negates the first coordinate is a linear isometry equivalence.

## i. Overview

The product `E × F` carries the supremum norm. Negating the first coordinate preserves this norm
and is linear, so the map `(x, y) ↦ (-x, y)` is a linear isometry equivalence of `E × F` with
itself.

## ii. Key results

- `LinearIsometryEquiv.negFst` : The reflection `(x, y) ↦ (-x, y)` of `E × F` as a linear
  isometry equivalence.

## iii. Table of contents

- A. Reflections of a product

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Prod`.

-/

@[expose] public section

/-!

## A. Reflections of a product

-/

noncomputable section



section

namespace LinearIsometryEquiv

section NegFst

variable (R E F : Type*) [Semiring R] [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [Module R E] [Module R F]

/-- The reflection `(x, y) ↦ (-x, y)` of `E × F`, negating the first coordinate, as a linear
isometry equivalence. -/
def negFst : E × F ≃ₗᵢ[R] E × F where
  toLinearEquiv := (LinearEquiv.neg R).prodCongr (LinearEquiv.refl R F)
  norm_map' z := by simp [Prod.norm_def]

end NegFst

end LinearIsometryEquiv

end

end
