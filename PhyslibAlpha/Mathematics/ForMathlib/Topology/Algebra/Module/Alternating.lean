/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-!

# Pullback of continuous alternating maps

The pullback of a continuous alternating map as a pullback of multilinear maps.

## i. Overview

The continuous multilinear map underlying the pullback of a continuous alternating map along a
continuous linear map is the multilinear pullback. This identity moves between the two APIs
without unfolding their implementations.

## ii. Key results

- `ContinuousAlternatingMap.toContinuousMultilinearMap_compContinuousLinearMap` : taking the
  underlying multilinear map commutes with pullback.

## iii. Table of contents

- A. Pullback of continuous alternating maps

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Topology.Algebra.Module.Alternating.Basic`.

-/

/-! ## A. Pullback of continuous alternating maps -/

public section

namespace ContinuousAlternatingMap

/-- Taking the underlying multilinear map commutes with continuous linear pullback. -/
@[simp] theorem toContinuousMultilinearMap_compContinuousLinearMap
    {R E F G ι : Type*} [Semiring R]
    [AddCommMonoid E] [Module R E] [TopologicalSpace E]
    [AddCommMonoid F] [Module R F] [TopologicalSpace F]
    [AddCommMonoid G] [Module R G] [TopologicalSpace G]
    (φ : F [⋀^ι]→L[R] G) (f : E →L[R] F) :
    (φ.compContinuousLinearMap f).toContinuousMultilinearMap =
      φ.toContinuousMultilinearMap.compContinuousLinearMap (fun _ ↦ f) := (rfl)

variable {A S M M' N ι : Type*} [Semiring A] [Semiring S]
  [AddCommMonoid M] [Module A M] [TopologicalSpace M]
  [AddCommMonoid M'] [Module A M'] [TopologicalSpace M']
  [AddCommMonoid N] [Module A N] [TopologicalSpace N] [ContinuousAdd N]
  [Module S N] [ContinuousConstSMul S N] [SMulCommClass A S N]

end ContinuousAlternatingMap
