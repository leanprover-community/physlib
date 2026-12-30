/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# Convex spaces along injective maps

A type that embeds into a convex space and is closed under convex combinations is a convex space.

## i. Overview

The convex combinations of a convex space `Y` pull back along an injective map `f : X → Y` when
every convex combination of values of `f` is again a value of `f`.

## ii. Key results

- `Function.Injective.convexSpace` : the convex space structure pulled back along an injective map.

## iii. Table of contents

- A. Pulling back convex combinations

## iv. References

* None.

-/

@[expose] public section

open Convexity

/-! ## A. Pulling back convex combinations -/

/-- The convex space structure on `X` pulled back along an injective map `f : X → Y`. The point
`comb w` is the convex combination with weights `w`. -/
abbrev Function.Injective.convexSpace {R X Y : Type*} [PartialOrder R] [Semiring R]
    [IsStrictOrderedRing R] [ConvexSpace R Y] {f : X → Y} (hf : Function.Injective f)
    (comb : StdSimplex R X → X) (h : ∀ w, f (comb w) = w.iConvexComb f) : ConvexSpace R X :=
  .mk comb (fun x ↦ hf (by simp [h, iConvexComb])) fun w ↦ hf (by
    simp only [h, iConvexComb, StdSimplex.map_map, StdSimplex.map_sConvexComb,
      sConvexComb_sConvexComb])
