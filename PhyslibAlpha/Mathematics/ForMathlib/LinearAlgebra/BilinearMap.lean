/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Data.Fin.Tuple.Reflection
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Tactic.FinCases

/-!

# Bilinear maps from multilinear maps in two variables

A multilinear map in two variables read as a bilinear map.

## i. Overview

A multilinear map on the constant family `fun _ : Fin 2 => V` and a bilinear map on `V` carry the
same data. `MultilinearMap.toBilinMap` reads a multilinear map `m` as the bilinear map
`(x, y) ↦ m ![x, y]`. If `m` vanishes on a repeated argument this bilinear map is alternating.

## ii. Key results

- `MultilinearMap.toBilinMap` : the bilinear map `(x, y) ↦ m ![x, y]`.
- `MultilinearMap.toBilinMap_apply` : the value of that bilinear map on a pair.
- `MultilinearMap.isAlt_toBilinMap` : it is alternating when `m` vanishes on a repeated argument.

## iii. Table of contents

- A. Bilinear maps from multilinear maps in two variables

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.LinearAlgebra.BilinearMap.Multilinear`.

-/

/-! ## A. Bilinear maps from multilinear maps in two variables -/

public section

variable {R V N : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid N] [Module R N]

namespace MultilinearMap

/-- The bilinear map `(x, y) ↦ m ![x, y]` of a multilinear map `m` in two variables. -/
def toBilinMap (m : MultilinearMap (RingHom.id R) (fun _ : Fin 2 => V)
    N) : LinearMap.BilinMap R V N :=
  LinearMap.mk₂ R (fun x y => m ![x, y])
    (fun x x' y => m.cons_add ![y] x x')
    (fun c x y => m.cons_smul ![y] c x)
    (fun x y y' => by simpa using m.snoc_add ![x] y y')
    (fun c x y => by simpa using m.snoc_smul ![x] c y)

@[simp]
theorem toBilinMap_apply (m : MultilinearMap (RingHom.id R) (fun _ : Fin 2 => V) N) (x y : V) :
    m.toBilinMap x y = m ![x, y] :=
  (rfl)

/-- The bilinear map of a multilinear map that vanishes on a repeated argument is alternating. -/
theorem isAlt_toBilinMap {m : MultilinearMap (RingHom.id R) (fun _ : Fin 2 => V) N}
    (h : ∀ x : V, m ![x, x] = 0) : m.toBilinMap.IsAlt :=
  fun x => (toBilinMap_apply m x x).trans (h x)

end MultilinearMap
