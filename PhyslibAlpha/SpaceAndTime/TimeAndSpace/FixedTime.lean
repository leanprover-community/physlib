/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.SpaceAndTime.Space.Module
public import Physlib.SpaceAndTime.Time.InnerProductSpace
public import Aesop
/-!

# Fields at a fixed time or at a fixed position

Smoothness of a field of time and position at a fixed time and at a fixed position.

## i. Overview

A field `f : Time → Space → M` is differentiable as a function of time and position if its
uncurried form `↿f` on `Time × Space` is. This module records that such a field is then
differentiable in the position at each fixed time and in the time at each fixed position. The
same holds for continuous differentiability of any order.

## ii. Key results

- `TimeAndSpace.differentiable_fixedTime` : A differentiable field is differentiable in the position
  at a fixed time.
- `TimeAndSpace.differentiable_fixedPosition` : A differentiable field is differentiable in the time
  at a fixed position.
- `TimeAndSpace.contDiff_fixedTime` : A field that is `n` times continuously differentiable is so in
  the position at a fixed time.

## iii. Table of contents

- A. Fixed time and fixed position

## iv. References

* None.
-/

@[expose] public section

namespace TimeAndSpace

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {f : Time → Space → M}

/-!

## A. Fixed time and fixed position

-/

/-- A differentiable function of time and position is differentiable in position at a fixed time. -/
lemma differentiable_fixedTime (hf : Differentiable ℝ ↿f) (t : Time) : Differentiable ℝ (f t) :=
  hf.comp ((differentiable_const t).prodMk differentiable_id)

/-- A differentiable function of time and position is differentiable in time at a fixed position. -/
lemma differentiable_fixedPosition (hf : Differentiable ℝ ↿f) (x : Space) :
    Differentiable ℝ fun t => f t x :=
  hf.comp (differentiable_id.prodMk (differentiable_const x))

/-- A function of time and position that is `n` times continuously differentiable is so in position
at a fixed time. -/
lemma contDiff_fixedTime {n : WithTop ℕ∞} (hf : ContDiff ℝ n ↿f) (t : Time) :
    ContDiff ℝ n (f t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

end TimeAndSpace
