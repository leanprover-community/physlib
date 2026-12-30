/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.Geometry.Convex.Set
public import Mathlib.Topology.UnitInterval
public import Physlib.ProbabilisticTheory.Effect.Basic

/-!
# Convexity and mixtures of effects

The effect interval is convex, so effects can be mixed with a given probability.

## i. Overview

The effect interval `[0, 1]` is convex: randomizing between two effects with some probability
gives back an effect. Physically, flipping a biased coin to decide which of two measurements to
actually run is itself a legitimate measurement.

## ii. Key results

- `Effect.convex` : the effect interval is convex.
- `Effect.mix` : randomize between two effects with a given probability.

## iii. Table of contents

- A. Convexity and mixtures of effects

## iv. References

* None.

-/

@[expose] public section

open Convexity

namespace ProbabilisticTheory.Effect

variable {P : ProbabilisticTheory}

/-!

## A. Convexity and mixtures of effects

-/

/-- The effect interval is convex. -/
lemma convex : Convex ℝ P.Effect := convex_Icc 0 1

attribute [local instance] ConvexSpace.ofModule in
/-- Choosing one of finitely many effects at random is an effect. -/
noncomputable instance : ConvexSpace ℝ P.Effect :=
  .subtype _ (.of_convexCombPair_mem fun _ _ ha hb hab _ hx _ hy ↦ by
    simpa using convex hx hy ha hb hab)

/-- Randomize between two effects with probability `t` of testing the first. -/
noncomputable def mix (e f : P.Effect) (t : unitInterval) : P.Effect :=
  convexCombPair (t : ℝ) (1 - t) t.2.1 (sub_nonneg.mpr t.2.2) (add_sub_cancel _ _) e f

attribute [local instance] ConvexSpace.ofModule in
/-- Evaluation of a mixture is the pointwise convex combination. -/
@[simp]
lemma coe_mix (e f : P.Effect) (t : unitInterval) :
    ((mix e f t : P.Effect) : P.Observables) = (t : ℝ) • e.1 + (1 - (t : ℝ)) • f.1 :=
  (subtypeVal_convexCombPair ..).trans (convexCombPair_eq_sum ..)

end ProbabilisticTheory.Effect
