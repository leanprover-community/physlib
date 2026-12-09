/-
Copyright (c) 2026 Gregory J. Loges. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gregory J. Loges
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Physlib.SpaceAndTime.WaveVectorSpace.Fourier.SchwartzMap
/-!

# Fourier transforms between `L²(Space d, E)` and `L²(WaveVectorSpace d, E)`

## i. Overview

## ii. Key results

## iii. Table of contents

## iv. References

-/

@[expose] public section

variable {d : ℕ}

namespace WaveVectorSpace

noncomputable section L2

open MeasureTheory SchwartzMap
open scoped Real

variable (a : ℝ) (b : ℝˣ)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

end L2

end WaveVectorSpace
