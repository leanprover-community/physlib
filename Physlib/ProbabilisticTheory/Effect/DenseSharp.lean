/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Effect.Sharp
public import Physlib.ProbabilisticTheory.OrderUnit.Archimedean

/-!
# Theories with dense sharp effects

Theories in which every observable is a limit of linear combinations of sharp effects.

## i. Overview

The events of a classical system are its sharp effects and they span a dense subspace of its
observables.

## ii. Key results

- `ProbabilisticTheory.HasDenseSharpEffects` : the sharp effects span a dense subspace of the
  observables.

## iii. Table of contents

- A. Dense sharp effects

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory

/-! ## A. Dense sharp effects -/

/-- Every observable is a limit of linear combinations of sharp effects. -/
class HasDenseSharpEffects (P : ProbabilisticTheory) : Prop where
  /-- The sharp effects span a dense subspace of the observables. -/
  dense_span : Dense (Submodule.span ℝ (Set.extremePoints ℝ P.Effect) : Set P.Observables)

end ProbabilisticTheory
