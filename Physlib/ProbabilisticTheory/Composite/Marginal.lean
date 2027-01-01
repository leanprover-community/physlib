/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Composite.Basic
public import Physlib.ProbabilisticTheory.State.Basic

/-!
# Marginals of states of composite systems

The marginals of a state of a composite system are the states of the two systems.

## i. Overview

An experiment on one of two systems only sees the observables of that system. A state `ω` of the
composite system therefore gives each system a state of its own, its marginal.

## ii. Key results

- `ProbabilisticTheory.Composite.marginalLeft` : the state of the first system.
- `ProbabilisticTheory.Composite.marginalRight` : the state of the second system.

## iii. Table of contents

- A. The marginals of a state

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilisticTheory.Composite

variable {P Q R : ProbabilisticTheory} (C : Composite P Q R) {ω : R.State}

/-! ## A. The marginals of a state -/

/-- The left marginal of a state of a composite system is the state of the first system. -/
def marginalLeft (ω : R.State) : P.State := ω.comap C.includeLeft

/-- The right marginal of a state of a composite system is the state of the second system. -/
def marginalRight (ω : R.State) : Q.State := ω.comap C.includeRight

@[simp]
lemma marginalLeft_apply (a : P.Observables) : C.marginalLeft ω a = ω (C.prod a 1) := rfl

@[simp]
lemma marginalRight_apply (b : Q.Observables) : C.marginalRight ω b = ω (C.prod 1 b) := rfl

end ProbabilisticTheory.Composite
