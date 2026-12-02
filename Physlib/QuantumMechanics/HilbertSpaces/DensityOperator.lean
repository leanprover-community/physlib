/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.HilbertSpace.TraceClass.Trace
public import Physlib.QuantumMechanics.HilbertSpaces.Basic

/-!
# Density operators

The positive trace-class operators of trace one on the Hilbert space of a quantum system.

## i. Overview

A density operator of a quantum system is a positive trace-class operator of trace one on its
Hilbert space. The Hilbert space can have any dimension.

## ii. Key results

- `QuantumMechanics.DensityOperator` : the density operators.

## iii. Table of contents

- A. Density operators

## iv. References

* Reed and Simon, Methods of Modern Mathematical Physics, Vol. I: Functional Analysis, Section
  VI.6. [ref: Reed1972]

-/

@[expose] public section

open ContinuousLinearMap

namespace QuantumMechanics

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## A. Density operators -/

variable (H) in
/-- A density operator is a positive trace-class operator of trace one. -/
abbrev DensityOperator := {ρ : TraceClass H // 0 ≤ ρ.toOperator ∧ ρ.trace = 1}

end QuantumMechanics
