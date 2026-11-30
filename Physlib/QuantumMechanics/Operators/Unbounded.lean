/-
Copyright (c) 2026 Gregory J. Loges. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gregory J. Loges
-/
module

public import Physlib.QuantumMechanics.Operators.Basic
/-!

# Unbounded operators

## i. Overview

We take a more narrow definition of *unbounded operator* to be a partially-defined linear map
which is both densely-defined and closable.

## ii. Key results

## iii. Table of contents

## iv. References

-/

@[expose] public section

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →ₗ.[ℂ] H}

end LinearPMap
