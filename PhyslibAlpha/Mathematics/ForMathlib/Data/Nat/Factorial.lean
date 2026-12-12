/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Choose.Basic

/-!

# Nonvanishing factorials and falling-factorial bounds

## i. Overview

The factorial of a natural number is nonzero. Registering this fact as an instance
also lets `NeZero.charZero` infer nonvanishing of factorials cast to characteristic-zero
scalars, so constructions requiring an invertible factorial apply automatically there.

## ii. Key results

TODO

## iii. Table of contents

- A. Nonvanishing factorials and falling-factorial bounds

## iv. References

- Adapted from the Tau Ceti library (`TauCeti.Data.Nat.Factorial.Basic`).

-/

public section

/-- Natural factorials are nonzero, also enabling automatic nonvanishing of their
casts to characteristic-zero scalars. -/

instance instNeZeroFactorial {n : ℕ} : NeZero n.factorial :=
  ⟨Nat.factorial_ne_zero n⟩

namespace Nat

end Nat
