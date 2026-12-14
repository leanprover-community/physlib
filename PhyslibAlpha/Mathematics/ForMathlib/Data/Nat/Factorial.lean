/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Choose.Basic

/-!

# Nonvanishing factorials

The factorial of a natural number is nonzero, registered as an instance.

## i. Overview

The factorial of a natural number is nonzero. As an instance this fact also lets
`NeZero.charZero` infer that factorials cast to scalars of characteristic zero are nonzero. Hence
constructions that require an invertible factorial apply automatically there.

## ii. Key results

- `instNeZeroFactorial` : the factorial of a natural number is nonzero.

## iii. Table of contents

- A. Nonvanishing factorials

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Data.Nat.Factorial.Basic`.

-/

/-! ## A. Nonvanishing factorials -/

public section

/-- Natural factorials are nonzero, also enabling automatic nonvanishing of their
casts to characteristic-zero scalars. -/
instance instNeZeroFactorial {n : ℕ} : NeZero n.factorial :=
  ⟨Nat.factorial_ne_zero n⟩
