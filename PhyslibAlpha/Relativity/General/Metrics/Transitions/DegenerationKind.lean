/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

/-!

# Degeneration kinds

The kinds of parameter degeneration that connect chart families.

## i. Overview

A chart family transition can come from a focal parameter tending to zero or infinity, from an
exact quadratic coordinate change, or from an exact change of coordinates. `DegenerationKind`
records these four kinds.

## ii. Key results

- `Metrics.Transitions.DegenerationKind` : the kinds of parameter degeneration.

## iii. Table of contents

- A. Degeneration kinds

## iv. References

* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
  [ref: morse_feshbach_1953]
-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics

namespace Transitions

/-!

## A. Degeneration kinds

A chart family transition can come from a focal parameter tending to zero or infinity, from an
exact quadratic coordinate change, or from an exact change of coordinates. `DegenerationKind`
records these four kinds.

-/

/-- The kind of parameter degeneration that realises a chart transition. -/
inductive DegenerationKind where
  | focalZero
  | focalInfinity
  | quadraticChange
  | exactChange

end Transitions

end Metrics

end GeneralRelativity
