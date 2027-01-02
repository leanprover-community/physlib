/-
Copyright (c) 2026 Michal Mogielnicki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michal Mogielnicki
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Tactic.Variable

/-!
# Configuration spaces

Smooth manifolds without boundary.

## i. Overview

The configuration space of a mechanical system is the manifold of its configurations.

`ConfigurationSpace I M` is a `variable_alias` for the instances making the type `M` a smooth
manifold without boundary modelled on `I`. It carries no data and is not a class. To assume that
`M` is a configuration space one types

```
variable? (M : Type*) [ConfigurationSpace I M]
```

and Lean inserts the instances `TopologicalSpace M`, `ChartedSpace H M`, `IsManifold I ∞ M` and
`BoundarylessManifold I M`. A type with these instances, such as a normed space or `Space d`, is
used as a configuration space directly.

## ii. Key results

- `ConfigurationSpace` : the `variable_alias` for a smooth manifold without boundary.

## iii. Table of contents

- A. Configuration spaces

## iv. References

* V. I. Arnold, Mathematical Methods of Classical Mechanics. [ref: arnold_mechanics]
-/

@[expose] public section

namespace ClassicalMechanics

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-!
## A. Configuration spaces
-/

/-- The configuration space of a mechanical system: the instances making `M` a smooth manifold
  without boundary, modelled on `I`. This is a `variable_alias`, to be used with `variable?`. -/
@[variable_alias]
structure ConfigurationSpace (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

end ClassicalMechanics
