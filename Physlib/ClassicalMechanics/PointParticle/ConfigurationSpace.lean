/-
Copyright (c) 2026 Robert Forrest. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Forrest
-/
module

public import Physlib.ClassicalMechanics.ConfigurationSpace.Basic
public import Physlib.SpaceAndTime.Space.Basic

/-!
# Configuration space of a point particle

The position of an unconstrained point particle in `d` dimensions is a point of `Space d`.

## i. Overview

The standard smooth manifold structure on physical space supplies the charts for the
particle's configuration space.

## ii. Key results

- `PointParticle.ConfigurationSpace` : physical space `Space d`, as the configuration space of the
  particle.

## iii. Table of contents

- A. Point-particle configurations

## iv. References

* See `Physlib.ClassicalMechanics.ConfigurationSpace.Basic` for the general definition.
-/

@[expose] public section

namespace ClassicalMechanics

open scoped Manifold

/-!
## A. Point-particle configurations
-/

/-- The configuration space of an unconstrained point particle in
`d`-dimensional Euclidean space: physical space `Space d`. -/
abbrev PointParticle.ConfigurationSpace (d : ℕ) : Type := Space d

-- `Space d` has the instances of `ClassicalMechanics.ConfigurationSpace`.
example (d : ℕ) : BoundarylessManifold (𝓡 d) (PointParticle.ConfigurationSpace d) := inferInstance

end ClassicalMechanics
