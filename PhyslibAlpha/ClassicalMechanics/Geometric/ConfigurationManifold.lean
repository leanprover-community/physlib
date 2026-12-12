/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Tactic.Variable
public import Physlib.SpaceAndTime.Time.Basic

/-!

# The configuration manifold of a mechanical system

The possible positions of a mechanical system form a smooth manifold, its configuration manifold.

## i. Overview

The configuration manifold `Q` of a mechanical system is a smooth manifold modelled on a real
normed space `E`, finite-dimensional for a system with finitely many degrees of freedom. A tangent
vector at a point `q` is a velocity at the position `q`, and the tangent bundle `TQ` is the space
of states of motion, pairs of a position and a velocity. A trajectory `γ : Time → Q` has at each
instant `t` the state of motion `velocity I γ t`, the position `γ t` together with the velocity of
`γ` at `t`.

`ConfigurationManifold I Q` is a `variable_alias` for the instances making `Q` a smooth manifold
modelled on `I`. Writing

```
variable? {Q : Type*} [ConfigurationManifold I Q]
```

inserts the instances `TopologicalSpace Q`, `ChartedSpace H Q` and `IsManifold I ∞ Q`.

## ii. Key results

- `ConfigurationManifold` : The configuration manifold of a mechanical system.
- `velocity` : The state of motion of a trajectory at an instant.

## iii. Table of contents

- A. The configuration manifold
- B. The state of motion of a trajectory

## iv. References

- R. Abraham, J. E. Marsden, *Foundations of Mechanics*, second edition, section 3.5
  [ref: AbrahamMarsden1978].
- J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, second edition,
  section 7.1 [ref: MarsdenRatiu1999].

-/

@[expose] public section

open scoped Manifold ContDiff

namespace ClassicalMechanics.Geometric

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)

/-!

## A. The configuration manifold

-/

/-- The configuration manifold of a mechanical system: the instances making `Q` a smooth manifold
modelled on `I`. Its points are the positions of the system. This is a `variable_alias`, to be
used with `variable?`. -/
@[variable_alias]
structure ConfigurationManifold (Q : Type*) [TopologicalSpace Q] [ChartedSpace H Q]
    [IsManifold I ∞ Q]

/-!

## B. The state of motion of a trajectory

-/

variable {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]

/-- The state of motion of a trajectory `γ` at time `t`: the position `γ t` together with the
velocity of `γ` at `t`, as a point of the tangent bundle. -/
noncomputable def velocity (γ : Time → Q) (t : Time) : TangentBundle I Q :=
  ⟨γ t, mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)⟩

/-- The state of motion of a trajectory at `t` lies over the position at `t`. -/
@[simp]
lemma velocity_proj (γ : Time → Q) (t : Time) : (velocity I γ t).proj = γ t := rfl

end ClassicalMechanics.Geometric
