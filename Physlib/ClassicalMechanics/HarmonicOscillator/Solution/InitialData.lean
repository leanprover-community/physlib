/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nathaneal Sajan, Joseph Tooby-Smith, Lode Vermeulen
-/
module

public import Physlib.ClassicalMechanics.HarmonicOscillator.Basic
/-!

# Initial conditions for the harmonic oscillator

We recover the oscillator's state at time zero from initial data given at one or two times.

## i. Overview

A mass on a spring can pass through equilibrium in either direction. Its position alone
does not tell us which way it is moving. Its position and velocity at any one time
determine the motion. Two positions or two velocities can also determine the motion,
depending on the time between them.

## ii. Key results

- `InitialConditionsAtTime.toInitialConditions` uses position and velocity at one time.
- `InitialConditionsFromTwoPositions.toInitialConditions` uses positions at two times.
- `InitialConditionsFromTwoVelocities.toInitialConditions` uses velocities at two times.

## iii. Table of contents

- A. Definition of the initial conditions
- B. Relation to other types of initial conditions
  - B.1. Initial conditions at arbitrary time
  - B.2. Initial conditions from two positions at different times
  - B.3. Initial conditions from two velocities at different times
- C. The zero initial conditions

## iv. References

References for the classical harmonic oscillator include:

* Landau & Lifshitz, Mechanics, page 58, section 21. [ref: landau_mechanics]
-/

@[expose] public

noncomputable section

namespace ClassicalMechanics.HarmonicOscillator

open Real

/-!

## A. Definition of the initial conditions

The initial conditions specify the displacement from equilibrium and the velocity at time zero.
For example, if we release the mass from rest to the right of equilibrium, its initial
displacement points to the right and its initial velocity is zero.

-/

/-- The position and velocity of the harmonic oscillator at time zero. -/
@[ext] structure InitialConditions where
  /-- The initial position of the harmonic oscillator. -/
  x₀ : EuclideanSpace ℝ (Fin 1)
  /-- The initial velocity of the harmonic oscillator. -/
  v₀ : EuclideanSpace ℝ (Fin 1)

/-!

## B. Relation to other types of initial conditions

After half a period, both position and velocity reverse sign. After a full period, both
repeat. If the times differ by a multiple of half a period, the first position already
determines the second. The two positions then give no information about the velocity
at the first time. Likewise, two velocities leave the position at the first time unknown.

For an oscillator `S` with angular frequency `S.ω`, two positions or two velocities at
times `t₁` and `t₂` determine the motion precisely when `sin (S.ω * (t₂ - t₁)) ≠ 0`.
Both conversions are defined for all time pairs. Under this condition, `Consistency.lean`
proves that the resulting motion has the specified positions or velocities at both times.
`AmplitudePhase.lean` describes the motion by its amplitude and phase.

### B.1. Initial conditions at arbitrary time

Given the position and velocity at an arbitrary time `t₀`, we recover the state at time
zero by evolving the oscillator by `-t₀`.

-/

/-- The position and velocity of the oscillator at time `t₀`. -/
@[ext] structure InitialConditionsAtTime where
  /-- The time at which the initial conditions are specified. -/
  t₀ : Time
  /-- The position at time `t₀`. -/
  xT₀ : EuclideanSpace ℝ (Fin 1)
  /-- The velocity at time `t₀`. -/
  vT₀ : EuclideanSpace ℝ (Fin 1)

namespace InitialConditionsAtTime

/-- Recover the state at time zero from the position and velocity at time `t₀`. -/
noncomputable def toInitialConditions (S : HarmonicOscillator)
    (IC : InitialConditionsAtTime) : InitialConditions where
  x₀ := cos (S.ω * IC.t₀) • IC.xT₀ - (sin (S.ω * IC.t₀) / S.ω) • IC.vT₀
  v₀ := S.ω • sin (S.ω * IC.t₀) • IC.xT₀ + cos (S.ω * IC.t₀) • IC.vT₀

end InitialConditionsAtTime

/-!

### B.2. Initial conditions from two positions at different times

Suppose `t₂` is a quarter of a period after `t₁`. The displacement at `t₂` equals the
velocity at `t₁` divided by the angular frequency. Thus the two positions give us both
the position and the velocity at `t₁`.

-/

/-- Initial conditions specified by the positions `xT₁` at time `t₁` and `xT₂` at time `t₂`. -/
@[ext] structure InitialConditionsFromTwoPositions where
  /-- The time at which the first position is specified. -/
  t₁ : Time
  /-- The position at time `t₁`. -/
  xT₁ : EuclideanSpace ℝ (Fin 1)
  /-- The time at which the second position is specified. -/
  t₂ : Time
  /-- The position at time `t₂`. -/
  xT₂ : EuclideanSpace ℝ (Fin 1)

namespace InitialConditionsFromTwoPositions

/-- Recover the state of the oscillator `S` at time zero from positions at times
`t₁` and `t₂`, provided `sin (S.ω * (t₂ - t₁)) ≠ 0`. -/
noncomputable def toInitialConditions (S : HarmonicOscillator)
    (IC : InitialConditionsFromTwoPositions) : InitialConditions where
  x₀ := (sin (S.ω * IC.t₂) / sin (S.ω * (IC.t₂ - IC.t₁))) • IC.xT₁
      - (sin (S.ω * IC.t₁) / sin (S.ω * (IC.t₂ - IC.t₁))) • IC.xT₂
  v₀ := (S.ω * cos (S.ω * IC.t₁) / sin (S.ω * (IC.t₂ - IC.t₁))) • IC.xT₂
      - (S.ω * cos (S.ω * IC.t₂) / sin (S.ω * (IC.t₂ - IC.t₁))) • IC.xT₁

end InitialConditionsFromTwoPositions

/-!

### B.3. Initial conditions from two velocities at different times

The velocity vanishes at both turning points. If the mass is at a turning point at `t₁`,
its velocity a quarter of a period later equals its displacement at `t₁` multiplied by
`-S.ω`, where `S.ω` is the angular frequency. The sign of this velocity tells us which
turning point the mass left.

-/

/-- Initial conditions specified by the velocities `vT₁` at time `t₁` and `vT₂` at time `t₂`. -/
@[ext] structure InitialConditionsFromTwoVelocities where
  /-- The time at which the first velocity is specified. -/
  t₁ : Time
  /-- The velocity at time `t₁`. -/
  vT₁ : EuclideanSpace ℝ (Fin 1)
  /-- The time at which the second velocity is specified. -/
  t₂ : Time
  /-- The velocity at time `t₂`. -/
  vT₂ : EuclideanSpace ℝ (Fin 1)

namespace InitialConditionsFromTwoVelocities

/-- Recover the state of the oscillator `S` at time zero from velocities at times
`t₁` and `t₂`, provided `sin (S.ω * (t₂ - t₁)) ≠ 0`. -/
noncomputable def toInitialConditions (S : HarmonicOscillator)
    (IC : InitialConditionsFromTwoVelocities) : InitialConditions where
  x₀ := (cos (S.ω * IC.t₂) / (S.ω * sin (S.ω * (IC.t₂ - IC.t₁)))) • IC.vT₁
      - (cos (S.ω * IC.t₁) / (S.ω * sin (S.ω * (IC.t₂ - IC.t₁)))) • IC.vT₂
  v₀ := (sin (S.ω * IC.t₂) / sin (S.ω * (IC.t₂ - IC.t₁))) • IC.vT₁
      - (sin (S.ω * IC.t₁) / sin (S.ω * (IC.t₂ - IC.t₁))) • IC.vT₂

end InitialConditionsFromTwoVelocities

/-!

## C. The zero initial conditions

A mass initially at rest at equilibrium stays there, as proved in
`InitialConditions.trajectory_zero` in `Basic.lean`.

-/

namespace InitialConditions

/-- The zero initial condition. -/
instance : Zero InitialConditions := ⟨0, 0⟩

/-- The zero initial condition has zero starting point. -/
@[simp]
lemma x₀_zero : x₀ 0 = 0 := rfl

/-- The zero initial condition has zero starting velocity. -/
@[simp]
lemma v₀_zero : v₀ 0 = 0 := rfl

end InitialConditions

end ClassicalMechanics.HarmonicOscillator
