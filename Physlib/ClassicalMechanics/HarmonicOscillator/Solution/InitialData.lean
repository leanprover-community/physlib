/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nathaneal Sajan, Joseph Tooby-Smith, Lode Vermeulen
-/
module

public import Physlib.ClassicalMechanics.HarmonicOscillator.Basic
/-!

# Initial conditions for the harmonic oscillator

We recover the position and velocity at time zero from measurements of the oscillator.

## i. Overview

A mass on a spring can pass through equilibrium in either direction. Measuring both its
position and its velocity at one instant determines the motion. If we can measure only
position or only velocity, the timing of a second measurement matters.

## ii. Key results

- `InitialConditionsAtTime.toInitialConditions` uses position and velocity at one time.
- `InitialConditionsFromTwoPositions.toInitialConditions` uses two position measurements.
- `InitialConditionsFromTwoVelocities.toInitialConditions` uses two velocity measurements.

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

We measure position from equilibrium. The choice of time zero is independent of when
the measurements are made.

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
repeat. Two measurements of the same quantity determine the motion precisely when the
time between them is not an integer multiple of half a period.

For an oscillator `S` with angular frequency `S.ω` and measurement times `t₁` and `t₂`, this
condition is `sin (S.ω * (t₂ - t₁)) ≠ 0`. Both conversions are defined for all time pairs.
Under this condition, `Consistency.lean` proves that the resulting trajectory reproduces
both measurements. `AmplitudePhase.lean` describes the motion by its amplitude and phase.

### B.1. Initial conditions at arbitrary time

A sensor starts recording at time `t₀` while the mass is already oscillating.
Evolving the measured position and velocity by `-t₀` gives the state at time zero.

-/

/-- The position and velocity of the oscillator at a common measurement time `t₀`. -/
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

Take two snapshots a quarter of a period apart. The position in the second snapshot
equals the velocity at the first snapshot divided by the angular frequency.

-/

/-- Initial conditions for the harmonic oscillator specified by two positions
  `xT₁` and `xT₂` measured at two times `t₁` and `t₂` respectively. -/
@[ext] structure InitialConditionsFromTwoPositions where
  /-- The first measurement time. -/
  t₁ : Time
  /-- The position at time `t₁`. -/
  xT₁ : EuclideanSpace ℝ (Fin 1)
  /-- The second measurement time. -/
  t₂ : Time
  /-- The position at time `t₂`. -/
  xT₂ : EuclideanSpace ℝ (Fin 1)

namespace InitialConditionsFromTwoPositions

/-- Recover the state of the oscillator `S` at time zero from positions measured at times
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

The velocity vanishes at both turning points. A quarter of a period later, the velocity
is the displacement at the turning point multiplied by `-S.ω`, where `S.ω` is the angular
frequency. The sign of the second velocity measurement tells us which turning point
the mass left.

-/

/-- Initial conditions for the harmonic oscillator specified by two velocities
  `vT₁` and `vT₂` measured at two times `t₁` and `t₂` respectively. -/
@[ext] structure InitialConditionsFromTwoVelocities where
  /-- The first measurement time. -/
  t₁ : Time
  /-- The velocity at time `t₁`. -/
  vT₁ : EuclideanSpace ℝ (Fin 1)
  /-- The second measurement time. -/
  t₂ : Time
  /-- The velocity at time `t₂`. -/
  vT₂ : EuclideanSpace ℝ (Fin 1)

namespace InitialConditionsFromTwoVelocities

/-- Recover the state of the oscillator `S` at time zero from velocities measured at times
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
