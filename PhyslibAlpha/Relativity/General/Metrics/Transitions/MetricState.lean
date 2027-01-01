/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.WithBot

/-!

# Metric states of the chart layer

The focal and profile parameters of a metric state.

## i. Overview

A metric state records the focal parameter together with the mass, charge and cosmological
constant of the profile. The focal parameter takes the boundary value `0` for the spherical
chart and `∞` for the paraboloidal chart.

## ii. Key results

- `Metrics.Transitions.MetricState` : the focal and profile parameters of a metric state.

## iii. Table of contents

- A. Metric states

## iv. References

* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
  [ref: morse_feshbach_1953]
* R. M. Wald, *General Relativity* (1984), Ch. 6 (Sec. 6.1).
  [ref: wald_1984_general_relativity]
-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics

namespace Transitions

/-!

## A. Metric states

A metric state records the focal parameter together with the mass, charge and cosmological
constant of the profile. The focal parameter takes the boundary value `0` for the spherical
chart and `∞` for the paraboloidal chart.

-/

/-- The focal and profile parameters of a metric state. The focal parameter is `0` for the
spherical phase and `∞` for the paraboloidal phase. The mass, charge and cosmological constant are
the profile parameters. -/
structure MetricState where
  /-- The focal parameter of the chart, zero for spherical and `∞` for paraboloidal. -/
  focalParameter : WithTop ℝ
  /-- The mass parameter of the profile. -/
  mass : ℝ
  /-- The charge parameter of the profile. -/
  charge : ℝ
  /-- The cosmological constant of the profile. -/
  cosmologicalConstant : ℝ

end Transitions

end Metrics

end GeneralRelativity
