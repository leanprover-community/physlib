/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Transitions.ChartFamily
public import PhyslibAlpha.Relativity.General.Metrics.Transitions.MetricState

/-!

# Chart phases

A chart phase is a chart family together with its metric state.

## i. Overview

The chart families and their metric parameters form a small transition graph. A phase is a chart
family together with its metric state. The state records the focal parameter and the mass,
charge and cosmological constant of the profile.

## ii. Key results

- `Metrics.Transitions.Phase` : a chart family together with its metric state.

## iii. Table of contents

- A. Chart phases

## iv. References

* None.
-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics

namespace Transitions

/-!

## A. Chart phases

The chart families and their metric parameters form a small transition graph. A phase is a chart
family together with its metric state. The state records the focal parameter and the mass,
charge and cosmological constant of the profile.

-/

/-- A chart phase is a chart family together with its metric state. -/
structure Phase where
  /-- The chart family of the phase. -/
  family : ChartFamily
  /-- The state parameters of the phase. -/
  state : MetricState

end Transitions

end Metrics

end GeneralRelativity
