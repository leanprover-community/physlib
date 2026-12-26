/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

/-!

# Chart families

The five static diagonal chart families used by the metric transitions.

## i. Overview

The metric transitions connect five static diagonal charts: the spherical, spheroidal,
paraboloidal, hyperboloidal and toroidal charts. `ChartFamily` lists these five charts as one
inductive type.

## ii. Key results

- `Metrics.Transitions.ChartFamily` : the five chart families used by the metric transitions.

## iii. Table of contents

- A. Chart families

## iv. References

* None.
-/

@[expose] public section

namespace GeneralRelativity

namespace Metrics

namespace Transitions

/-!

## A. Chart families

The metric transitions connect five static diagonal charts: the spherical, spheroidal,
paraboloidal, hyperboloidal and toroidal charts. `ChartFamily` lists these five charts as one
inductive type.

-/

/-- The static diagonal chart families used by the metric transitions. -/
inductive ChartFamily where
  | spherical
  | spheroidal
  | paraboloidal
  | hyperboloidal
  | toroidal

end Transitions

end Metrics

end GeneralRelativity
