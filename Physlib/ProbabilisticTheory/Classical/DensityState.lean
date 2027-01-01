/-
Copyright (c) 2027 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.ProbabilisticTheory.Classical.Koopman

/-!
# Classical states with a density

The states of a classical system that are described by a probability density.

## i. Overview

The distribution of a classical system in space or phase space is usually given by a probability
density. Such a system is never at an exact position with positive probability. The density refers
to a reference measure `ν` such as the volume. A change of configuration that preserves `ν` turns
a state with a density into another one.

## ii. Key results

- `ProbabilisticTheory.Classical.densityStates` : the states with a density with respect to a
  measure.
- `ProbabilisticTheory.Classical.mapsTo_comap_koopman_densityStates` : a change of configuration
  that preserves the measure preserves the states with a density.

## iii. Table of contents

- A. States with a density
- B. Changes of configuration

## iv. References

* None.

-/

@[expose] public section

open MeasureTheory

namespace ProbabilisticTheory.Classical

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-! ## A. States with a density -/

/-- The states whose probability distribution has a density with respect to the measure `ν`. -/
def densityStates (ν : Measure X) : Set (State (measurable X)) :=
  {ω | ∃ (μ : Measure X) (_ : IsProbabilityMeasure μ), μ ≪ ν ∧ ofDistribution μ = ω}

/-- A state with a density is normal. -/
lemma isNormal_of_mem_densityStates {ν : Measure X} {ω : State (measurable X)}
    (hω : ω ∈ densityStates ν) : ω.IsNormal := by
  obtain ⟨μ, _, _, rfl⟩ := hω
  exact isNormal_ofDistribution μ

/-! ## B. Changes of configuration -/

/-- A change of configuration that preserves the measure preserves the states with a density. -/
lemma mapsTo_comap_koopman_densityStates {φ : Y → X} {ν : Measure X} {ν' : Measure Y}
    (hφ : MeasurePreserving φ ν' ν) :
    Set.MapsTo (State.comap · (koopman φ hφ.measurable)) (densityStates ν') (densityStates ν) := by
  rintro _ ⟨μ, _, hμ, rfl⟩
  have := (Measure.isProbabilityMeasure_map_iff hφ.measurable.aemeasurable).mpr ‹_›
  exact ⟨μ.map φ, this, (hμ.map hφ.measurable).trans hφ.map_eq.absolutelyContinuous,
    (comap_koopman_ofDistribution φ hφ.measurable μ).symm⟩

end ProbabilisticTheory.Classical
