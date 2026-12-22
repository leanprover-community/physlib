/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

/-!
# Countably separated measurable spaces

In a countably separated space countably many measurable sets tell all points apart.

## i. Overview

Points of a countably separated space are measurable. A nonzero measure that only takes the values
`0` and `1` is then a Dirac measure. Mathlib proves the second statement only for standard Borel
spaces. Every standard Borel space is countably separated, so the statement here is more general.

## ii. Key results

- `MeasurableSpace.instMeasurableSingletonClassOfCountablySeparated` : points of a countably
  separated space are measurable.
- `MeasureTheory.IsZeroOneMeasure.exists_eq_dirac_of_countablySeparated` : on a countably separated
  space a nonzero zero-one measure is a Dirac measure.

## iii. Table of contents

- A. Measurable points
- B. Zero-one measures are Dirac measures

## iv. References

* None.

-/

@[expose] public section

open MeasurableSpace Set

variable {α : Type*} [MeasurableSpace α] [CountablySeparated α]

/-! ## A. Measurable points -/

/-- Points of a countably separated space are measurable. -/
-- Prefer direct instances such as the one for standard Borel spaces.
instance (priority := 50) MeasurableSpace.instMeasurableSingletonClassOfCountablySeparated :
    MeasurableSingletonClass α :=
  measurableSingletonClass_of_countablySeparated

/-! ## B. Zero-one measures are Dirac measures -/

namespace MeasureTheory.IsZeroOneMeasure

variable {μ : Measure α} [IsZeroOneMeasure μ] [NeZero μ]

/-- On a countably separated space a nonzero zero-one measure is a Dirac measure. -/
lemma exists_eq_dirac_of_countablySeparated : ∃ x, μ = Measure.dirac x := by
  obtain ⟨f, hf, hinj⟩ := measurable_injection_nat_bool_of_countablySeparated α
  have : IsZeroOneMeasure (μ.map f) := ⟨fun s hs ↦ Measure.map_apply hf hs ▸ μ.zero_one _⟩
  have : NeZero (μ.map f) := ⟨by simpa [Measure.map_eq_zero_iff hf.aemeasurable] using NeZero.ne μ⟩
  obtain ⟨y, hy⟩ := exists_eq_dirac (μ := μ.map f)
  have h1 : μ (f ⁻¹' {y}) = 1 := by
    rw [← Measure.map_apply hf (measurableSet_singleton y), hy]
    simp
  obtain ⟨x, rfl⟩ := nonempty_of_measure_ne_zero (h1 ▸ one_ne_zero)
  rw [← image_singleton, hinj.preimage_image] at h1
  have : IsProbabilityMeasure μ :=
    ⟨by simpa [Measure.map_apply hf .univ] using congrArg (· univ) hy⟩
  have hae : ∀ᵐ z ∂μ, z ∈ ({x} : Set α) :=
    (prob_compl_eq_zero_iff (measurableSet_singleton x)).mpr h1
  use x
  rw [← Measure.restrict_eq_self_of_ae_mem hae, Measure.restrict_singleton, h1, one_smul]

end MeasureTheory.IsZeroOneMeasure
