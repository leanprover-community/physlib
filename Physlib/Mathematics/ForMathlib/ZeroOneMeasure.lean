/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Zero-one measures on countably separated spaces

A nonzero measure that only takes the values `0` and `1` is a Dirac measure as soon as countably
many measurable sets separate the points.

## i. Overview

Mathlib proves this for standard Borel spaces. Only countable separation is needed. A measurable
injection into the standard Borel space `ℕ → Bool` pushes the measure to a Dirac measure there. Its
point has a preimage of measure `1`, which is a single point.

## ii. Key results

- `MeasureTheory.IsZeroOneMeasure.exists_eq_dirac_of_countablySeparated` : on a countably separated
  space a nonzero zero-one measure is a Dirac measure.

## iii. Table of contents

- A. Zero-one measures are Dirac measures

## iv. References

* None.

-/

@[expose] public section

open MeasurableSpace Set

namespace MeasureTheory.IsZeroOneMeasure

variable {α : Type*} [MeasurableSpace α] [CountablySeparated α] {μ : Measure α} [IsZeroOneMeasure μ]
  [NeZero μ]

/-! ## A. Zero-one measures are Dirac measures -/

/-- On a countably separated space a nonzero zero-one measure is a Dirac measure. -/
lemma exists_eq_dirac_of_countablySeparated : ∃ x, μ = Measure.dirac x := by
  have := measurableSingletonClass_of_countablySeparated (α := α)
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
