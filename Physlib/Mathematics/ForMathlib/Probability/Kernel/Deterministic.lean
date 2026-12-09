/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Physlib.Mathematics.ForMathlib.CountablySeparated
public import Mathlib.Probability.Kernel.Deterministic

/-!
# Deterministic Markov kernels

The deterministic Markov kernels into a countably separated space are the measurable maps.

## i. Overview

A measurable map `f` gives the deterministic kernel which sends each point `y` to the Dirac
measure at `f y`. Different maps give different kernels and on a countably separated space every
deterministic Markov kernel arises in this way.

## ii. Key results

- `ProbabilityTheory.Kernel.deterministicEquiv` : the measurable maps are the deterministic
  Markov kernels.

## iii. Table of contents

- A. Measurable maps

## iv. References

* None.

-/

@[expose] public section

namespace ProbabilityTheory.Kernel

open MeasureTheory MeasurableSpace

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [CountablySeparated X]

/-! ## A. Measurable maps -/

/-- The measurable maps into a countably separated space are the deterministic Markov kernels. -/
noncomputable def deterministicEquiv :
    {f : Y → X // Measurable f} ≃ {κ : Kernel Y X // IsMarkovKernel κ ∧ IsDeterministic κ} :=
  .ofBijective (fun f ↦ ⟨deterministic f.1 f.2, inferInstance, inferInstance⟩) <| by
    constructor
    · intro f g h
      apply Subtype.ext
      funext y
      exact injective_dirac (DFunLike.congr_fun (congrArg Subtype.val h) y)
    · intro κ
      have := κ.2.1
      have := κ.2.2
      choose f hf using fun y ↦
        IsZeroOneMeasure.exists_eq_dirac_of_countablySeparated (μ := κ.1 y)
      have hm : Measurable f := by
        intro s hs
        convert (κ.1.measurable_coe hs) (measurableSet_singleton 1) using 1
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, hf, Measure.dirac_apply' _ hs,
          Set.indicator_eq_one_iff_mem]
      refine ⟨⟨f, hm⟩, Subtype.ext ?_⟩
      ext y : 1
      exact (hf y).symm

end ProbabilityTheory.Kernel
