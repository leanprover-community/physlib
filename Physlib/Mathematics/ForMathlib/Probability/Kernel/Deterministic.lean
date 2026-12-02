/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Probability.Kernel.Deterministic

/-!
# Deterministic Markov kernels

The deterministic Markov kernels into a standard Borel space are the measurable maps.

## i. Overview

A measurable map `f` gives the deterministic kernel which sends each point `y` to the Dirac
measure at `f y`. Different maps give different kernels and on a standard Borel space every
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

open MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X]

/-! ## A. Measurable maps -/

/-- The measurable maps into a standard Borel space are the deterministic Markov kernels. -/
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
      obtain ⟨f, hf, he⟩ := IsDeterministic.exists_eq_deterministic κ.1
      exact ⟨⟨f, hf⟩, Subtype.ext he.symm⟩

end ProbabilityTheory.Kernel
