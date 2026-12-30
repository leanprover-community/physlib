/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import Physlib.SpaceAndTime.Space.Module

/-!

# Smooth maps to space

A smoothly moving point of space which is displaced by a smooth vector still moves smoothly.

## i. Overview

`Space d` is an affine space and a manifold. This module shows that adding a displacement to a point
is compatible with smoothness.

## ii. Key results

- `Space.contMDiff_vadd` : The sum of a smooth displacement and a smooth map to space is smooth.

## iii. Table of contents

- A. Displacements of smooth maps

## iv. References

* None.

-/

@[expose] public section

open scoped Manifold ContDiff

namespace Space

variable {d : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-!

## A. Displacements of smooth maps

-/

/-- The displacement of a smooth map to space by a smooth vector is smooth. -/
lemma contMDiff_vadd {n : ℕ∞ω} {u : M → EuclideanSpace ℝ (Fin d)} {o : M → Space d}
    (hu : ContMDiff I (𝓡 d) n u) (ho : ContMDiff I (𝓡 d) n o) :
    ContMDiff I (𝓡 d) n (fun x => u x +ᵥ o x) := by
  intro x
  have hu' := contMDiffAt_iff.1 (hu x)
  have ho' := contMDiffAt_iff.1 (ho x)
  refine contMDiffAt_iff.2 ⟨hu'.1.vadd ho'.1, ?_⟩
  have h := hu'.2.add ho'.2
  simp only [mfld_simps] at h ⊢
  exact h

end Space
