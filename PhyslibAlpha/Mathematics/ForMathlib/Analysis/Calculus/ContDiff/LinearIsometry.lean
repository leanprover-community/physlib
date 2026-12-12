/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!

# Smoothness through a closed linear isometric inclusion

Smoothness of a map can be checked after composing with a linear isometry with closed range.

## i. Overview

For finite orders and `∞`, a map is smooth exactly when its composite with a linear isometry with
closed range is smooth. Derivatives remain in the closed range and hence lift, with their norms
and continuity preserved. This gives the smooth pullback of alternating maps needed for coordinate
changes of differential forms without a restriction on the characteristic. The analytic order `ω`
is not covered.

## ii. Key results

- `LinearIsometry.comp_contDiff_iff` : a closed linear isometric inclusion reflects smoothness.

## iii. Table of contents

- A. Smoothness through a closed linear isometric inclusion

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Analysis.Calculus.ContDiff.LinearIsometry`.

-/

/-! ## A. Smoothness through a closed linear isometric inclusion -/

public section

open Filter Set
open scoped Topology ContDiff
noncomputable section
variable {𝕜 D E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- For finite orders and `∞`, a closed linear isometric inclusion reflects smoothness.
No completeness assumption is needed. -/
theorem LinearIsometry.comp_contDiff_iff (i : E →ₗᵢ[𝕜] F)
    (hi : IsClosed (range i)) {f : D → E} {n : ℕ∞} :
    ContDiff 𝕜 n (i ∘ f) ↔ ContDiff 𝕜 n f := by
  constructor
  · rintro ⟨q, hq⟩
    -- Closedness keeps all Taylor derivatives in the range; the lifting lemma
    -- reconstructs a Taylor derivative series for f.
    apply i.exists_hasFTaylorSeriesUpTo_of_comp hq
    intro m hm x v
    exact hq.apply_mem_of_range_subset (S := i.toLinearMap.range) hi
      (by rintro _ ⟨y, rfl⟩; exact ⟨f y, rfl⟩) m hm x v
  · intro h
    exact i.contDiff.comp h
