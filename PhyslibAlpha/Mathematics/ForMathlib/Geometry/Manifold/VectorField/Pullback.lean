/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Minimal smoothness of manifolds over the reals or complexes

Over `ℝ` or `ℂ`, a `C^2` manifold has the minimal smoothness `minSmoothness 𝕜 2`.

## i. Overview

Mathlib's results on symmetric second derivatives and pullbacks of vector fields require
smoothness `minSmoothness 𝕜 2`, which equals `2` over `ℝ` or `ℂ`. Mathlib provides instances
from `minSmoothness 𝕜 n` down to `n`; `IsManifold.minSmoothness_of_isRCLikeNormedField` goes the
other way over `ℝ` or `ℂ`. It is a lemma rather than an instance, to avoid a cycle with those
instances, and is meant to be used as a local instance.

This file is upstreamed to Mathlib in leanprover-community/mathlib4#47988, and can be removed once
Physlib's Mathlib dependency includes it.

## ii. Key results

- `IsManifold.minSmoothness_of_isRCLikeNormedField` : over `ℝ` or `ℂ`, a `C^2` manifold is a
  `C^{minSmoothness 𝕜 2}` manifold.

## iii. Table of contents

- A. Minimal smoothness over the reals or complexes

## iv. References

* None.
-/

@[expose] public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-!
## A. Minimal smoothness over the reals or complexes
-/

/-- Over the reals or complexes the minimum smoothness for pullbacks is just `C^2`.
Use as a local instance when applying the pullback lemmas. -/
lemma IsManifold.minSmoothness_of_isRCLikeNormedField [IsRCLikeNormedField 𝕜]
    [IsManifold I 2 M] : IsManifold I (minSmoothness 𝕜 2) M := by
  simpa using (inferInstance : IsManifold I 2 M)
