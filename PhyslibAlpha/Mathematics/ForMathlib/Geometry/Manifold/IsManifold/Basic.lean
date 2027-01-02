/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Normability of tangent spaces

Tangent spaces of a manifold are normable topological vector spaces.

## i. Overview

Mathlib derives `IsNormableSpace 𝕜` for `TangentSpace I x`, but the derived instance is stated
with the `Module 𝕜 E` instance of the model space rather than the one on `TangentSpace I x`, so
instance search never applies it. `TangentSpace.instIsNormableSpace` is a usable replacement,
transported along `tangentSpaceCastModel`.

This file is upstreamed to Mathlib in leanprover-community/mathlib4#47986, and can be removed once
Physlib's Mathlib dependency includes it.

## ii. Key results

- `TangentSpace.instIsNormableSpace` : tangent spaces are normable.

## iii. Table of contents

- A. Normability of tangent spaces

## iv. References

* None.
-/

@[expose] public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-!
## A. Normability of tangent spaces
-/

/-- `TangentSpace I x` is normable over `𝕜` (with its canonical `Module 𝕜` instance). -/
instance TangentSpace.instIsNormableSpace (x : M) : IsNormableSpace 𝕜 (TangentSpace I x) :=
  (tangentSpaceCastModel I x).isNormableSpace
