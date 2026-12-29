/-
Copyright (c) 2026 Andrea Palessandro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Palessandro
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Normed group structure on a normable Hausdorff space

A normable Hausdorff space carries a `NormedAddCommGroup` structure inducing its topology.

## i. Overview

Mathlib provides `IsNormableSpace.toSeminormedAddCommGroup` and `IsNormableSpace.toNormedSpace`
for a normable topological vector space. When the space is moreover Hausdorff the seminorm is a
norm, giving a `NormedAddCommGroup` whose topology is definitionally the existing one.

This file is upstreamed to Mathlib in leanprover-community/mathlib4#47987, and can be removed once
Physlib's Mathlib dependency includes it.

## ii. Key results

- `IsNormableSpace.toNormedAddCommGroup` : the normed group structure of a normable Hausdorff
  space.

## iii. Table of contents

- A. Normed group structure

## iv. References

* None.
-/

@[expose] public section

/-!
## A. Normed group structure
-/

/-- Endow a normable Hausdorff space with a `NormedAddCommGroup` structure whose topology is
definitionally equal to the existing topology. -/
noncomputable abbrev IsNormableSpace.toNormedAddCommGroup (𝕜 F : Type*) [NormedField 𝕜]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsNormableSpace 𝕜 F] [T2Space F] :
    NormedAddCommGroup F :=
  letI : SeminormedAddCommGroup F := IsNormableSpace.toSeminormedAddCommGroup 𝕜 F
  NormedAddCommGroup.ofSeparation fun x hx =>
    Inseparable.eq (Metric.inseparable_iff.2 (by rwa [dist_zero_right]))
