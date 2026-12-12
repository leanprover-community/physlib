/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Topology.FiberBundle.Basic

/-!

# Preferred trivializations and disjoint unions of trivializations

## i. Overview

Near a point `v₀` of the total space of a fibre bundle, every point lies over the base set of the
preferred trivialization at the base point `v₀.proj`, so it can be read in that trivialization.
A compact subset of the total space lies over finitely many preferred trivializing base sets.
An arbitrary family of trivializations over pairwise disjoint open base sets glues to one
trivialization over their union, with the same forward and inverse maps on each constituent.
The coordinate change between two trivializations is jointly continuous in the base point and the
fibre coordinate over the overlap of their base sets, which makes the transition functions of a
fibre bundle continuous.
A map is continuous as soon as every point of the base lies in the base set of a trivialization,
and the trivializations at the points of the base of a fibre bundle make its projection such a
locally trivial map.
Finally, the inverse of a trivialization undoes a coordinate change into it, and over a point
of its base set a trivialization is an equivalence between the fibre and the model fibre.
When the model fibre is a point, so is every fibre, and a projection with a chosen point in each
fibre is a bijection onto the base.

## ii. Key results

TODO

## iii. Table of contents

- A. Preferred trivializations and disjoint unions of trivializations

## iv. References

- Adapted from the Tau Ceti library (`TauCeti.Topology.FiberBundle.Trivialization`).

-/

public section

open Bundle Filter Set
open scoped Topology

namespace Bundle.TotalSpace

variable {B F : Type*} {E : B → Type*} [TopologicalSpace B] [TopologicalSpace F]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]

/-- Near a point `v₀` of the total space, every point lies over the base set of the
trivialization at `v₀.proj`. -/
theorem eventually_proj_mem_baseSet_trivializationAt (v₀ : TotalSpace F E) :
    ∀ᶠ v in 𝓝 v₀, v.proj ∈ (trivializationAt F E v₀.proj).baseSet :=
  (FiberBundle.continuous_proj F E).continuousAt.preimage_mem_nhds
    ((trivializationAt F E v₀.proj).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' v₀.proj))

end Bundle.TotalSpace

