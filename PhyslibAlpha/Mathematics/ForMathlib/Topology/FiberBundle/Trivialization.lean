/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Topology.FiberBundle.Basic

/-!

# Preferred trivializations near a point of the total space

Points of the total space near `v₀` lie over the base set of the trivialization at `v₀.proj`.

## i. Overview

Near a point `v₀` of the total space of a fibre bundle every point lies over the base set of the
preferred trivialization at the base point `v₀.proj`. Every such point can therefore be read in
that one trivialization.

## ii. Key results

- `Bundle.TotalSpace.eventually_proj_mem_baseSet_trivializationAt` : near `v₀` every point lies
  over the base set of the trivialization at `v₀.proj`.

## iii. Table of contents

- A. Preferred trivializations near a point of the total space

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Topology.FiberBundle.Trivialization`.

-/

/-! ## A. Preferred trivializations near a point of the total space -/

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
