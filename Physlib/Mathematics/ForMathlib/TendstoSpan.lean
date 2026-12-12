/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Topology.Algebra.Monoid.Defs

/-!
# Pointwise limits of linear maps on a span

Pointwise convergence of linear maps on a set extends to the linear span of the set.

## i. Overview

If linear maps `fᵢ` converge to `g` at every point of a set, they converge to `g` at every finite
linear combination of these points, since limits respect sums and scalar multiples.

## ii. Key results

- `LinearMap.tendsto_apply_of_mem_span` : pointwise convergence on a set extends to its span.

## iii. Table of contents

- A. Pointwise limits on a span

## iv. References

* None.

-/

@[expose] public section

open Filter Topology

/-! ## A. Pointwise limits on a span -/

/-- Pointwise convergence of linear maps on a set extends to its linear span. -/
lemma LinearMap.tendsto_apply_of_mem_span {𝕜 M ι : Type*} [Semiring 𝕜]
    [TopologicalSpace 𝕜] [ContinuousAdd 𝕜] [ContinuousMul 𝕜]
    [AddCommMonoid M] [Module 𝕜 M] {l : Filter ι} {f : ι → M →ₗ[𝕜] 𝕜}
    {g : M →ₗ[𝕜] 𝕜} {S : Set M} (h : ∀ x ∈ S, Tendsto (f · x) l (𝓝 (g x)))
    {x : M} (hx : x ∈ Submodule.span 𝕜 S) : Tendsto (f · x) l (𝓝 (g x)) := by
  refine Submodule.span_induction (p := fun y _ ↦ Tendsto (f · y) l (𝓝 (g y)))
    h ?_ ?_ ?_ hx
  · simp only [map_zero]
    exact tendsto_const_nhds
  · intro x y _ _ hx hy
    simpa only [map_add] using hx.add hy
  · intro c x _ hx
    simpa only [map_smul, smul_eq_mul] using hx.const_mul c
