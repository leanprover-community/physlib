/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!

# Local frames of a vector bundle

The duality of a local frame with its coefficient functionals and sections with constant
coordinates in a trivialization.

## i. Overview

A local frame is a basis of every fibre of a vector bundle that varies smoothly with the point,
such as the coordinate basis `∂ᵢ` of a chart. A trivialization `e` of a bundle `V` and a basis
`b` of the model fibre give the local frame `e.localFrame b` over `e.baseSet`. The coefficient
functionals `e.localFrameCoeff I b` give the components of a vector in this frame. The frame and
its coefficient functionals are dual. The `i`-th functional takes the value `1` on the `i`-th
frame vector and `0` on the others.

The trivialization reads each frame vector as the corresponding basis vector of the model fibre.
A section whose coordinates in the trivialization are constant is as smooth as the bundle on the
base set.

## ii. Key results

- `Manifold.localFrameCoeff_localFrame` : a local frame is dual to its coefficient functionals.
- `Manifold.mvfderiv_localFrameCoeff_apply` : the derivative of a frame coefficient of a section,
  computed from a function that agrees with it near the point.
- `Manifold.continuousLinearMapAt_localFrame` : a trivialization reads a frame vector as the
  corresponding basis vector.
- `Manifold.contMDiffOn_symm_baseSet` : a section with constant coordinates in a trivialization
  is `C^n` on its base set.

## iii. Table of contents

- A. Local frames and their coefficients
- B. Local frames read in a trivialization

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Geometry.Manifold.VectorBundle.LocalFrame`.

-/

/-! ## A. Local frames and their coefficients -/

public section

open Bundle Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {x : M} {ι : Type*} (b : Basis ι 𝕜 F)
  {e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)} [MemTrivializationAtlas e]

section

variable [ContMDiffVectorBundle 1 F V I]

/-- A local frame is dual to its own coefficient functionals. -/

theorem localFrameCoeff_localFrame [DecidableEq ι] (hx : x ∈ e.baseSet) (i j : ι) :
    e.localFrameCoeff I b i x (e.localFrame b j x) = if i = j then 1 else 0 := by
  rw [e.localFrameCoeff_apply_of_mem_baseSet b hx, e.localFrame_apply_of_mem_baseSet b hx,
    Basis.repr_self, Finsupp.single_apply]
  simp [eq_comm]

/-- If the coefficient of a section in the frame of `e` agrees near `x` with a scalar map `g` that
has derivative `A` at `x`, then the derivative of the coefficient at `x` is `A`. -/

theorem mvfderiv_localFrameCoeff_apply {σ : Π x : M, V x} {g : M → 𝕜}
    {A : TangentSpace I x →L[𝕜] 𝕜} (hg : HasMFDerivAt I 𝓘(𝕜, 𝕜) g x A) (i : ι)
    (hcoeff : (fun z ↦ e.localFrameCoeff I b i z (σ z)) =ᶠ[𝓝 x] g) (v : TangentSpace I x) :
    mvfderiv I (LinearMap.piApply (e.localFrameCoeff I b i) σ) x v = A v := by
  have h := (hg.congr_of_eventuallyEq hcoeff).mfderiv
  rw [mvfderiv_apply_eq_mfderiv_apply, LinearMap.piApply_apply, h]
  -- `tangentSpaceCast` and `fromTangentSpace` are the identity of the model space `𝕜`, so the
  -- two sides are definitionally equal.
  rfl

end

/-! ## B. Local frames read in a trivialization -/

/-- The continuous inverse of a trivialization transports a model-fibre basis vector to the
corresponding local-frame vector. -/

theorem symmL_basis_eq_localFrame (hx : x ∈ e.baseSet) (i : ι) :
    e.symmL 𝕜 x (b i) = e.localFrame b i x := by
  rw [e.symmL_apply hx]
  simp [Bundle.Trivialization.localFrame_apply_of_mem_baseSet,
    Bundle.Trivialization.basisAt, hx]

/-- A trivialization reads a vector of its local frame as the corresponding model-fibre basis
vector. -/

theorem continuousLinearMapAt_localFrame (hx : x ∈ e.baseSet) (i : ι) :
    e.continuousLinearMapAt 𝕜 x (e.localFrame b i x) = b i := by
  rw [← symmL_basis_eq_localFrame b hx i, e.continuousLinearMapAt_symmL hx]

/-- The section with constant coordinates `v` in a trivialization `e` is `C^n` on the base set of
`e`. -/

theorem contMDiffOn_symm_baseSet {n : ℕ∞ω} [ContMDiffVectorBundle n F V I] (v : F) :
    CMDiff[e.baseSet] n (T% (fun y ↦ e.symm y v)) :=
  e.contMDiffOn_section_baseSet_iff.2 <| (contMDiffOn_const (c := v)).congr fun y hy ↦ by
    simp only [e.apply_mk_symm hy]

section Hom

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ x, AddCommGroup (V' x)] [∀ x, Module 𝕜 (V' x)] [∀ x, TopologicalSpace (V' x)]
  [FiberBundle F' V'] [VectorBundle 𝕜 F' V']
  {e' : Trivialization F' (TotalSpace.proj : TotalSpace F' V' → M)} [MemTrivializationAtlas e']
  {n : ℕ∞ω}

variable [∀ x, IsTopologicalAddGroup (V' x)] [∀ x, ContinuousSMul 𝕜 (V' x)]
  [ContMDiffVectorBundle n F V I] [ContMDiffVectorBundle n F' V' I]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners 𝕜 EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

end Hom

end Manifold

namespace Bundle.Trivialization

section LineBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {B : Type*} [TopologicalSpace B]
  {L : B → Type*} [TopologicalSpace (TotalSpace 𝕜 L)] [∀ x, TopologicalSpace (L x)]
  [∀ x, AddCommMonoid (L x)] [∀ x, Module 𝕜 (L x)] [FiberBundle 𝕜 L]
  (e : Trivialization 𝕜 (π 𝕜 L)) [e.IsLinear 𝕜] {x : B}

end LineBundle

end Bundle.Trivialization
