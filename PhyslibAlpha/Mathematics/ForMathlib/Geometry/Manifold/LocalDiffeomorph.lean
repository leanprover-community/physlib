/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Ray
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.InverseFunctionTheorem
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.NormedSpace
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Pi
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.LocalInvariantProperties
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Topology.Sets.Opens

/-!

# LocalDiffeomorph

## i. Overview

Mathlib's `OpenPartialHomeomorph.restrOpen` shrinks the source of an open partial homeomorphism
to its intersection with an open set. This file provides the same operation for Mathlib's
`PartialDiffeomorph`: the restriction is still `C^n` in both directions, because both of its
domains are subsets of the original ones. It is used to make charts small, for example to make
finitely many charts centred at distinct points pairwise disjoint.

Mathlib knows that a `C^n` local diffeomorphism has invertible differentials
(`IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv`) and lists the converse as a TODO in
`Mathlib/Geometry/Manifold/LocalDiffeomorph.lean`. This file proves that converse at interior
points of Banach manifolds: a map which is `C^n` on an open set, with `1 ≤ n`, and whose `mfderiv`
at a point of that set is a continuous linear equivalence, is a `C^n` local diffeomorphism there.

## ii. Key results

TODO

## iii. Table of contents

- A. Partial diffeomorphisms and open subsets
- B. The inverse function theorem for manifolds

## iv. References

- Adapted from the Tau Ceti library (`TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset`, `TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic`).

-/

/-! ## A. Partial diffeomorphisms and open subsets -/

public section

open Set
open scoped Manifold

namespace PartialDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G} {n : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  (Φ : PartialDiffeomorph I J M N n) {s : Set M}

/-- The restriction of a partial diffeomorphism to an open set `s`: its source is
`Φ.source ∩ s`, and its target is the image of that set. -/

def restrOpen (s : Set M) (hs : IsOpen s) : PartialDiffeomorph I J M N n where
  toPartialEquiv := (Φ.toOpenPartialHomeomorph.restrOpen s hs).toPartialEquiv
  open_source := (Φ.toOpenPartialHomeomorph.restrOpen s hs).open_source
  open_target := (Φ.toOpenPartialHomeomorph.restrOpen s hs).open_target
  contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono inter_subset_left
  contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left

/-- The source of the restriction to `s` is `Φ.source ∩ s`. -/

@[simp]

theorem restrOpen_source (hs : IsOpen s) : (Φ.restrOpen s hs).source = Φ.source ∩ s :=
  (rfl)

/-- The restriction has the same forward map. -/

@[simp]

theorem coe_restrOpen (hs : IsOpen s) : ⇑(Φ.restrOpen s hs) = Φ :=
  (rfl)

end PartialDiffeomorph

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {n : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Subtype

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens N}

end Subtype

end Diffeomorph

namespace PartialDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) (n : WithTop ℕ∞)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable {I n}

end PartialDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {n : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace PartialDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G} {n : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

variable {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens N}
  (Ψ : PartialDiffeomorph I J U V n) (hU : Nonempty U) (hV : Nonempty V)

end PartialDiffeomorph

end

/-! ## B. The inverse function theorem for manifolds -/

public section

noncomputable section

open Set
open scoped Manifold Topology

namespace OpenPartialHomeomorph

open Manifold
open scoped ContDiff

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  (e : OpenPartialHomeomorph M H) (he : e ∈ IsManifold.maximalAtlas I n M)

end OpenPartialHomeomorph

section General

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The diffeomorphism associated to a bijective local diffeomorphism has the given forward map.
This computation rule lets callers use the constructor without unfolding its choice of inverse. -/

@[simp]

theorem _root_.IsLocalDiffeomorph.coe_diffeomorphOfBijective
    {I : ModelWithCorners 𝕂 E H} {J : ModelWithCorners 𝕂 F G} {n : WithTop ℕ∞}
    {f : M → N} (hf : IsLocalDiffeomorph I J n f) (hf' : Function.Bijective f) :
    ⇑(hf.diffeomorphOfBijective hf') = f := by
  rfl

section Charts

variable (I : ModelWithCorners 𝕂 E H) (n : WithTop ℕ∞) [IsManifold I n M]

/-- The extended chart at `x`, restricted to the interior of its target and regarded as a partial
diffeomorphism from `M` to the model space `E`. -/

def extChartPartialDiffeomorph (x : M) : PartialDiffeomorph I 𝓘(𝕂, E) M E n := by
  let chart := extChartAt I x
  let V := interior chart.target
  have hsource : IsOpen (chart.source ∩ chart ⁻¹' V) := by
    simpa only [chart, V] using
      isOpen_extChartAt_preimage' (I := I) x isOpen_interior
  let himage := PartialEquiv.IsImage.of_preimage_eq
    (e := chart) (s := chart ⁻¹' V) (t := V) rfl
  let ce := himage.restr
  have htarget : ce.target = V := by
    -- `ce` is exactly the restriction supplied by `himage`; expose it to use the named target
    -- equation instead of unfolding the `PartialEquiv` constructor.
    change himage.restr.target = V
    rw [PartialEquiv.IsImage.restr_target]
    exact inter_eq_right.2 interior_subset
  exact {
    toPartialEquiv := ce
    open_source := hsource
    open_target := htarget ▸ isOpen_interior
    contMDiffOn_toFun := by
      apply (contMDiffOn_extChartAt (I := I) (n := n) (x := x)).mono
      intro y hy
      simpa only [chart, extChartAt_source] using hy.1
    contMDiffOn_invFun :=
      (contMDiffOn_extChartAt_symm (I := I) x).mono fun _ hy => interior_subset hy.2
  }

private theorem extChartPartialDiffeomorph_toPartialEquiv (x : M) :
    (extChartPartialDiffeomorph I n x).toPartialEquiv =
      (PartialEquiv.IsImage.of_preimage_eq
        (e := extChartAt I x)
        (s := (extChartAt I x) ⁻¹' interior (extChartAt I x).target)
        (t := interior (extChartAt I x).target) rfl).restr := (rfl)

/-- The source of the restricted extended chart consists of points in the original chart source
whose chart coordinates lie in the interior of the chart target. -/

theorem extChartPartialDiffeomorph_source (x : M) :
    (extChartPartialDiffeomorph I n x).source =
      (extChartAt I x).source ∩
        (extChartAt I x) ⁻¹' interior (extChartAt I x).target := by
  rw [extChartPartialDiffeomorph_toPartialEquiv,
    PartialEquiv.IsImage.restr_source]

/-- The target of the restricted extended chart is the interior of the original chart target. -/

@[simp]

theorem extChartPartialDiffeomorph_target (x : M) :
    (extChartPartialDiffeomorph I n x).target = interior (extChartAt I x).target := by
  rw [extChartPartialDiffeomorph_toPartialEquiv,
    PartialEquiv.IsImage.restr_target,
    inter_eq_right.2 interior_subset]

/-- The forward function of the restricted extended chart agrees with the original extended
chart. -/

@[simp]

theorem coe_extChartPartialDiffeomorph (x : M) :
    ⇑(extChartPartialDiffeomorph I n x) = extChartAt I x := by
  rw [extChartPartialDiffeomorph_toPartialEquiv,
    PartialEquiv.IsImage.restr_apply]

/-- The inverse of the restricted extended chart agrees pointwise with the inverse extended
chart. -/

@[simp]

theorem extChartPartialDiffeomorph_symm_apply (x : M) (y : E) :
    (extChartPartialDiffeomorph I n x).toPartialEquiv.symm y = (extChartAt I x).symm y := by
  rw [extChartPartialDiffeomorph_toPartialEquiv,
    PartialEquiv.IsImage.restr_symm_apply]

end Charts

section ChartLift

variable {I : ModelWithCorners 𝕂 E H}

end ChartLift

/-- An open partial homeomorphism between model spaces which is `C^n` in both directions is a
partial diffeomorphism. -/

def PartialDiffeomorph.ofOpenPartialHomeomorph {n : WithTop ℕ∞} (Θ : OpenPartialHomeomorph E F)
    (hΘ : ContDiffOn 𝕂 n Θ Θ.source) (hΘsymm : ContDiffOn 𝕂 n Θ.symm Θ.target) :
    PartialDiffeomorph 𝓘(𝕂, E) 𝓘(𝕂, F) E F n where
  toPartialEquiv := Θ.toPartialEquiv
  open_source := Θ.open_source
  open_target := Θ.open_target
  contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.2 hΘ
  contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.2 hΘsymm

/-- The partial equivalence underlying `PartialDiffeomorph.ofOpenPartialHomeomorph Θ hΘ hΘsymm` is
that of `Θ`. -/

@[simp]

theorem PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv {n : WithTop ℕ∞}
    (Θ : OpenPartialHomeomorph E F) (hΘ : ContDiffOn 𝕂 n Θ Θ.source)
    (hΘsymm : ContDiffOn 𝕂 n Θ.symm Θ.target) :
    (PartialDiffeomorph.ofOpenPartialHomeomorph Θ hΘ hΘsymm).toPartialEquiv =
      Θ.toPartialEquiv := (rfl)

section EqOn

variable {I : ModelWithCorners 𝕂 E H} {J : ModelWithCorners 𝕂 F G} {n : WithTop ℕ∞}

/-- A map agreeing with a partial diffeomorphism on its source is a `C^n` local diffeomorphism at
every point of that source. -/

theorem isLocalDiffeomorphAt_of_eqOn {Φ : PartialDiffeomorph I J M N n} {f : M → N} {x : M}
    (hx : x ∈ Φ.source) (hf : EqOn f Φ Φ.source) : IsLocalDiffeomorphAt I J n f x :=
  ⟨Φ, hx, hf⟩

/-- **Cancelling a local diffeomorphism on the right.** If `e` is a `C^n` local diffeomorphism at
`x` and `f ∘ e` is a `C^n` local diffeomorphism at `x`, then `f` is a `C^n` local diffeomorphism at
`e x`: near `e x` it is `f ∘ e` composed with a local inverse of `e`. -/

theorem _root_.IsLocalDiffeomorphAt.of_comp_right {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace 𝕂 F'] {G' : Type*} [TopologicalSpace G'] {K : ModelWithCorners 𝕂 F' G'}
    {P : Type*} [TopologicalSpace P] [ChartedSpace G' P] {e : M → N} {f : N → P} {x : M}
    (hfe : IsLocalDiffeomorphAt I K n (f ∘ e) x) (he : IsLocalDiffeomorphAt I J n e x) :
    IsLocalDiffeomorphAt J K n f (e x) := by
  obtain ⟨Ψ, hxΨ, hfeΨ⟩ := hfe
  have hx : he.localInverse (e x) = x := he.localInverse_left_inv he.localInverse_mem_target
  refine ⟨he.localInverse.trans Ψ, by simp [he.localInverse_mem_source, hx, hxΨ], fun y hy ↦ ?_⟩
  simpa [he.localInverse_right_inv hy.1] using hfeΨ hy.2

/-- **Cancelling a local diffeomorphism on the left.** If `f` is a `C^n` local diffeomorphism at
`e x`, the map `e` is continuous at `x`, and `f ∘ e` is a `C^n` local diffeomorphism at `x`, then
`e` is a `C^n` local diffeomorphism at `x`: near `x` it is `f ∘ e` followed by a local inverse of
`f`. Continuity of `e` cannot be dropped, since it is what keeps `e` near `x` inside the domain of
that local inverse. -/

theorem _root_.IsLocalDiffeomorphAt.of_comp_left {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace 𝕂 F'] {G' : Type*} [TopologicalSpace G'] {K : ModelWithCorners 𝕂 F' G'}
    {P : Type*} [TopologicalSpace P] [ChartedSpace G' P] {e : M → N} {f : N → P} {x : M}
    (hfe : IsLocalDiffeomorphAt I K n (f ∘ e) x) (hf : IsLocalDiffeomorphAt J K n f (e x))
    (he : ContinuousAt e x) : IsLocalDiffeomorphAt I J n e x := by
  obtain ⟨Ψ, hxΨ, hfeΨ⟩ := hfe
  -- shrink the source of `Ψ` to an open set which `e` maps into the domain of the local inverse
  obtain ⟨t, hte, ht, hxt⟩ := mem_nhds_iff.1 <|
    he.preimage_mem_nhds (hf.localInverse.open_target.mem_nhds hf.localInverse_mem_target)
  refine ⟨(Ψ.restrOpen t ht).trans hf.localInverse, ?_, fun y hy ↦ ?_⟩
  · simp [hxΨ, hxt, ← hfeΨ hxΨ, hf.localInverse_mem_source]
  · obtain ⟨⟨hyΨ, hyt⟩, -⟩ : (y ∈ Ψ.source ∧ y ∈ t) ∧ _ := by simpa using hy
    simp [← hfeΨ hyΨ, hf.localInverse_left_inv (hte hyt)]

/-- The extended chart at `x` is a `C^n` local diffeomorphism to the model vector space at every
point of its source whose chart image lies in the interior of the chart target. -/

theorem isLocalDiffeomorphAt_extChartAt [IsManifold I n M] {x y : M}
    (hy : y ∈ (extChartAt I x).source) (hy' : extChartAt I x y ∈ interior (extChartAt I x).target) :
    IsLocalDiffeomorphAt I 𝓘(𝕂, E) n (extChartAt I x) y :=
  isLocalDiffeomorphAt_of_eqOn (by rw [extChartPartialDiffeomorph_source]; exact ⟨hy, hy'⟩)
    fun _ _ ↦ by simp

/-- The inverse of the extended chart at `x` is a `C^n` local diffeomorphism from the model vector
space at every point of the interior of the chart target. -/

theorem isLocalDiffeomorphAt_extChartAt_symm [IsManifold I n M] {x : M} {z : E}
    (hz : z ∈ interior (extChartAt I x).target) :
    IsLocalDiffeomorphAt 𝓘(𝕂, E) I n (extChartAt I x).symm z :=
  isLocalDiffeomorphAt_of_eqOn (Φ := (extChartPartialDiffeomorph I n x).symm) (by simpa using hz)
    fun _ _ ↦ by simp

/-- **Local diffeomorphisms are detected in extended charts.** A map `f` continuous at an interior
point `x` with interior image `f x`, whose representative in the extended charts at `x` and `f x` is
a `C^n` local diffeomorphism at the chart image of `x`, is a `C^n` local diffeomorphism at `x`. -/

theorem isLocalDiffeomorphAt_of_writtenInExtChartAt [IsManifold I n M] [IsManifold J n N]
    {f : M → N} {x : M} (hIx : I.IsInteriorPoint x) (hJfx : J.IsInteriorPoint (f x))
    (hf : ContinuousAt f x)
    (hw : IsLocalDiffeomorphAt 𝓘(𝕂, E) 𝓘(𝕂, F) n (writtenInExtChartAt I J x f)
      (extChartAt I x x)) :
    IsLocalDiffeomorphAt I J n f x := by
  -- Cancel the inverse chart on the right, then the chart at `f x` on the left.
  -- By definition, `writtenInExtChartAt I J x f` is
  -- `(extChartAt J (f x) ∘ f) ∘ (extChartAt I x).symm`.
  have h := hw.of_comp_right (f := extChartAt J (f x) ∘ f) (e := (extChartAt I x).symm)
    (isLocalDiffeomorphAt_extChartAt_symm ((ModelWithCorners.isInteriorPoint_iff (I := I)).mp hIx))
  rw [extChartAt_to_inv] at h
  exact h.of_comp_left (isLocalDiffeomorphAt_extChartAt (mem_extChartAt_source (f x))
    ((ModelWithCorners.isInteriorPoint_iff (I := J)).mp hJfx)) hf

end EqOn

end General

section InverseFunctionTheorem

variable {𝕂 : Type*} [RCLike 𝕂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [CompleteSpace E] {I : ModelWithCorners 𝕂 E H}
  {J : ModelWithCorners 𝕂 F G} {n : WithTop ℕ∞}
  [IsManifold I n M] [IsManifold J n N] {f : M → N} {s : Set M} {x : M}

/-- **The inverse function theorem in a Banach space**, as a local diffeomorphism. If `g` is `C^n`
on an open set `t` with `1 ≤ n`, `a` belongs to `t`, and the derivative at `a` is a continuous
linear equivalence, then `g` is a `C^n` local diffeomorphism at `a`. -/

theorem isLocalDiffeomorphAt_of_fderiv_eq {g : E → F} {t : Set E} {a : E}
    (hg : ContDiffOn 𝕂 n g t) (ht : IsOpen t) (ha : a ∈ t) (hn : 1 ≤ n) {e : E ≃L[𝕂] F}
    (he : (e : E →L[𝕂] F) = fderiv 𝕂 g a) :
    IsLocalDiffeomorphAt 𝓘(𝕂, E) 𝓘(𝕂, F) n g a := by
  obtain ⟨Θ, hΘcoe, hΘmem, hΘsub, hΘsymm⟩ := ContDiffOn.exists_openPartialHomeomorph hg ht ha hn he
  exact isLocalDiffeomorphAt_of_eqOn
    (Φ := PartialDiffeomorph.ofOpenPartialHomeomorph Θ (hΘcoe ▸ hg.mono hΘsub) hΘsymm) hΘmem
    fun _ _ ↦ by simp [hΘcoe]

/-- **The inverse function theorem for manifolds.** If `f` is `C^n` on an open set `s` with
`1 ≤ n`, `x` belongs to `s` and is an interior point, and the differential at `x` is a
continuous linear equivalence, then `f` is a `C^n` local diffeomorphism at `x`.

Mathlib's `Mathlib/Geometry/Manifold/LocalDiffeomorph.lean` lists this implication as a TODO. -/

theorem isLocalDiffeomorphAt_of_mfderiv_eq (hf : ContMDiffOn I J n f s) (hs : IsOpen s)
    (hx : x ∈ s) (hIx : I.IsInteriorPoint x) (hn : 1 ≤ n)
    {e : TangentSpace I x ≃L[𝕂] TangentSpace J (f x)}
    (he : (e : TangentSpace I x →L[𝕂] TangentSpace J (f x)) = mfderiv I J f x) :
    IsLocalDiffeomorphAt I J n f x := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  have hmdiff : MDifferentiableAt I J f x :=
    (hf.contMDiffAt (hs.mem_nhds hx)).mdifferentiableAt hn0
  -- A surjective differential at an interior point has interior image.
  have hJfx : J.IsInteriorPoint (f x) :=
    hmdiff.isInteriorPoint_of_surjective_mfderiv (he ▸ e.surjective) hIx
  refine isLocalDiffeomorphAt_of_writtenInExtChartAt hIx hJfx hmdiff.continuousAt ?_
  -- The chart representative of `f` is `C^n` on an open neighbourhood `t` of `extChartAt I x x`.
  let t : Set E := interior (extChartAt I x).target ∩
    (extChartAt I x).symm ⁻¹' (s ∩ f ⁻¹' (extChartAt J (f x)).source)
  have ht : IsOpen t :=
    ((continuousOn_extChartAt_symm x).mono interior_subset).isOpen_inter_preimage isOpen_interior
      (hf.continuousOn.isOpen_inter_preimage hs (isOpen_extChartAt_source (f x)))
  have hxt : extChartAt I x x ∈ t := by
    refine ⟨(ModelWithCorners.isInteriorPoint_iff (I := I)).mp hIx, ?_⟩
    rw [mem_preimage, extChartAt_to_inv]
    exact ⟨hx, mem_extChartAt_source (f x)⟩
  have hgt : ContDiffOn 𝕂 n (writtenInExtChartAt I J x f) t := by
    simp only [writtenInExtChartAt]
    exact ((contMDiffOn_iff.1 hf).2 x (f x)).mono fun _ hy ↦ ⟨interior_subset hy.1, hy.2⟩
  -- Its derivative there is `e`: the tangent spaces are the model spaces, and the model range is a
  -- neighbourhood of the chart image of the interior point `x`.
  have hfd : (e : TangentSpace I x →L[𝕂] TangentSpace J (f x)) =
      fderiv 𝕂 (writtenInExtChartAt I J x f) (extChartAt I x x) := by
    rw [he, hmdiff.mfderiv_abuse, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hIx)]
  exact isLocalDiffeomorphAt_of_fderiv_eq hgt ht hxt hn hfd

/-- For a map which is `C^n` on an open set, with `1 ≤ n`, being a `C^n` local diffeomorphism at an
interior point is exactly invertibility of the differential there. -/

theorem isLocalDiffeomorphAt_iff_exists_mfderiv_eq (hf : ContMDiffOn I J n f s) (hs : IsOpen s)
    (hx : x ∈ s) (hIx : I.IsInteriorPoint x) (hn : 1 ≤ n) :
    IsLocalDiffeomorphAt I J n f x ↔
      ∃ e : TangentSpace I x ≃L[𝕂] TangentSpace J (f x),
        (e : TangentSpace I x →L[𝕂] TangentSpace J (f x)) = mfderiv I J f x := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  refine ⟨fun h => ⟨h.mfderivToContinuousLinearEquiv hn0, rfl⟩, ?_⟩
  rintro ⟨e, he⟩
  exact isLocalDiffeomorphAt_of_mfderiv_eq hf hs hx hIx hn he

variable [BoundarylessManifold I M]

end InverseFunctionTheorem

end
end
