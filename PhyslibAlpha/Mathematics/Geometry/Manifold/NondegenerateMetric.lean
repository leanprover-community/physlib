/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Topology.VectorBundle.FiniteDimensional
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!

# Smooth nondegenerate metrics on a manifold

Smooth metrics of any signature on a manifold, read in coordinates, with Riemannian metrics as a
special case.

## i. Overview

The spacetime metric of general relativity is not positive definite, so a metric here is only
required to be symmetric and nondegenerate. `ContMDiffNondegenerateMetric` is a smooth field of
such bilinear forms on the tangent spaces of a manifold. It covers Riemannian and Lorentzian
metrics alike.

Calculations with a metric happen in coordinates. `inCoordinates` reads the metric in the
trivialization of the tangent bundle at a base point. `chartMetric` reads it in the chart at a
point `x₀`. At each chart point `z` this is a bilinear form on the model space, which holds the
metric components `g_{ij}(z)`. It is smooth on the chart target.

A smooth Riemannian metric is a nondegenerate metric through `toNondegenerateMetric`. The inner
product of a Riemannian bundle structure on the tangent bundle gives the metric
`ofRiemannianBundle`.

## ii. Key results

- `Manifold.ContMDiffNondegenerateMetric` : a smooth symmetric nondegenerate metric on the
  tangent bundle, of any signature.
- `Manifold.ContMDiffNondegenerateMetric.inCoordinates` : the metric read in a trivialization of
  the tangent bundle.
- `Manifold.ContMDiffNondegenerateMetric.chartMetric` : the metric components `g_{ij}` in the
  chart at a point.
- `Manifold.ContMDiffNondegenerateMetric.contDiffOn_chartMetric` : the metric components are
  smooth on the chart target.
- `Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric` : a Riemannian metric viewed as a
  nondegenerate metric.
- `Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle` : the metric given by the inner
  product of a Riemannian bundle structure.

## iii. Table of contents

- A. Smooth nondegenerate metrics on a manifold
- B. The metric in coordinates
- C. Riemannian metrics as nondegenerate metrics

## iv. References

- Adapted from the Tau Ceti library,
  `TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic`.

-/

/-! ## A. Smooth nondegenerate metrics on a manifold -/

public section

noncomputable section

open Bundle FiberBundle
open scoped ContDiff Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth field of symmetric nondegenerate real bilinear forms on the tangent bundle.

The form is a native smooth section of the continuous-bilinear-form bundle. Nondegeneracy is the
native algebraic predicate on its underlying `LinearMap.BilinForm`; it does not impose positivity
or choose any signature. -/

structure ContMDiffNondegenerateMetric where
  /-- The smooth section of continuous bilinear forms. -/
  toContMDiffSection :
    Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] ℝ,
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ⟯
  /-- The bilinear form in every tangent fibre is symmetric. -/
  symm (x : M) : (toContMDiffSection x).toBilinForm.IsSymm
  /-- The bilinear form in every tangent fibre is nondegenerate. -/
  nondegenerate (x : M) : (toContMDiffSection x).toBilinForm.Nondegenerate

namespace ContMDiffNondegenerateMetric

instance : CoeFun (ContMDiffNondegenerateMetric (I := I) (M := M)) fun _ ↦
    (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ where
  coe g := g.toContMDiffSection

/-- The underlying field of bilinear forms is smooth. -/

theorem contMDiff (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g x)) :=
  g.toContMDiffSection.contMDiff

end ContMDiffNondegenerateMetric

/-! ## B. The metric in coordinates -/

/-- A bilinear form `ϕ` on the tangent space at `x`, read in the trivialization of the tangent
bundle at `a`: a continuous bilinear form on the model space. It is meaningful for `x` in the base
set of that trivialization. -/

def tangentBilinFormInCoordinates (a x : M)
    (ϕ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  ContinuousLinearMap.inCoordinates E (fun y : M ↦ TangentSpace I y)
    (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) a x a x ϕ

/-- On the base set of the trivialization at `a`, a tangent bilinear form read in that
trivialization pairs two vectors of the model space as the form pairs the tangent vectors with
these coordinates. -/

theorem tangentBilinFormInCoordinates_apply (a : M) {x : M}
    (hx : x ∈ (trivializationAt E (fun y : M ↦ TangentSpace I y) a).baseSet)
    (ϕ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (v w : E) :
    tangentBilinFormInCoordinates a x ϕ v w =
      ϕ ((trivializationAt E (fun y : M ↦ TangentSpace I y) a).symm x v)
        ((trivializationAt E (fun y : M ↦ TangentSpace I y) a).symm x w) := by
  simpa only [tangentBilinFormInCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq] using
    (inCoordinates_apply_eq₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (E₁ := fun y : M ↦ TangentSpace I y) (E₂ := fun y : M ↦ TangentSpace I y)
      (E₃ := Bundle.Trivial M ℝ) (x₀ := a) (x := x)
      (ϕ := ϕ) hx hx (by simp) (v := v) (w := w))

namespace ContMDiffNondegenerateMetric

/-- The metric `g` at `x`, read in the trivialization of the tangent bundle at `a`: a continuous
bilinear form on the model space. It is meaningful for `x` in the base set of that
trivialization. -/

def inCoordinates (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (a x : M) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  tangentBilinFormInCoordinates a x (g x)

/-- On the base set of the trivialization at `a`, the metric read in that trivialization pairs two
vectors of the model space as `g` pairs the tangent vectors with these coordinates. -/

theorem inCoordinates_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (a : M) {x : M}
    (hx : x ∈ (trivializationAt E (fun y : M ↦ TangentSpace I y) a).baseSet) (v w : E) :
    g.inCoordinates a x v w =
      g x ((trivializationAt E (fun y : M ↦ TangentSpace I y) a).symm x v)
        ((trivializationAt E (fun y : M ↦ TangentSpace I y) a).symm x w) :=
  tangentBilinFormInCoordinates_apply a hx (g x) v w

/-- The metric read in the trivialization at `a` is smooth at every point of its base set. -/

theorem contMDiffAt_inCoordinates
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (a : M) {x : M}
    (hx : x ∈ (trivializationAt E (fun y : M ↦ TangentSpace I y) a).baseSet) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (g.inCoordinates a) x := by
  have hsec := ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) a).contMDiffAt_section_iff
      (IB := I) (n := ∞) (s := fun y ↦ g y) (by simpa using hx)).1 (g.contMDiff x)
  simp only [hom_trivializationAt_apply] at hsec
  exact hsec

section Chart

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x₀ y : M}

/-- The metric `g` read in the chart at `x₀`: at a point `z` of the model space, the bilinear form
on `E` obtained by reading `g` at `(extChartAt I x₀).symm z` in the trivialization of the tangent
bundle at `x₀`. It is meaningful on the chart target `(extChartAt I x₀).target`. -/

def chartMetric (x₀ : M) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  g.inCoordinates x₀ ((extChartAt I x₀).symm z)

/-- At the chart image of a point `y` of the chart domain, the chart metric pairs two vectors of
the model space as `g` pairs the tangent vectors at `y` with these coordinates. -/

theorem chartMetric_extChartAt_apply (hy : y ∈ (extChartAt I x₀).source) (u w : E) :
    g.chartMetric x₀ (extChartAt I x₀ y) u w =
      g y ((trivializationAt E (TangentSpace I) x₀).symm y u)
        ((trivializationAt E (TangentSpace I) x₀).symm y w) := by
  rw [chartMetric, (extChartAt I x₀).left_inv hy]
  exact g.inCoordinates_apply x₀ (by simpa using hy) u w

/-- The chart metric is smooth on the chart target. -/

theorem contDiffOn_chartMetric (x₀ : M) :
    ContDiffOn ℝ ∞ (g.chartMetric x₀) (extChartAt I x₀).target := by
  rw [← contMDiffOn_iff_contDiffOn]
  intro z hz
  exact (g.contMDiffAt_inCoordinates x₀ (by simpa using (extChartAt I x₀).map_target hz))
    |>.comp_contMDiffWithinAt z (contMDiffOn_extChartAt_symm x₀ z hz)

end Chart

section FiniteDimensional

variable [FiniteDimensional ℝ E]

end FiniteDimensional

end ContMDiffNondegenerateMetric

end Manifold

/-! ## C. Riemannian metrics as nondegenerate metrics -/

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth positive-definite Riemannian metric, viewed as a smooth symmetric nondegenerate
metric without forgetting its fibrewise values. -/

def toNondegenerateMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    Manifold.ContMDiffNondegenerateMetric (I := I) (M := M) where
  toContMDiffSection := ⟨g.inner, g.contMDiff⟩
  symm x := ⟨g.symm x⟩
  nondegenerate x := by
    constructor <;>
    · intro v hv
      by_contra hv0
      exact (g.pos x v hv0).ne' (hv v)

/-- Viewing a Riemannian metric as a nondegenerate metric preserves its pointwise pairing. -/

@[simp]

theorem toNondegenerateMetric_apply
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (v w : TangentSpace I x) :
    g.toNondegenerateMetric x v w = g.inner x v w :=
  (rfl)

end Bundle.ContMDiffRiemannianMetric

namespace Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section RiemannianBundle

variable (I M) [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The metric of a smooth Riemannian bundle structure on the tangent bundle, viewed as a smooth
symmetric nondegenerate metric. -/

def ofRiemannianBundle : ContMDiffNondegenerateMetric (I := I) (M := M) :=
  (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).toNondegenerateMetric

/-- The metric of a Riemannian bundle structure pairs tangent vectors by their inner product. -/

@[simp]

theorem ofRiemannianBundle_apply (x : M) (v w : TangentSpace I x) :
    ofRiemannianBundle I M x v w = inner ℝ v w := by
  simp only [ofRiemannianBundle,
    Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

/-- At the centre of the chart at `x`, the chart metric of a Riemannian bundle structure pairs
tangent vectors at `x` by their inner product. -/
theorem ofRiemannianBundle_chartMetric_self_apply (x : M) (u w : TangentSpace I x) :
    (ofRiemannianBundle I M).chartMetric x (extChartAt I x x) u w = inner ℝ u w := by
  have hs : ∀ u : E, (trivializationAt E (TangentSpace I) x).symm x u = u := fun u ↦ by
    rw [← (trivializationAt E (TangentSpace I) x).symmL_apply (R := ℝ)
      (FiberBundle.mem_baseSet_trivializationAt' x) u]
    exact symmL_trivializationAt_self (𝕜 := ℝ) (I := I) x u
  refine ((ofRiemannianBundle I M).chartMetric_extChartAt_apply (mem_extChartAt_source x) u w).trans
    ?_
  rw [hs u, hs w, ofRiemannianBundle_apply]

end RiemannianBundle

end Manifold.ContMDiffNondegenerateMetric
