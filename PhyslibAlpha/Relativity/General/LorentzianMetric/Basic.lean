/-
Copyright (c) 2027 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
public import Physlib.SpaceAndTime.SpaceTime.Basic
/-!

# Lorentzian metrics on a spacetime manifold

Spacetime manifolds, the Lorentzian metrics on them, and the Minkowski metric.

## i. Overview

In general relativity spacetime is a smooth manifold, and gravity is described by a Lorentzian
metric on it. The manifold and the metric play different roles. The manifold is the space on which
the theory is defined. The metric is the field one solves for, and the same manifold carries many
different metrics.

This file keeps the two separate. `SpaceTimeManifold E M` is a `variable_alias` for the instances
which make `M` a spacetime manifold, where `E` is the vector space in which the coordinates of `M`
take their values. `LorentzianMetric E M` is the type of Lorentzian metrics on `M`.

The signature is `(+, -, …, -)`, in agreement with `Lorentz.Vector.minkowskiProduct`. A metric is
therefore Lorentzian if it has exactly one positive direction, which is the direction of time.

## ii. Key results

- `SpaceTimeManifold` : The instances making a type a spacetime manifold.
- `LorentzianMetric` : The Lorentzian metrics on a spacetime manifold.
- `Minkowski.SpaceTimeManifold` : The spacetime manifold of special relativity.
- `Minkowski.lorentzianMetric` : The Minkowski metric.

## iii. Table of contents

- A. Spacetime manifolds
- B. Lorentzian metrics
  - B.1. The definition
  - B.2. Comparison with other definitions
- C. Minkowski spacetime
  - C.1. The spacetime manifold
  - C.2. The signature of the Minkowski product
  - C.3. The Minkowski metric

## iv. References

* None.

-/

@[expose] public section

open Bundle Module
open scoped Manifold ContDiff

namespace GeneralRelativity

/-!

## A. Spacetime manifolds

-/

/-- The manifold of events of a spacetime. These are the instances making `M` a smooth manifold
  without boundary, with coordinates in the finite-dimensional real vector space `E`. The manifold
  is Hausdorff and a countable union of compact sets. No metric is included.
  This is a `variable_alias`, to be used with `variable?`. -/
@[variable_alias]
structure SpaceTimeManifold (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]

/-!

## B. Lorentzian metrics

### B.1. The definition

-/

section

variable? (E M : Type*) [SpaceTimeManifold E M] =>
  (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- A smooth Lorentzian metric on the spacetime manifold `M`, with signature `(+, -, …, -)`. -/
structure LorentzianMetric where
  /-- The product of two tangent vectors at the event `x`. -/
  val (x : M) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ
  /-- The product of two tangent vectors does not depend on their order. -/
  symm (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) : val x v w = val x w v
  /-- Only the zero vector is orthogonal to every tangent vector. -/
  nondegenerate (x : M) (v : TangentSpace 𝓘(ℝ, E) x) : (∀ w, val x v w = 0) → v = 0
  /-- There is exactly one direction of time at each event. -/
  sigPos_eq_one (x : M) : sigPos (val x).toBilinForm.toQuadraticMap = 1
  /-- The metric varies smoothly from event to event. -/
  contMDiff : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x (val x))

end

/-!

### B.2. Comparison with other definitions

Mathlib defines smooth Riemannian metrics in `Bundle.ContMDiffRiemannianMetric`. The type
`LorentzianMetric` follows the same pattern. In both, the metric is a structure containing a
symmetric product on each fibre, and smoothness says that the metric is a smooth section of a
bundle. They differ as follows.

- A Riemannian metric is positive definite. This is replaced here by `nondegenerate` and
  `sigPos_eq_one`, since the product of a vector with itself can now be negative or zero.
- A Riemannian metric makes each tangent space an inner product space, and so gives lengths of
  vectors and distances between points. Mathlib has the classes `Bundle.RiemannianBundle` and
  `IsRiemannianManifold` for these. A Lorentzian metric gives neither, and so there are no
  corresponding classes here.
- Mathlib allows any vector bundle and any order of smoothness. Here the bundle is the tangent
  bundle of spacetime, and the metric is infinitely differentiable.

The pseudo-Riemannian metrics of Matteo Cipollina, which were previously part of Physlib, are also
given by a symmetric and nondegenerate product on each tangent space. They differ as follows.

- A pseudo-Riemannian metric can have any number of negative directions, as long as this number is
  locally constant. A Lorentzian metric was then one with exactly one negative direction, which is
  the signature `(-, +, …, +)`. Here there is exactly one positive direction. The two conventions
  are related by changing the sign of the metric.
- The number of negative directions was defined in the same file. Here the number of positive
  directions is `sigPos` from Mathlib.
- Smoothness was stated for the components of the metric in each chart. Here it is stated without
  choosing a chart.
- The manifold could have a boundary, and the order of smoothness was arbitrary.

-/

/-!

## C. Minkowski spacetime

-/

namespace Minkowski

open Lorentz.Vector

/-!

### C.1. The spacetime manifold

-/

/-- The spacetime manifold of special relativity, with `d` dimensions of space. -/
abbrev SpaceTimeManifold (d : ℕ := 3) : Type := SpaceTime d

/-!

### C.2. The signature of the Minkowski product

-/

/-- The Minkowski product has exactly one positive direction. -/
lemma sigPos_minkowskiProduct (d : ℕ) :
    sigPos (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap = 1 := by
  set Q := (minkowskiProduct (d := d)).toBilinForm.toQuadraticMap
  have hQ (p : Lorentz.Vector d) : Q p = p (Sum.inl 0) * p (Sum.inl 0) -
      ∑ i, p (Sum.inr i) * p (Sum.inr i) := minkowskiProduct_toCoord p p
  apply le_antisymm
  · -- The product is not positive on the hyperplane of purely spatial vectors.
    let T : Lorentz.Vector d →ₗ[ℝ] ℝ := (SpaceTime.coordCLM (Sum.inl 0)).toLinearMap
    have hker := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := Q) (V := T.ker) fun p hp ↦ by
      have hp0 : p (Sum.inl 0) = 0 := hp
      rw [hQ, hp0]
      simpa using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (p (Sum.inr i))
    have hrank := T.finrank_range_add_finrank_ker
    have hrange := T.range.finrank_le
    rw [finrank_self] at hrange
    omega
  · -- The product is positive on the line spanned by the time direction.
    have he : Lorentz.Vector.basis (d := d) (Sum.inl 0) ≠ 0 := Basis.ne_zero _ _
    rw [← finrank_span_singleton (K := ℝ) he]
    refine le_sigPos_of_posDef Q fun ⟨p, hp⟩ hne ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hp
    have hc : c ≠ 0 := by rintro rfl; simp at hne
    rw [QuadraticMap.restrict_apply, hQ]
    simpa using mul_self_pos.mpr hc

/-!

### C.3. The Minkowski metric

-/

/-- The Minkowski metric, which is the same at every event of Minkowski spacetime. -/
noncomputable def lorentzianMetric (d : ℕ := 3) :
    LorentzianMetric (SpaceTime d) (Minkowski.SpaceTimeManifold d) where
  val _ := minkowskiProduct (d := d)
  symm _ v w := minkowskiProduct_symm v w
  nondegenerate _ v := (minkowskiProduct_eq_zero_forall_iff v).mp
  sigPos_eq_one _ := sigPos_minkowskiProduct d
  contMDiff x := by
    refine (contMDiffAt_section_iff _).mpr ?_
    convert! contMDiffAt_const (c := minkowskiProduct (d := d))
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
    rfl

/-- The Minkowski metric gives the product of two tangent vectors as the product of their time
components minus the product of their spatial components. -/
lemma lorentzianMetric_apply {d : ℕ} (x : Minkowski.SpaceTimeManifold d)
    (v w : Lorentz.Vector d) :
    (lorentzianMetric d).val x v w =
      v (Sum.inl 0) * w (Sum.inl 0) - ∑ i, v (Sum.inr i) * w (Sum.inr i) :=
  minkowskiProduct_toCoord v w

end Minkowski

end GeneralRelativity
