/-
Copyright (c) 2026 Nikolai Kashcheev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nikolai Kashcheev
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

/-!
# Regularity of sphere-valued maps

Regularity on a region can be checked in the ambient vector space.

## i. Overview

Unit-vector fields in a fixed Euclidean space take values in its unit sphere.
Their regularity can be checked using ordinary vector components, including on a chosen
region of the source.

## ii. Key results

* `contMDiffWithinAt_sphere_iff_coe`: regularity within a set at a point.
* `contMDiffOn_sphere_iff_coe`: regularity on a set.

## iii. Table of contents

- A. Regularity in ambient coordinates

## iv. References

* None.
-/

public section

open Set
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} {r : ℕ∞ω}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {n : ℕ} [Fact (Module.finrank ℝ V = n + 1)]

/-!
## A. Regularity in ambient coordinates

At each sphere point, choose its opposite as the stereographic pole. The coordinates then
extend to an ambient neighborhood, giving the converse criterion. A charted source suffices;
no `IsManifold` assumption is required.
-/

/-- A sphere-valued map is `C^r` within a set at a point exactly when its underlying
vector-valued map is. -/
lemma contMDiffWithinAt_sphere_iff_coe {f : M → Metric.sphere (0 : V) 1}
    {s : Set M} {x : M} :
    ContMDiffWithinAt I (𝓡 n) r f s x ↔
      ContMDiffWithinAt I 𝓘(ℝ, V) r (fun y => (f y : V)) s x := by
  constructor
  · intro h
    exact contMDiff_coe_sphere.contMDiffAt.comp_contMDiffWithinAt x h
  · intro hf
    rw [contMDiffWithinAt_iff_target]
    refine ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr hf.continuousWithinAt, ?_⟩
    let v := -(f x)
    let U : _ ≃ₗᵢ[ℝ] _ := (OrthonormalBasis.fromOrthogonalSpanSingleton
      n (ne_zero_of_mem_unit_sphere v)).repr
    have hv : innerSL ℝ (v : V) (f x : V) ≠ 1 := by
      intro h
      have heq := (inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere v)
        (norm_eq_of_mem_sphere (f x))).mp h
      exact ne_neg_of_mem_unit_sphere ℝ (f x) (Subtype.ext heq.symm)
    have ho : IsOpen {y : V | innerSL ℝ (v : V) y ≠ 1} :=
      isOpen_ne_fun (innerSL ℝ (v : V)).continuous continuous_const
    have hs : ContDiffAt ℝ ω (stereoToFun (v : V)) (f x : V) :=
      contDiffOn_stereoToFun.contDiffAt (ho.mem_nhds hv)
    have h : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ω
        (fun y => U (stereoToFun (v : V) y)) (f x : V) :=
      (U.contDiff.contDiffAt.comp (f x : V) hs).contMDiffAt
    change ContMDiffWithinAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r
      (fun y => U (stereoToFun (v : V) (f y : V))) s x
    exact (h.of_le (show r ≤ ω from le_top)).comp_contMDiffWithinAt x
      (f := fun y => (f y : V)) hf

/-- A sphere-valued map is `C^r` on a set exactly when its underlying vector-valued map is. -/
lemma contMDiffOn_sphere_iff_coe {f : M → Metric.sphere (0 : V) 1} {s : Set M} :
    ContMDiffOn I (𝓡 n) r f s ↔
      ContMDiffOn I 𝓘(ℝ, V) r (fun y => (f y : V)) s :=
  ⟨fun h x hx => contMDiffWithinAt_sphere_iff_coe.mp (h x hx),
    fun h x hx => contMDiffWithinAt_sphere_iff_coe.mpr (h x hx)⟩
