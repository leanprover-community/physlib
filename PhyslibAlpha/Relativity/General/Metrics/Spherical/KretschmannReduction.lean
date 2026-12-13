/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Spherical.Kretschmann
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# The vanishing Riemann components of the static spherical chart

One representative per pair of distinct index pairs, from which the symmetries of the curvature give
every vanishing component of the chart.

## i. Overview

A covariant component `R_{ρσμν}` of the static spherical chart pairs the index set `{ρ, σ}` with the
index set `{μ, ν}`, and it vanishes unless the two sets agree. Only fifteen patterns of two distinct
pairs occur, so fifteen computations cover all `232` vanishing components; the algebraic symmetries
of the covariant curvature carry each of them to its four orientations.

## ii. Key results

- `Metrics.Spherical.covariantRiemann_zero_trtth` and its fourteen companions : the vanishing of one
  representative per pair of distinct index pairs.

## iii. Table of contents

- A. The fifteen patterns of vanishing components

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
-/

@[expose] public section

namespace GeneralRelativity

open SpaceTime TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Spherical

/-!

## A. The fifteen patterns of vanishing components

The representative for each unordered pair of distinct index pairs, in the orientation with the first
index of each pair smaller than the second.

-/

/-- `R_{trtth} = 0`: the two index pairs differ, so the component carries no
curvature. -/
lemma covariantRiemann_zero_trtth (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    (toCoordinateMetric S).covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 1) = 0 := by
  rw [covariantRiemann_apply]
  have hz :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0)
        (Sum.inl 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inl 0) (Sum.inl 0) (Sum.inr 0) (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s))
        (by intro y; simp [christoffel]) (hf'.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0))
        (Sum.inr 1)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]
  rw [hz, mul_zero]

/-- `R_{trtph} = 0`: the two index pairs differ, so the component carries no
curvature. -/
lemma covariantRiemann_zero_trtph (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    (toCoordinateMetric S).covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0)
        (Sum.inl 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inl 0) (Sum.inl 0) (Sum.inr 0) (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s))
        (by intro y; simp [christoffel]) (hf'.div (hf.const_mul 2) (mul_ne_zero two_ne_zero hf0))
        (Sum.inr 2)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]
  rw [hz, mul_zero]

/-- `R_{trrth} = 0`: the two index pairs differ, so the component carries no
curvature. -/
lemma covariantRiemann_zero_trrth (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 1) = 0 := by
  rw [covariantRiemann_apply]
  have hz :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0)
        (Sum.inr 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 0) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]
  rw [hz, mul_zero]

/-- `R_{trrph} = 0`: the two index pairs differ, so the component carries no
curvature. -/
lemma covariantRiemann_zero_trrph (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0)
        (Sum.inr 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 0) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]
  rw [hz, mul_zero]

/-- `R_{trthph} = 0`: the two index pairs differ, so the component carries no
curvature. -/
lemma covariantRiemann_zero_trthph (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inr 1) (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 0)
        (Sum.inr 1) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]
  rw [hz, mul_zero]

/-- `R_{tthtph} = 0`: the two index pairs differ, so the component carries no
curvature. -/
lemma covariantRiemann_zero_tthtph (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 1)
        (Sum.inl 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inr 1) (Sum.inl 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inl 0) (Sum.inr 1) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]
  rw [hz, mul_zero]

/-- `R_{tthrth} = 0`: the two index pairs differ, so the component carries no
curvature. -/
lemma covariantRiemann_zero_tthrth (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 1) = 0 := by
  rw [covariantRiemann_apply]
  have hz :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 1)
        (Sum.inr 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inr 1) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]
  rw [hz, mul_zero]

/-- `R_{tthrph} = 0`: the two index pairs differ, so the component carries no
curvature. -/
lemma covariantRiemann_zero_tthrph (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 1)
        (Sum.inr 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]
  rw [hz, mul_zero]

/-- `R_{tththph} = 0`: the two index pairs differ, so the component carries no
curvature. -/
lemma covariantRiemann_zero_tththph (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 1)
        (Sum.inr 1) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 1) (Sum.inr 1) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]
  rw [hz, mul_zero]

/-- `R_{tphrth} = 0`: the two index pairs differ, so the component carries no
curvature. -/
lemma covariantRiemann_zero_tphrth (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 1) = 0 := by
  rw [covariantRiemann_apply]
  have hz :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 2)
        (Sum.inr 0) (Sum.inr 1) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]
  rw [hz, mul_zero]

/-- `R_{tphrph} = 0`: the two index pairs differ, so the component carries no
curvature. -/
lemma covariantRiemann_zero_tphrph (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 2)
        (Sum.inr 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inr 2) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 0) (Sum.inr 2) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]
  rw [hz, mul_zero]

/-- `R_{tphthph} = 0`: the two index pairs differ, so the component carries no
curvature. -/
lemma covariantRiemann_zero_tphthph (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz :
      (toCoordinateMetric S).riemannComp x (Sum.inl 0) (Sum.inr 2)
        (Sum.inr 1) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0) (Sum.inr 2) (Sum.inr 2) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inl 0)
        (Sum.inr 1) (Sum.inr 2) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]
  rw [hz, mul_zero]

/-- `R_{rthrph} = 0`: the two index pairs differ, so the component carries no
curvature. -/
lemma covariantRiemann_zero_rthrph (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 1)
        (Sum.inr 0) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 0)
        (by intro y; simp [christoffel]), deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0)
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]
  rw [hz, mul_zero]

/-- `R_{rththph} = 0`: the two index pairs differ, so the component carries no
curvature. -/
lemma covariantRiemann_zero_rththph (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 1)
        (Sum.inr 1) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_of_zero S x hx hcont hd (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 1)
        (by intro y; simp [christoffel]), deriv_christoffel_comp_radius S x hx hcont hd
        (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) (fun s : ℝ => -(s * S.metricFn s))
        (by intro y; simp [christoffel]) ((differentiableAt_id.mul hf).neg) (Sum.inr 2)]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]
  rw [hz, mul_zero]

/-- `R_{rphthph} = 0`: the two index pairs differ, so the component carries no
curvature. -/
lemma covariantRiemann_zero_rphthph (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 2) = 0 := by
  rw [covariantRiemann_apply]
  have hz :
      (toCoordinateMetric S).riemannComp x (Sum.inr 0) (Sum.inr 2)
        (Sum.inr 1) (Sum.inr 2) = 0 := by
    rw [CoordinateMetric.riemannComp_formula]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
    rw [deriv_christoffel_rphiphi S x hx hcont hf (Sum.inr 1), deriv_christoffel_of_zero S x hx
        hcont hd (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 2) (by intro y; simp [christoffel])]
    simp only [christoffel_eq S x hx hf hf0]
    simp [christoffel]
    field_simp [hx.1, hx.2.2, hf0]
    ring
  rw [hz, mul_zero]

end Metrics.Spherical

end GeneralRelativity
