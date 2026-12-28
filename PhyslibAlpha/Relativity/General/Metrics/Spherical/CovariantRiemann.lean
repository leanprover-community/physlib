/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Spherical.Kretschmann
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.RicciCurv
public import PhyslibAlpha.Relativity.General.Metrics.Spherical.RiemannCurv

/-!

# Covariant Riemann components of the static spherical chart

The fifteen vanishing patterns and the six nonvanishing components of the covariant Riemann
tensor, from which its symmetries give every component of the chart.

## i. Overview

A covariant component `R_{ρσμν}` of the static spherical chart pairs the index set `{ρ, σ}`
with the index set `{μ, ν}`, and it vanishes unless the two sets agree. Only fifteen patterns of
two distinct pairs occur, so fifteen computations cover all `232` vanishing components; the
algebraic symmetries of the covariant curvature carry each of them to its four orientations.

Names list the four indices in order, with `t` the time direction, `r` the radius, `th` the polar
angle and `ph` the azimuth, so `covariantRiemann_zero_trtth` is `R_{t r t th} = 0`.

## ii. Key results

- `Metrics.Spherical.covariantRiemann_zero_trtth` and its fourteen companions : the vanishing of
  one representative per pair of distinct index pairs.
- `Metrics.Spherical.covariantRiemann_trtr` and its five companions : the nonvanishing covariant
  components, one per index pair.

## iii. Table of contents

- A. The fifteen patterns of vanishing components
- B. The six nonvanishing covariant components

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

The representative for each unordered pair of distinct index pairs, in the orientation with the
first index of each pair smaller than the second.

-/

/-- `R_{trtth} = 0`: the two index pairs differ, so the component carries no
curvature. -/
lemma covariantRiemann_zero_trtth (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S)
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
lemma covariantRiemann_zero_trtph (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S)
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
lemma covariantRiemann_zero_trrth (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S)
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
lemma covariantRiemann_zero_trrph (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S)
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
lemma covariantRiemann_zero_trthph (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S)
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
lemma covariantRiemann_zero_tthtph (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S)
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
lemma covariantRiemann_zero_tthrth (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S)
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
lemma covariantRiemann_zero_tthrph (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S)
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
lemma covariantRiemann_zero_tththph (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S)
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
lemma covariantRiemann_zero_tphrth (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S)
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
lemma covariantRiemann_zero_tphrph (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S)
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
lemma covariantRiemann_zero_tphthph (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S)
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
lemma covariantRiemann_zero_rthrph (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S)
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
lemma covariantRiemann_zero_rththph (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S)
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
lemma covariantRiemann_zero_rphthph (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S)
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

/-!

## B. The six nonvanishing covariant components

The pairs `{t, r}`, `{t, θ}`, `{t, φ}`, `{r, θ}`, `{r, φ}` and `{θ, φ}` are the only index pairs
whose curvature survives, and their components are the mixed ones of `RiemannCurv` with the first
index lowered. For the three pairs that do not begin with an index whose mixed component is known,
the antisymmetry moves the leading index into place first.

-/

/-- `R_{trtr} = f''/2` for the profile `f`. -/
lemma covariantRiemann_trtr (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radius x)) :
    (toCoordinateMetric S).covariantRiemannComp x (Sum.inl 0) (Sum.inr 0)
      (Sum.inl 0) (Sum.inr 0) =
    deriv (deriv S.metricFn) (radius x) / 2 := by
  rw [covariantRiemann_apply, riemann_tr_tr S x hx hcont hd hf hf0 hf']
  simp only [gComp, StaticDiagonal.gComp, components, spatialDiag, Sum.elim_inl, reduceIte]
  field_simp [hf0]

/-- `R_{tθtθ} = r f' f / 2`. -/
lemma covariantRiemann_tthtth (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).covariantRiemannComp x (Sum.inl 0) (Sum.inr 1)
      (Sum.inl 0) (Sum.inr 1) =
    radius x * deriv S.metricFn (radius x) * S.metricFn (radius x) / 2 := by
  rw [covariantRiemann_apply, riemann_ttheta_ttheta S x hx hcont hd hf hf0]
  simp only [gComp, StaticDiagonal.gComp, components, spatialDiag, Sum.elim_inl, reduceIte]
  ring

/-- `R_{tφtφ} = r f' f sin²θ / 2`. -/
lemma covariantRiemann_tphtph (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0) :
    (toCoordinateMetric S).covariantRiemannComp x (Sum.inl 0) (Sum.inr 2)
      (Sum.inl 0) (Sum.inr 2) =
    radius x * deriv S.metricFn (radius x) * S.metricFn (radius x) * Real.sin (polar x) ^ 2 /
      2 := by
  rw [covariantRiemann_apply, riemann_tphi_tphi S x hx hcont hd hf hf0]
  simp only [gComp, StaticDiagonal.gComp, components, spatialDiag, Sum.elim_inl, reduceIte]
  ring

/-- `R_{rθrθ} = -r f'/(2 f)`. -/
lemma covariantRiemann_rthrth (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hdom : (toCoordinateMetric S).domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => (toCoordinateMetric S).gComp y i j) x) :
    (toCoordinateMetric S).covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 1) =
    -(radius x * deriv S.metricFn (radius x)) / (2 * S.metricFn (radius x)) := by
  have h1 : (toCoordinateMetric S).covariantRiemannComp x (Sum.inr 0) (Sum.inr 1)
      (Sum.inr 0) (Sum.inr 1) =
      -(toCoordinateMetric S).covariantRiemannComp x (Sum.inr 1) (Sum.inr 0)
        (Sum.inr 0) (Sum.inr 1) :=
    CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _
  have h2 : (toCoordinateMetric S).covariantRiemannComp x (Sum.inr 1) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 1) =
      -(toCoordinateMetric S).covariantRiemannComp x (Sum.inr 1) (Sum.inr 0)
        (Sum.inr 1) (Sum.inr 0) :=
    CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _
  rw [h1, h2, neg_neg, covariantRiemann_apply, riemann_thetar_thetar S x hx hcont hd hf hf0]
  simp only [gComp, StaticDiagonal.gComp, components, spatialDiag, Sum.elim_inr, reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hx.1, hf0]

/-- `R_{rφrφ} = -r f' sin²θ / (2 f)`. -/
lemma covariantRiemann_rphrph (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hdom : (toCoordinateMetric S).domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => (toCoordinateMetric S).gComp y i j) x) :
    (toCoordinateMetric S).covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 2) =
    -(radius x * deriv S.metricFn (radius x) * Real.sin (polar x) ^ 2) /
      (2 * S.metricFn (radius x)) := by
  have h1 : (toCoordinateMetric S).covariantRiemannComp x (Sum.inr 0) (Sum.inr 2)
      (Sum.inr 0) (Sum.inr 2) =
      -(toCoordinateMetric S).covariantRiemannComp x (Sum.inr 2) (Sum.inr 0)
        (Sum.inr 0) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _
  have h2 : (toCoordinateMetric S).covariantRiemannComp x (Sum.inr 2) (Sum.inr 0)
      (Sum.inr 0) (Sum.inr 2) =
      -(toCoordinateMetric S).covariantRiemannComp x (Sum.inr 2) (Sum.inr 0)
        (Sum.inr 2) (Sum.inr 0) :=
    CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _
  rw [h1, h2, neg_neg, covariantRiemann_apply, riemann_phir_phir S x hx hcont hd hf hf0]
  simp only [gComp, StaticDiagonal.gComp, components, spatialDiag, Sum.elim_inr, reduceIte,
    Matrix.cons_val]
  field_simp [hx.1, hf0]

/-- `R_{θφθφ} = r² sin²θ (1 - f)`. -/
lemma covariantRiemann_thphthph (S : StaticSphericalMetric) (x : SpaceTime 3) (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x))
    (hd : ∀ᶠ s in nhds (radius x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radius x)) (hf0 : S.metricFn (radius x) ≠ 0)
    (hdom : (toCoordinateMetric S).domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => (toCoordinateMetric S).gComp y i j) x) :
    (toCoordinateMetric S).covariantRiemannComp x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 2) =
    radius x ^ 2 * Real.sin (polar x) ^ 2 * (1 - S.metricFn (radius x)) := by
  have h1 : (toCoordinateMetric S).covariantRiemannComp x (Sum.inr 1) (Sum.inr 2)
      (Sum.inr 1) (Sum.inr 2) =
      -(toCoordinateMetric S).covariantRiemannComp x (Sum.inr 2) (Sum.inr 1)
        (Sum.inr 1) (Sum.inr 2) :=
    CoordinateMetric.covariantRiemannComp_skew_first _ hdom hgC2 _ _ _ _
  have h2 : (toCoordinateMetric S).covariantRiemannComp x (Sum.inr 2) (Sum.inr 1)
      (Sum.inr 1) (Sum.inr 2) =
      -(toCoordinateMetric S).covariantRiemannComp x (Sum.inr 2) (Sum.inr 1)
        (Sum.inr 2) (Sum.inr 1) :=
    CoordinateMetric.covariantRiemannComp_skew_last _ _ _ _ _ _
  rw [h1, h2, neg_neg, covariantRiemann_apply, riemann_phitheta_phitheta S x hx hcont hd hf hf0]
  simp only [gComp, StaticDiagonal.gComp, components, spatialDiag, Sum.elim_inr, reduceIte,
    Matrix.cons_val]


end Metrics.Spherical

end GeneralRelativity

