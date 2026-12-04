/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.GeodesicSystem
public import PhyslibAlpha.Relativity.Metrics.Basic
public import PhyslibAlpha.Relativity.Metrics.Christoffel

/-!

# Coordinate metrics

Coordinate-chart metric fields, their pointwise `MetricTensor` restrictions, and the chart-level
connection and geodesic operators.

## i. Overview

A `CoordinateMetric n` collects a coordinate-dependent symmetric metric field `g_{ij}(x)`, its
inverse `g^{ij}(x)`, and the regular chart domain on which the two are two-sided inverses. At a
point of that domain `CoordinateMetric.metricTensor` restricts the field to a pointwise
`MetricTensor n`. On the chart, `CoordinateMetric.christoffel` assembles the Levi-Civita symbols
from the field and its inverse and `CoordinateMetric.geodesicAccel` gives the geodesic
acceleration. The curvature operators of a coordinate metric live with the curvature they
compute: `CoordinateMetric.riemann` in `Tensors/Riemann/RiemannMetric.lean`,
`CoordinateMetric.ricciTensor` in `Tensors/Ricci/RicciMetric.lean`,
`CoordinateMetric.ricciScalar` in `Tensors/Ricci/RicciScalar.lean`, and
`CoordinateMetric.einsteinTensor` in `Tensors/Einstein/EinsteinMetric.lean`.

## ii. Key results

- `CoordinateMetric`, `CoordinateMetric.metricTensor` : coordinate metric field with its regular
  domain and pointwise `MetricTensor` restriction.
- `CoordinateMetric.christoffel`, `CoordinateMetric.geodesicAccel`, `CoordinateMetric.IsGeodesic`,
  `CoordinateMetric.isGeodesic_iff` : chart connection and geodesic motion.

## iii. Table of contents

- A. Coordinate metrics and pointwise restrictions
- B. Connection and geodesics

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.1). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 & Ch. 13.
  [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3.
  [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3 (Sec. 3.1)
  (https://arxiv.org/pdf/gr-qc/9712019#page=58). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity.Tensors

namespace GeneralRelativity.Metrics

/-!

## A. Coordinate metrics and pointwise restrictions

A coordinate metric field carries its own regularity domain, so pointwise `MetricTensor`s — and
with them the inverse-metric contractions — exist exactly at the chart points where `g` and
`ginv` are two-sided inverses.

-/

/-- A coordinate-chart metric field `g` paired with its inverse `ginv` and regularity domain. -/
structure CoordinateMetric (n : ℕ) where
  /-- The covariant metric component field `g_{ij}(x)`. -/
  g : (Fin n → ℝ) → Tensor2 n
  /-- The contravariant inverse metric component field `g^{ij}(x)`. -/
  ginv : (Fin n → ℝ) → Tensor2 n
  /-- Regular coordinate domain where `g` is nondegenerate. -/
  domain : Set (Fin n → ℝ)
  /-- Symmetry of the covariant metric at every point. -/
  symm : ∀ x, IsSymm (g x)
  /-- Left-to-right inverse relation `g(x) * ginv(x) = 1` on `domain`. -/
  inv_left : ∀ x ∈ domain, g x * ginv x = 1
  /-- Right-to-left inverse relation `ginv(x) * g(x) = 1` on `domain`. -/
  inv_right : ∀ x ∈ domain, ginv x * g x = 1

/-- Restrict a coordinate metric to a pointwise `MetricTensor` at a regular point in its
domain. -/
def CoordinateMetric.metricTensor {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hx : x ∈ C.domain) : MetricTensor n where
  g := C.g x
  ginv := C.ginv x
  symm := C.symm x
  inv_left := C.inv_left x hx
  inv_right := C.inv_right x hx

/-- The covariant field of the pointwise metric is `C.g x`. -/
@[simp] lemma CoordinateMetric.metricTensor_g {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (hx : x ∈ C.domain) : (C.metricTensor x hx).g = C.g x := rfl

/-- The inverse field of the pointwise metric is `C.ginv x`. -/
@[simp] lemma CoordinateMetric.metricTensor_ginv {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (hx : x ∈ C.domain) : (C.metricTensor x hx).ginv = C.ginv x := rfl

/-!

## B. Connection and geodesics

The Levi-Civita connection is assembled from the metric field and its explicit inverse, and the
symbols give the affine geodesic equation of the chart.

-/

/-- Christoffel symbols of a `CoordinateMetric`. -/
noncomputable def CoordinateMetric.christoffel {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (k i j : Fin n) : ℝ :=
  Metrics.christoffel C.g C.ginv x k i j

/-- The Christoffel symbol of a coordinate metric is the Christoffel symbol of its metric field
and its inverse. -/
@[simp] lemma CoordinateMetric.christoffel_apply {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (k i j : Fin n) :
    C.christoffel x k i j = Metrics.christoffel C.g C.ginv x k i j := rfl

/-- Chart geodesic acceleration `-Γ^k_{ij}(x) v^i v^j` of a coordinate metric at position `x` for
velocity `v`. -/
noncomputable def CoordinateMetric.geodesicAccel {n : ℕ} (C : CoordinateMetric n)
    (x v : Fin n → ℝ) : Fin n → ℝ :=
  fun k => -∑ i, ∑ j, C.christoffel x k i j * v i * v j

/-- Predicate asserting that `(γ, w)` solves the coordinate geodesic equation of `C` on a
parameter set `s`, with acceleration supplied by `C.geodesicAccel`. -/
def CoordinateMetric.IsGeodesic {n : ℕ} (C : CoordinateMetric n) (s : Set ℝ)
    (γ w : ℝ → Fin n → ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt γ (w t) t ∧ HasDerivAt w (C.geodesicAccel (γ t) (w t)) t

/-- A `GeodesicSystem` whose acceleration agrees with the chart Christoffel acceleration of `C`
has exactly the same free-fall trajectories as `C`. -/
lemma CoordinateMetric.isGeodesic_iff {n : ℕ} (C : CoordinateMetric n)
    (G : GeodesicSystem (Fin n → ℝ))
    (hΓ : ∀ x v, G.accel x v = C.geodesicAccel x v) (s : Set ℝ) (γ w : ℝ → Fin n → ℝ) :
    C.IsGeodesic s γ w ↔ GeneralRelativity.IsGeodesic G s γ w := by
  constructor <;> intro h t ht
  · simpa [CoordinateMetric.IsGeodesic, GeneralRelativity.IsGeodesic, hΓ] using h t ht
  · simpa [CoordinateMetric.IsGeodesic, GeneralRelativity.IsGeodesic, hΓ] using h t ht

end GeneralRelativity.Metrics
