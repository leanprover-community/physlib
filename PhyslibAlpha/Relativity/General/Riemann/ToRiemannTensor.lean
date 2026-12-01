/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.CovariantRiemann
public import PhyslibAlpha.Relativity.General.Riemann.Basic

/-!

# Algebraic Riemann tensor of a coordinate metric

Constructing an algebraic `RiemannTensor` from the covariant Riemann curvature of a coordinate
metric.

## i. Overview

Lowering the first index of a coordinate metric's Riemann tensor produces covariant components
`R_{ρσμν}` satisfying last-pair antisymmetry and the first Bianchi identity. When the metric is `C²`
in the interior of the regular domain with differentiable Christoffel symbols, first-pair
antisymmetry yields `CoordinateMetric.toRiemannTensorOfC2`. When the algebraic symmetries are
established directly without `C²` or invertibility-domain assumptions—for instance, for locally
constant metrics—`CoordinateMetric.toRiemannTensor` packages those verified symmetries into a
`RiemannTensor`, and `CoordinateMetric.toRiemannTensorOfLocallyConst` coincides with
`RiemannTensor.flat`.

## ii. Key results

- `CoordinateMetric.toRiemannTensorOfC2`, `CoordinateMetric.toRiemannTensorOfC2_comp` : algebraic
  `RiemannTensor` of a `C²` coordinate metric in the interior of its regular domain.
- `CoordinateMetric.toRiemannTensor`, `CoordinateMetric.toRiemannTensor_comp` : algebraic
  `RiemannTensor` given verified pair symmetry and first Bianchi identity.
- `CoordinateMetric.toRiemannTensorOfLocallyConst`,
  `CoordinateMetric.toRiemannTensorOfLocallyConst_comp`,
  `CoordinateMetric.toRiemannTensorOfLocallyConst_eq_flat` : identification of the algebraic
  curvature of a locally constant metric with `RiemannTensor.flat`.

## iii. Table of contents

- A. Algebraic Riemann tensor constructors from a coordinate metric

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13, Sec. 13.5.
  [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3,
  Curvature. [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Riemann Tensor
  (https://arxiv.org/pdf/gr-qc/9712019#page=72). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

namespace CoordinateMetric

/-!

## A. Algebraic Riemann tensor constructors from a coordinate metric

A `C²` metric evaluated in the interior of its regular domain determines a `RiemannTensor` directly
from regularity via `toRiemannTensorOfC2`. For backgrounds whose algebraic symmetries are already
established without `C²` or domain assumptions (such as locally constant metrics),
`toRiemannTensor` packages the covariant components into a `RiemannTensor`.

-/

/-- Algebraic `RiemannTensor` constructed from a `C²` coordinate metric in the interior of its
regular domain with differentiable Christoffel symbols, deriving pair symmetry from Schwarz
mixed-derivative symmetry via `RiemannTensor.ofSkew`. -/
noncomputable def toRiemannTensorOfC2 {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.g y i j) x)
    (hΓD : ∀ k i j, DifferentiableAt ℝ (fun y => C.christoffel y k i j) x) :
    RiemannTensor n :=
  RiemannTensor.ofSkew (C.covariantRiemann x)
    (C.covariantRiemann_skew_first hdom hgC2 hΓD)
    (C.covariantRiemann_skew_last x)
    (C.covariantRiemann_first_bianchi x)

/-- Component projection of `toRiemannTensorOfC2`. -/
@[simp]
lemma toRiemannTensorOfC2_comp {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.g y i j) x)
    (hΓD : ∀ k i j, DifferentiableAt ℝ (fun y => C.christoffel y k i j) x)
    (i j k l : Fin n) :
    (C.toRiemannTensorOfC2 hdom hgC2 hΓD).comp i j k l = C.covariantRiemann x i j k l :=
  rfl

/-- Algebraic `RiemannTensor` formed from the covariant coordinate curvature at a point when pair
symmetry and the first Bianchi identity are known directly without `C²` regularity or regular-domain
assumptions. -/
noncomputable def toRiemannTensor {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hpair : ∀ i j k l, C.covariantRiemann x i j k l = C.covariantRiemann x k l i j)
    (hbianchi : ∀ i j k l, C.covariantRiemann x i j k l + C.covariantRiemann x i k l j +
      C.covariantRiemann x i l j k = 0) : RiemannTensor n where
  comp := C.covariantRiemann x
  skew_last := fun i j k l => C.covariantRiemann_skew_last x i j k l
  pair_symm := hpair
  first_bianchi := hbianchi

/-- Component projection of `toRiemannTensor`. -/
@[simp]
lemma toRiemannTensor_comp {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hpair : ∀ i j k l, C.covariantRiemann x i j k l = C.covariantRiemann x k l i j)
    (hbianchi : ∀ i j k l, C.covariantRiemann x i j k l + C.covariantRiemann x i k l j +
      C.covariantRiemann x i l j k = 0)
    (i j k l : Fin n) :
    (C.toRiemannTensor x hpair hbianchi).comp i j k l = C.covariantRiemann x i j k l :=
  rfl

/-- Algebraic `RiemannTensor` of a locally constant metric. Its vanishing curvature satisfies the
algebraic Riemann symmetries without `C²` or invertibility-domain assumptions and agrees with the
flat curvature tensor via `toRiemannTensorOfLocallyConst_eq_flat`. -/
noncomputable def toRiemannTensorOfLocallyConst {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) : RiemannTensor n :=
  C.toRiemannTensor x
    (fun i j k l => by simp [C.covariantRiemann_const x hg])
    (fun i j k l => by simp [C.covariantRiemann_const x hg])

/-- Component projection of `toRiemannTensorOfLocallyConst`. -/
@[simp]
lemma toRiemannTensorOfLocallyConst_comp {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) (i j k l : Fin n) :
    (C.toRiemannTensorOfLocallyConst x hg).comp i j k l = C.covariantRiemann x i j k l :=
  rfl

/-- The algebraic Riemann tensor of a locally constant metric agrees with `RiemannTensor.flat`. -/
lemma toRiemannTensorOfLocallyConst_eq_flat {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) :
    C.toRiemannTensorOfLocallyConst x hg = RiemannTensor.flat n := by
  ext i j k l
  rw [toRiemannTensorOfLocallyConst_comp, RiemannTensor.flat_comp, C.covariantRiemann_const x hg]

end CoordinateMetric

end GeneralRelativity
