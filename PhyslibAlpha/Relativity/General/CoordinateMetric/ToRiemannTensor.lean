/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.CovariantRiemann
public import PhyslibAlpha.Relativity.General.Riemann.Basic

/-!

# Covariant Riemann tensor of a coordinate metric

Constructing a `RiemannTensor` from the covariant Riemann curvature of a coordinate metric.

## i. Overview

Lowering the first index of a coordinate metric's Riemann tensor produces covariant components
`R_{ρσμν}` satisfying last-pair antisymmetry and the first Bianchi identity. When pair symmetry
and the first Bianchi identity are known at a coordinate point, `CoordinateMetric.toRiemannTensor`
packages the covariant curvature there into a `RiemannTensor`. For a `C²` metric in the interior of
its regular domain, `CoordinateMetric.toRiemannTensorOfC2` establishes pair symmetry automatically,
and for any locally constant metric—including `CoordinateMetric.const` and
`CoordinateMetric.minkowski`—both constructions reduce to `RiemannTensor.flat`.

## ii. Key results

- `CoordinateMetric.toRiemannTensor`, `CoordinateMetric.toRiemannTensor_comp` : covariant
  `RiemannTensor` given verified pair symmetry and first Bianchi identity.
- `CoordinateMetric.toRiemannTensorOfC2`, `CoordinateMetric.toRiemannTensorOfC2_comp`,
  `CoordinateMetric.toRiemannTensorOfC2_eq_flat_of_const` : covariant `RiemannTensor` of a `C²`
  coordinate metric in the interior of its regular domain and its flattening for locally constant
  metrics.
- `CoordinateMetric.toRiemannTensorOfLocallyConst`,
  `CoordinateMetric.toRiemannTensorOfLocallyConst_comp`,
  `CoordinateMetric.toRiemannTensorOfLocallyConst_eq_flat` : identification of the covariant
  curvature of a locally constant metric with `RiemannTensor.flat`.
- `CoordinateMetric.const_toRiemannTensorOfLocallyConst_eq_flat`,
  `CoordinateMetric.minkowski_toRiemannTensorOfC2_eq_flat` : vanishing curvature of constant and
  Minkowski metrics.

## iii. Table of contents

- A. Covariant Riemann tensor constructors from a coordinate metric
  - A.1. Constant and Minkowski spacetime examples

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3, Sec. 3.2. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13, Sec. 13.5.
  [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3,
  Curvature. [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3, The Riemann Tensor
  (https://arxiv.org/pdf/gr-qc/9712019#page=85). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

namespace CoordinateMetric

/-!

## A. Covariant Riemann tensor constructors from a coordinate metric

The constructors below assemble the covariant curvature components `C.covariantRiemann` into a
`RiemannTensor` either from explicit symmetry proofs, from `C²` regularity in the interior of the
regular domain, or from local constancy of the metric.

-/

/-- Covariant `RiemannTensor` formed from the covariant coordinate curvature at a point when pair
symmetry and the first Bianchi identity are verified directly. -/
noncomputable def toRiemannTensor {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hpair : ∀ i j k l, C.covariantRiemann x i j k l = C.covariantRiemann x k l i j)
    (hbianchi : ∀ i j k l, C.covariantRiemann x i j k l + C.covariantRiemann x i k l j +
      C.covariantRiemann x i l j k = 0) : RiemannTensor n where
  comp := C.covariantRiemann x
  skew_last := fun i j k l => C.covariantRiemann_skew_last x i j k l
  pair_symm := hpair
  first_bianchi := hbianchi

/-- The components of `toRiemannTensor` agree with the covariant coordinate curvature. -/
@[simp]
lemma toRiemannTensor_comp {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hpair : ∀ i j k l, C.covariantRiemann x i j k l = C.covariantRiemann x k l i j)
    (hbianchi : ∀ i j k l, C.covariantRiemann x i j k l + C.covariantRiemann x i k l j +
      C.covariantRiemann x i l j k = 0)
    (i j k l : Fin n) :
    (C.toRiemannTensor x hpair hbianchi).comp i j k l = C.covariantRiemann x i j k l :=
  rfl

/-- Covariant `RiemannTensor` constructed from a `C²` coordinate metric in the interior of its
regular domain, deriving pair symmetry from Schwarz mixed-derivative symmetry. -/
noncomputable def toRiemannTensorOfC2 {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.g y i j) x) :
    RiemannTensor n :=
  C.toRiemannTensor x
    (C.covariantRiemann_pair_symm hdom hgC2)
    (C.covariantRiemann_first_bianchi x)

/-- The components of `toRiemannTensorOfC2` agree with the covariant coordinate curvature. -/
@[simp]
lemma toRiemannTensorOfC2_comp {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.g y i j) x)
    (i j k l : Fin n) :
    (C.toRiemannTensorOfC2 hdom hgC2).comp i j k l = C.covariantRiemann x i j k l :=
  rfl

/-- The covariant Riemann tensor of a locally constant `C²` metric agrees with
`RiemannTensor.flat`. -/
lemma toRiemannTensorOfC2_eq_flat_of_const {n : ℕ} (C : CoordinateMetric n) {x : Fin n → ℝ}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.g y i j) x)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) :
    C.toRiemannTensorOfC2 hdom hgC2 = RiemannTensor.flat n := by
  ext i j k l
  rw [toRiemannTensorOfC2_comp, RiemannTensor.flat_comp, C.covariantRiemann_const x hg]

/-- Covariant `RiemannTensor` of a locally constant metric, whose vanishing curvature components
agree with `RiemannTensor.flat`. -/
noncomputable def toRiemannTensorOfLocallyConst {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) : RiemannTensor n :=
  C.toRiemannTensor x
    (fun i j k l => by simp [C.covariantRiemann_const x hg])
    (fun i j k l => by simp [C.covariantRiemann_const x hg])

/-- The components of `toRiemannTensorOfLocallyConst` agree with the covariant coordinate
curvature. -/
@[simp]
lemma toRiemannTensorOfLocallyConst_comp {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) (i j k l : Fin n) :
    (C.toRiemannTensorOfLocallyConst x hg).comp i j k l = C.covariantRiemann x i j k l :=
  rfl

/-- The covariant Riemann tensor of a locally constant metric agrees with `RiemannTensor.flat`. -/
lemma toRiemannTensorOfLocallyConst_eq_flat {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) :
    C.toRiemannTensorOfLocallyConst x hg = RiemannTensor.flat n := by
  ext i j k l
  rw [toRiemannTensorOfLocallyConst_comp, RiemannTensor.flat_comp, C.covariantRiemann_const x hg]

/-!

### A.1. Constant and Minkowski spacetime examples

Applying both covariant tensor constructors to constant metrics and the `(d + 1)`-dimensional
Minkowski spacetime metric yields `RiemannTensor.flat`.

-/

/-- Any constant symmetric invertible coordinate metric has flat covariant Riemann curvature. -/
lemma const_toRiemannTensorOfLocallyConst_eq_flat {n : ℕ}
    (G Ginv : Matrix (Fin n) (Fin n) ℝ)
    (hsymm : ∀ i j, G i j = G j i) (hinv : G * Ginv = 1) (x : Fin n → ℝ) :
    (const G Ginv hsymm hinv).toRiemannTensorOfLocallyConst x
        (Filter.Eventually.of_forall fun _ => rfl) =
      RiemannTensor.flat n :=
  toRiemannTensorOfLocallyConst_eq_flat (const G Ginv hsymm hinv) x _

/-- The `(d + 1)`-dimensional Minkowski coordinate metric has flat covariant Riemann curvature. -/
lemma minkowski_toRiemannTensorOfC2_eq_flat (d : ℕ) (x : Fin (d + 1) → ℝ) :
    (minkowski d).toRiemannTensorOfC2 (Filter.univ_mem : (minkowski d).domain ∈ nhds x)
        (fun _ _ => contDiffAt_const) =
      RiemannTensor.flat (d + 1) :=
  toRiemannTensorOfC2_eq_flat_of_const (minkowski d)
    (Filter.univ_mem : (minkowski d).domain ∈ nhds x)
    (fun _ _ => contDiffAt_const) (Filter.Eventually.of_forall fun _ => rfl)

end CoordinateMetric

end GeneralRelativity
