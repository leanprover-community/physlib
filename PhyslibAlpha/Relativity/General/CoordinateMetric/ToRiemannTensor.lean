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

The covariant curvature of a regular `C²` coordinate metric satisfies all algebraic symmetries of
the Riemann tensor and vanishes for constant and Minkowski metrics. This file sits in the
`CoordinateMetric` hierarchy: it packages the coordinate curvature as a `RiemannTensor` from
`General/Riemann/Basic.lean`, and does not extend the abstract Riemann API itself.

## i. Overview

The covariant curvature of a `C²` metric satisfies the algebraic symmetries expected of a Riemann
tensor, so it can be handed to the abstract API as a `RiemannTensor`: lowering the first index
gives `R_{ρσμν}`, which automatically has last-pair antisymmetry and the first (algebraic) Bianchi
identity. For any `C²` metric in the interior of its regular domain, Schwarz
symmetry of mixed second derivatives establishes pair-exchange symmetry as well, so the covariant
curvature forms a full `RiemannTensor`. For any locally constant metric—including constant metrics
and flat `(1 + d)`-dimensional Minkowski spacetime—the Riemann curvature reduces identically to
`RiemannTensor.flat`.

## ii. Key results

- `CoordinateMetric.toRiemannTensor`, `CoordinateMetric.toRiemannTensor_tensor` : covariant
  Riemann tensor of a coordinate metric given pair symmetry and the first Bianchi identity.
- `CoordinateMetric.toRiemannTensorOfC2`, `CoordinateMetric.toRiemannTensorOfC2_tensor`,
  `CoordinateMetric.toRiemannTensorOfC2_eq_flat_of_const` : covariant Riemann tensor of a regular
  `C²` coordinate metric and its reduction to flat spacetime for locally constant metrics.
- `CoordinateMetric.toRiemannTensorOfLocallyConst`,
  `CoordinateMetric.toRiemannTensorOfLocallyConst_tensor`,
  `CoordinateMetric.toRiemannTensorOfLocallyConst_eq_flat` : vanishing Riemann curvature of any
  locally constant metric.
- `CoordinateMetric.const_toRiemannTensorOfLocallyConst_eq_flat`,
  `CoordinateMetric.minkowski_toRiemannTensorOfC2_eq_flat` : vanishing curvature of constant and
  Minkowski metrics on `SpaceTime d`.

## iii. Table of contents

- A. Covariant Riemann tensor of a coordinate metric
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

open TensorSpecies Tensor realLorentzTensor

namespace CoordinateMetric

/-!

## A. Covariant Riemann tensor of a coordinate metric

The covariant curvature `R_{ρσμν}` of a coordinate metric forms a `RiemannTensor` whenever pair
symmetry and the first Bianchi identity hold—in particular for any `C²` metric in the interior of
its regular domain, or any locally constant metric.

-/

/-- Covariant `RiemannTensor` of a coordinate metric at a spacetime point when pair symmetry and
the first Bianchi identity hold. -/
noncomputable def toRiemannTensor {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hpair : {C.covariantRiemann x | ρ σ μ ν = C.covariantRiemann x | μ ν ρ σ}ᵀ)
    (hbianchi : {C.covariantRiemann x | ρ σ μ ν + C.covariantRiemann x | ρ μ ν σ +
      C.covariantRiemann x | ρ ν σ μ}ᵀ = 0) : RiemannTensor d where
  tensor := C.covariantRiemann x
  skew_last := C.covariantRiemann_skew_last x
  pair_symm := hpair
  first_bianchi := hbianchi

/-- The underlying tensor of `toRiemannTensor` equals the covariant coordinate curvature. -/
@[simp]
lemma toRiemannTensor_tensor {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hpair : {C.covariantRiemann x | ρ σ μ ν = C.covariantRiemann x | μ ν ρ σ}ᵀ)
    (hbianchi : {C.covariantRiemann x | ρ σ μ ν + C.covariantRiemann x | ρ μ ν σ +
      C.covariantRiemann x | ρ ν σ μ}ᵀ = 0) :
    (C.toRiemannTensor x hpair hbianchi).tensor = C.covariantRiemann x :=
  rfl

/-- Covariant `RiemannTensor` of a `C²` coordinate metric in the interior of its regular domain,
with pair symmetry established from Schwarz mixed-derivative symmetry. -/
noncomputable def toRiemannTensorOfC2 {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    RiemannTensor d :=
  C.toRiemannTensor x
    (C.covariantRiemann_pair_symm hdom hgC2)
    (C.covariantRiemann_first_bianchi x)

/-- The underlying tensor of `toRiemannTensorOfC2` equals the covariant coordinate curvature. -/
@[simp]
lemma toRiemannTensorOfC2_tensor {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    (C.toRiemannTensorOfC2 hdom hgC2).tensor = C.covariantRiemann x :=
  rfl

/-- The covariant Riemann tensor of a locally constant `C²` metric reduces to
`RiemannTensor.flat`. -/
lemma toRiemannTensorOfC2_eq_flat_of_const {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) :
    C.toRiemannTensorOfC2 hdom hgC2 = RiemannTensor.flat d := by
  ext
  rw [toRiemannTensorOfC2_tensor, RiemannTensor.flat_tensor, C.covariantRiemann_const x hg]

/-- Covariant `RiemannTensor` of a locally constant metric, whose vanishing curvature agrees with
`RiemannTensor.flat`. -/
noncomputable def toRiemannTensorOfLocallyConst {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) : RiemannTensor d :=
  C.toRiemannTensor x
    (by simp [C.covariantRiemann_const x hg])
    (by simp [C.covariantRiemann_const x hg])

/-- The underlying tensor of `toRiemannTensorOfLocallyConst` equals the covariant coordinate
curvature. -/
@[simp]
lemma toRiemannTensorOfLocallyConst_tensor {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) :
    (C.toRiemannTensorOfLocallyConst x hg).tensor = C.covariantRiemann x :=
  rfl

/-- The covariant Riemann tensor of a locally constant metric reduces to `RiemannTensor.flat`. -/
lemma toRiemannTensorOfLocallyConst_eq_flat {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) :
    C.toRiemannTensorOfLocallyConst x hg = RiemannTensor.flat d := by
  ext
  rw [toRiemannTensorOfLocallyConst_tensor, RiemannTensor.flat_tensor,
    C.covariantRiemann_const x hg]

/-!

### A.1. Constant and Minkowski spacetime examples

Constant symmetric invertible metrics and the `(1 + d)`-dimensional Minkowski spacetime metric
both have identically flat covariant Riemann curvature.

-/

/-- Any constant symmetric invertible coordinate metric has flat covariant Riemann curvature. -/
lemma const_toRiemannTensorOfLocallyConst_eq_flat {d : ℕ}
    (G : ℝT[d, .down, .down]) (Ginv : ℝT[d, .up, .up])
    (hsymm : {G | μ ν = G | ν μ}ᵀ)
    (hinv : permT id (IsReindexing.auto) {G | μ ρ ⊗ Ginv | ρ ν}ᵀ =
      unitTensor (S := realLorentzTensor d) .up)
    (x : SpaceTime d) :
    (const G Ginv hsymm hinv).toRiemannTensorOfLocallyConst x
        (Filter.Eventually.of_forall fun _ => rfl) =
      RiemannTensor.flat d :=
  toRiemannTensorOfLocallyConst_eq_flat (const G Ginv hsymm hinv) x _

/-- The `(1 + d)`-dimensional Minkowski coordinate metric has flat covariant Riemann curvature. -/
lemma minkowski_toRiemannTensorOfC2_eq_flat (d : ℕ) (x : SpaceTime d) :
    (minkowski d).toRiemannTensorOfC2 (Filter.univ_mem : (minkowski d).domain ∈ nhds x)
        (fun i j => (contDiffAt_const : ContDiffAt ℝ 2 (fun _ => (minkowski d).gComp x i j) x)) =
      RiemannTensor.flat d :=
  toRiemannTensorOfC2_eq_flat_of_const (minkowski d)
    (Filter.univ_mem : (minkowski d).domain ∈ nhds x)
    (fun i j => (contDiffAt_const : ContDiffAt ℝ 2 (fun _ => (minkowski d).gComp x i j) x))
    (Filter.Eventually.of_forall fun _ => rfl)

end CoordinateMetric

end GeneralRelativity
