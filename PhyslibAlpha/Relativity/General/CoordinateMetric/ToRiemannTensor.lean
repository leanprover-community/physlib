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

Constructing a `RiemannTensor d` from the covariant Riemann curvature of a spacetime coordinate
metric.

## i. Overview

Lowering the first index of a coordinate metric's Riemann tensor produces the covariant `(0, 4)`
real Lorentz tensor `C.covariantRiemann x : ℝT[d, .down, .down, .down, .down]` satisfying
last-pair antisymmetry and the first Bianchi identity. When pair symmetry and the first Bianchi
identity are known at a spacetime point, `CoordinateMetric.toRiemannTensor` packages the covariant
curvature there into a `RiemannTensor d`. For a `C²` metric in the interior of its regular domain,
`CoordinateMetric.toRiemannTensorOfC2` establishes pair symmetry automatically, and for any locally
constant metric—including `CoordinateMetric.const` and `CoordinateMetric.minkowski`—both
constructions reduce to `RiemannTensor.flat d`.

## ii. Key results

- `CoordinateMetric.toRiemannTensor`, `CoordinateMetric.toRiemannTensor_tensor` : covariant
  `RiemannTensor d` given verified pair symmetry and first Bianchi identity in index notation.
- `CoordinateMetric.toRiemannTensorOfC2`, `CoordinateMetric.toRiemannTensorOfC2_tensor`,
  `CoordinateMetric.toRiemannTensorOfC2_eq_flat_of_const` : covariant `RiemannTensor d` of a `C²`
  coordinate metric in the interior of its regular domain and its flattening for locally constant
  metrics.
- `CoordinateMetric.toRiemannTensorOfLocallyConst`,
  `CoordinateMetric.toRiemannTensorOfLocallyConst_tensor`,
  `CoordinateMetric.toRiemannTensorOfLocallyConst_eq_flat` : identification of the covariant
  curvature of a locally constant metric with `RiemannTensor.flat d`.
- `CoordinateMetric.const_toRiemannTensorOfLocallyConst_eq_flat`,
  `CoordinateMetric.minkowski_toRiemannTensorOfC2_eq_flat` : vanishing curvature of constant and
  Minkowski metrics on `SpaceTime d`.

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

open TensorSpecies Tensor realLorentzTensor

namespace CoordinateMetric

/-!

## A. Covariant Riemann tensor constructors from a coordinate metric

The constructors below assemble the covariant curvature tensor `C.covariantRiemann x` into a
`RiemannTensor d` either from explicit index-notation symmetry proofs, from `C²` regularity in the
interior of the regular domain, or from local constancy of the metric.

-/

/-- Covariant `RiemannTensor` formed from the covariant coordinate curvature at a spacetime point
when pair symmetry and the first Bianchi identity are verified directly. -/
noncomputable def toRiemannTensor {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hpair : {C.covariantRiemann x | ρ σ μ ν = C.covariantRiemann x | μ ν ρ σ}ᵀ)
    (hbianchi : {C.covariantRiemann x | ρ σ μ ν + C.covariantRiemann x | ρ μ ν σ +
      C.covariantRiemann x | ρ ν σ μ}ᵀ = 0) : RiemannTensor d where
  tensor := C.covariantRiemann x
  skew_last := C.covariantRiemann_skew_last x
  pair_symm := hpair
  first_bianchi := hbianchi

/-- The underlying tensor of `toRiemannTensor` agrees with `C.covariantRiemann x`. -/
@[simp]
lemma toRiemannTensor_tensor {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hpair : {C.covariantRiemann x | ρ σ μ ν = C.covariantRiemann x | μ ν ρ σ}ᵀ)
    (hbianchi : {C.covariantRiemann x | ρ σ μ ν + C.covariantRiemann x | ρ μ ν σ +
      C.covariantRiemann x | ρ ν σ μ}ᵀ = 0) :
    (C.toRiemannTensor x hpair hbianchi).tensor = C.covariantRiemann x :=
  rfl

/-- Covariant `RiemannTensor` constructed from a `C²` coordinate metric in the interior of its
regular domain, deriving pair symmetry from Schwarz mixed-derivative symmetry. -/
noncomputable def toRiemannTensorOfC2 {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    RiemannTensor d :=
  C.toRiemannTensor x
    (C.covariantRiemann_pair_symm hdom hgC2)
    (C.covariantRiemann_first_bianchi x)

/-- The underlying tensor of `toRiemannTensorOfC2` agrees with `C.covariantRiemann x`. -/
@[simp]
lemma toRiemannTensorOfC2_tensor {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x) :
    (C.toRiemannTensorOfC2 hdom hgC2).tensor = C.covariantRiemann x :=
  rfl

/-- The covariant Riemann tensor of a locally constant `C²` metric agrees with
`RiemannTensor.flat d`. -/
lemma toRiemannTensorOfC2_eq_flat_of_const {d : ℕ} (C : CoordinateMetric d) {x : SpaceTime d}
    (hdom : C.domain ∈ nhds x)
    (hgC2 : ∀ i j, ContDiffAt ℝ 2 (fun y => C.gComp y i j) x)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) :
    C.toRiemannTensorOfC2 hdom hgC2 = RiemannTensor.flat d := by
  ext
  rw [toRiemannTensorOfC2_tensor, RiemannTensor.flat_tensor, C.covariantRiemann_const x hg]

/-- Covariant `RiemannTensor` of a locally constant metric, whose vanishing curvature tensor
agrees with `RiemannTensor.flat d`. -/
noncomputable def toRiemannTensorOfLocallyConst {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) : RiemannTensor d :=
  C.toRiemannTensor x
    (by simp [C.covariantRiemann_const x hg])
    (by simp [C.covariantRiemann_const x hg])

/-- The underlying tensor of `toRiemannTensorOfLocallyConst` agrees with
`C.covariantRiemann x`. -/
@[simp]
lemma toRiemannTensorOfLocallyConst_tensor {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) :
    (C.toRiemannTensorOfLocallyConst x hg).tensor = C.covariantRiemann x :=
  rfl

/-- The covariant Riemann tensor of a locally constant metric agrees with
`RiemannTensor.flat d`. -/
lemma toRiemannTensorOfLocallyConst_eq_flat {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hg : ∀ᶠ y in nhds x, C.g y = C.g x) :
    C.toRiemannTensorOfLocallyConst x hg = RiemannTensor.flat d := by
  ext
  rw [toRiemannTensorOfLocallyConst_tensor, RiemannTensor.flat_tensor,
    C.covariantRiemann_const x hg]

/-!

### A.1. Constant and Minkowski spacetime examples

Applying both covariant tensor constructors to constant metrics and the `(1 + d)`-dimensional
Minkowski spacetime metric yields `RiemannTensor.flat d`.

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
