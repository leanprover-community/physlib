/-
Copyright (c) 2027 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.Mathematics.ForMathlib.Geometry.Manifold.LorentzianMetric
public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct

/-!
# The flat Lorentzian metric on Lorentz vectors

This module links the Lorentz vectors `Lorentz.Vector d` to the manifold-level `LorentzianMetric`.
The Minkowski product has signature `(+, -, ..., -)` in `d + 1` dimensions, so its negative has
negative index one and defines a `LorentzianMetric` in the mostly-plus `(-, +, ..., +)` convention.

## i. Overview

Minkowski spacetime is the flat spacetime of special relativity with one time dimension and `d`
spatial dimensions. In Physlib, `minkowskiProduct` uses the mostly-minus `(+, -, ..., -)`
convention; negating it gives a symmetric, non-degenerate bilinear form with one negative square
and `d` positive squares. This yields the flat example `flatLorentzianMetric` of a mostly-plus
`LorentzianMetric` on `Lorentz.Vector d`.

## ii. Key results

- `Lorentz.Vector.flatLorentzianBilinearForm` : the negated Minkowski product transported to the
  tangent space of `Lorentz.Vector d` at a point.
- `Lorentz.Vector.flatLorentzianMetric` : the flat Lorentzian metric on `Lorentz.Vector d`.
- `Lorentz.Vector.flatLorentzianMetric_bilinearForm_apply` : its bilinear form is
  `-minkowskiProduct`.
- `Lorentz.Vector.flatLorentzianMetric_toQuadraticForm_apply` : its quadratic form gives the
  squared spacetime interval in the mostly-plus convention.
- `Lorentz.Vector.flatLorentzianMetric_bilinearForm_basis` : its components in the standard basis
  are `-minkowskiMatrix`.

## iii. Table of contents

- A. The flat Lorentzian metric
- B. Basic API

## iv. References

* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3, Metric
  Tensors. [ref: oneill_1983_semi_riemannian]
* R. M. Wald, *General Relativity* (1984), Notation and Conventions (p. xiv) and Ch. 2, Sec. 2.3.
  [ref: wald_1984_general_relativity]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 1, The Metric
  (https://arxiv.org/pdf/gr-qc/9712019#page=11). [ref: Carroll1997]
-/

@[expose] public section

noncomputable section

open Bundle Manifold
open scoped Manifold

namespace Lorentz.Vector

variable {d : ℕ}

/-!
## A. The flat Lorentzian metric

-/

/-- The negated Minkowski product transported to the tangent space of `Lorentz.Vector d` at a
point. -/
noncomputable def flatLorentzianBilinearForm (d : ℕ) (x : Vector d) :
    TangentSpace (𝓘(ℝ, Vector d)) x →L[ℝ] TangentSpace (𝓘(ℝ, Vector d)) x →L[ℝ] ℝ :=
  let e : TangentSpace (𝓘(ℝ, Vector d)) x ≃L[ℝ] Vector d :=
    tangentSpaceCastModel (𝓘(ℝ, Vector d)) x
  let ePost : (Vector d →L[ℝ] ℝ) →L[ℝ] (TangentSpace (𝓘(ℝ, Vector d)) x →L[ℝ] ℝ) :=
    (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)).toContinuousLinearMap
  ePost.comp ((-minkowskiProduct (d := d)).comp e.toContinuousLinearMap)

@[simp]
lemma flatLorentzianBilinearForm_apply (d : ℕ) (x : Vector d)
    (v w : TangentSpace (𝓘(ℝ, Vector d)) x) :
    flatLorentzianBilinearForm d x v w =
      -minkowskiProduct (tangentSpaceCastModel (𝓘(ℝ, Vector d)) x v)
        (tangentSpaceCastModel (𝓘(ℝ, Vector d)) x w) := rfl

lemma flatLorentzianBilinearForm_nondegenerate (d : ℕ) (x : Vector d) :
    (flatLorentzianBilinearForm d x).toBilinForm.Nondegenerate := by
  let e := (tangentSpaceCastModel (𝓘(ℝ, Vector d)) x).toLinearEquiv
  have heq : (flatLorentzianBilinearForm d x).toBilinForm =
      LinearMap.BilinForm.congr e.symm (-minkowskiProduct (d := d)).toBilinForm := by
    ext v w
    simp [LinearMap.BilinForm.congr_apply, e]
  rw [heq]
  exact (neg_minkowskiProduct_nondegenerate d).congr e.symm

lemma flatLorentzianBilinearForm_sigNeg_eq_one (d : ℕ) (x : Vector d) :
    sigNeg (flatLorentzianBilinearForm d x).toBilinForm.toQuadraticMap = 1 := by
  have hQ : QuadraticMap.Equivalent
      ((flatLorentzianBilinearForm d x).toBilinForm.toQuadraticMap)
      ((-minkowskiProduct (d := d)).toBilinForm.toQuadraticMap) := by
    refine ⟨{
      toLinearEquiv := (tangentSpaceCastModel (𝓘(ℝ, Vector d)) x).toLinearEquiv
      map_app' := fun v => by simp }⟩
  rw [hQ.sigNeg_eq, sigNeg_neg_minkowskiProduct_eq_one]

lemma flatLorentzianBilinearForm_contMDiff (d : ℕ) :
    ContMDiff (𝓘(ℝ, Vector d)) ((𝓘(ℝ, Vector d)).prod 𝓘(ℝ, Vector d →L[ℝ] Vector d →L[ℝ] ℝ)) ⊤
      (fun x ↦ TotalSpace.mk' (Vector d →L[ℝ] Vector d →L[ℝ] ℝ) x
        (flatLorentzianBilinearForm d x)) := by
  intro x
  rw [Bundle.contMDiffAt_section_iff]
  convert! contMDiffAt_const
    (c := (-minkowskiProduct : Vector d →L[ℝ] Vector d →L[ℝ] ℝ))
  ext v w
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
  rfl

/-- The flat Lorentzian metric on `(d + 1)`-dimensional Lorentz vectors in the mostly-plus
`(-, +, ..., +)` convention. Its bilinear form is the negative of the Minkowski product. -/
noncomputable def flatLorentzianMetric (d : ℕ) :
    LorentzianMetric (Vector d) (𝓘(ℝ, Vector d)) ⊤ where
  bilinearForm := flatLorentzianBilinearForm d
  symm := fun x => ⟨fun v w => by simp [minkowskiProduct_symm]⟩
  nondegenerate := flatLorentzianBilinearForm_nondegenerate d
  sigNeg_eq_one := flatLorentzianBilinearForm_sigNeg_eq_one d
  contMDiff := flatLorentzianBilinearForm_contMDiff d

/-!
## B. Basic API

-/

@[simp]
lemma flatLorentzianMetric_bilinearForm_apply (x : Vector d)
    (v w : TangentSpace (𝓘(ℝ, Vector d)) x) :
    (flatLorentzianMetric d).bilinearForm x v w =
      -minkowskiProduct (tangentSpaceCastModel (𝓘(ℝ, Vector d)) x v)
        (tangentSpaceCastModel (𝓘(ℝ, Vector d)) x w) :=
  flatLorentzianBilinearForm_apply d x v w

/-- At each point, the quadratic form of the flat Lorentzian metric gives the squared spacetime
interval in the mostly-plus convention. -/
lemma flatLorentzianMetric_toQuadraticForm_apply (x : Vector d)
    (v : TangentSpace (𝓘(ℝ, Vector d)) x) :
    (flatLorentzianMetric d).toQuadraticForm x v =
      -minkowskiProduct (tangentSpaceCastModel (𝓘(ℝ, Vector d)) x v)
        (tangentSpaceCastModel (𝓘(ℝ, Vector d)) x v) := by
  simp

/-- At each point, the components of the flat Lorentzian metric in the standard basis are the
negatives of the corresponding entries of the Minkowski matrix. -/
lemma flatLorentzianMetric_bilinearForm_basis (x : Vector d) (μ ν : Fin 1 ⊕ Fin d) :
    (flatLorentzianMetric d).bilinearForm x
      ((tangentSpaceCastModel (𝓘(ℝ, Vector d)) x).symm (basis μ))
      ((tangentSpaceCastModel (𝓘(ℝ, Vector d)) x).symm (basis ν)) =
      -minkowskiMatrix μ ν := by
  rw [flatLorentzianMetric_bilinearForm_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, minkowskiProduct_basis_basis]

end Lorentz.Vector

end
