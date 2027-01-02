/-
Copyright (c) 2027 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Lorentzian metrics

## i. Overview

A Lorentzian metric of regularity class `n` on a manifold equips each tangent space with a `C^n`,
symmetric, non-degenerate continuous bilinear form whose associated quadratic form has negative
index one. The negative index is the maximal dimension of a negative-definite subspace, i.e. a
single negative diagonal entry when diagonalized, giving signature `(-, +, ..., +)`. We state this
index condition with Mathlib's `sigNeg`.

## ii. Key results

- `LorentzianMetric` : A Lorentzian metric of regularity class `n` on a manifold.
- `LorentzianMetric.toBilinForm` : The metric as a bilinear form on the tangent space at a point.
- `LorentzianMetric.toQuadraticForm` : The quadratic form associated to the metric at a point.
- `LorentzianMetric.sigNeg_toQuadraticForm_eq_one` : The negative index of the quadratic form is
  one.
- `LorentzianMetric.ofLe` : Weakening the regularity class of a Lorentzian metric.
- `LorentzianMetric.bilinearForm_symm` : Pointwise symmetry of the metric bilinear form.
- `LorentzianMetric.eq_zero_of_forall_bilinearForm_eq_zero` : Pointwise left-separation of the
  metric bilinear form.

## iii. Table of contents

- A. The structure
- B. Bilinear and quadratic forms

## iv. References

* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3, Metric
  Tensors. [ref: oneill_1983_semi_riemannian]
* R. M. Wald, *General Relativity* (1984), Ch. 2, Sec. 2.3. [ref: wald_1984_general_relativity]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 2, The Metric Again
  (https://arxiv.org/pdf/gr-qc/9712019#page=54 and https://arxiv.org/pdf/gr-qc/9712019#page=56).
  [ref: Carroll1997]
-/

@[expose] public section

open Bundle Manifold
open scoped Manifold Topology

noncomputable section

/-!
## A. The structure

-/

/-- A Lorentzian metric of regularity class `n` on a manifold `M` modelled on `(E, H)` with model
with corners `I`. It equips each tangent space with a `C^n`, symmetric, non-degenerate continuous
bilinear form whose associated quadratic form has negative index one. -/
@[ext]
structure LorentzianMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) (n : WithTop ℕ∞)
    [IsManifold I (n + 1) M] [IsManifold I 1 M]
    [∀ x : M, FiniteDimensional ℝ (TangentSpace I x)] where
  /-- The metric evaluated on the tangent space at each point, as a continuous bilinear form. -/
  bilinearForm : ∀ x : M, TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)
  /-- Symmetry of the bilinear form `bilinearForm` at each point. -/
  symm : ∀ x : M, (bilinearForm x).toBilinForm.IsSymm
  /-- Non-degeneracy of the bilinear form `bilinearForm` at each point. -/
  nondegenerate : ∀ x : M, (bilinearForm x).toBilinForm.Nondegenerate
  /-- The negative index of the metric at each point is one. -/
  sigNeg_eq_one : ∀ x : M, sigNeg (bilinearForm x).toBilinForm.toQuadraticMap = 1
  /-- `C^n` regularity of the metric as a section of the bundle of bilinear forms. -/
  contMDiff : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (bilinearForm x))

/-!
## B. Bilinear and quadratic forms

-/

namespace LorentzianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}
  [IsManifold I (n + 1) M] [IsManifold I 1 M]
  [∀ x : M, FiniteDimensional ℝ (TangentSpace I x)]

/-- The Lorentzian metric as a bilinear form on the tangent space at a point. -/
def toBilinForm (g : LorentzianMetric M I n) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (g.bilinearForm x).toBilinForm

/-- The quadratic form associated to the Lorentzian metric on the tangent space at a point. -/
def toQuadraticForm (g : LorentzianMetric M I n) (x : M) :
    QuadraticForm ℝ (TangentSpace I x) :=
  (g.toBilinForm x).toQuadraticMap

/-- The quadratic form of a Lorentzian metric has negative index one. -/
lemma sigNeg_toQuadraticForm_eq_one (g : LorentzianMetric M I n) (x : M) :
    sigNeg (g.toQuadraticForm x) = 1 :=
  g.sigNeg_eq_one x

/-- Weakening the regularity class of a Lorentzian metric. -/
def ofLe {m : WithTop ℕ∞} [IsManifold I (m + 1) M]
    (g : LorentzianMetric M I n) (h : m ≤ n) : LorentzianMetric M I m where
  bilinearForm := g.bilinearForm
  symm := g.symm
  nondegenerate := g.nondegenerate
  sigNeg_eq_one := g.sigNeg_eq_one
  contMDiff := g.contMDiff.of_le h

@[simp]
lemma toBilinForm_apply (g : LorentzianMetric M I n) (x : M) (v w : TangentSpace I x) :
    g.toBilinForm x v w = g.bilinearForm x v w := rfl

@[simp]
lemma toQuadraticForm_apply (g : LorentzianMetric M I n) (x : M) (v : TangentSpace I x) :
    g.toQuadraticForm x v = g.bilinearForm x v v := rfl

/-- The bilinear form of a Lorentzian metric is symmetric on each tangent space. -/
lemma bilinearForm_symm (g : LorentzianMetric M I n) (x : M) (v w : TangentSpace I x) :
    g.bilinearForm x v w = g.bilinearForm x w v :=
  (g.symm x).eq v w

/-- A tangent vector orthogonal to every vector under a Lorentzian metric is zero. -/
lemma eq_zero_of_forall_bilinearForm_eq_zero (g : LorentzianMetric M I n) (x : M)
    (v : TangentSpace I x)
    (h : ∀ w : TangentSpace I x, g.bilinearForm x v w = 0) : v = 0 :=
  (g.nondegenerate x).1 v h

end LorentzianMetric

end
