/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import PhyslibAlpha.Mathematics.Geometry.Manifold.SymplecticForm.Basic
public import PhyslibAlpha.Mathematics.Geometry.Manifold.DifferentialForm.Pullback
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.IntegralCurve
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorField.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Bundle
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.Notation
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.PerfectPairing.Restrict
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.FiberBundle.Constructions
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.VectorBundle.FiniteDimensional
public import Mathlib.Topology.VectorBundle.Hom
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.FDeriv.Prod
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Calculus.ParametricIntegral
public import PhyslibAlpha.Mathematics.Geometry.Manifold.DifferentialForm.ExtDeriv
public import PhyslibAlpha.Mathematics.Geometry.Manifold.DifferentialForm.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.Chart
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.Curve
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.Tangent
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.Trivialization
public import PhyslibAlpha.Mathematics.LinearAlgebra.SymplecticForm
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.BilinearForm
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.ContinuousAlternatingMap

/-!

# Hamiltonian vector fields on symplectic manifolds

The Hamiltonian vector field of a function, conservation of energy and naturality under maps
preserving the symplectic form.

## i. Overview

Let `σ` be a smooth two-form on a manifold `M`. A vector field `X` is a Hamiltonian vector field of
a function `f : M → ℝ` when `ι_X σ = df`, that is `σ(X x, v) = df_x(v)` for every tangent vector `v`
at every point `x`. The Hamiltonian is constant along integral curves of its Hamiltonian vector
field, which is conservation of energy. For a nondegenerate form on a finite-dimensional manifold
the field `X_f = (σ♭)⁻¹ df` is the unique Hamiltonian vector field of `f`. Smooth maps that pull
one nondegenerate form back to another carry Hamiltonian vector fields and their integral curves
to those of the corresponding function.

## ii. Key results

- `SmoothTwoForm.IsHamiltonianVectorField` : the condition `ι_X σ = df`.
- `SmoothTwoForm.IsHamiltonianVectorField.apply_eq_of_isMIntegralCurveOn` : conservation of
  energy along integral curves.
- `SmoothTwoForm.hamiltonianVectorField` : the Hamiltonian vector field `X_f = (σ♭)⁻¹ df`.
- `SmoothTwoForm.IsNondegenerate.isHamiltonianVectorField_iff_eq` : existence and uniqueness of
  Hamiltonian vector fields.
- `SmoothTwoForm.IsNondegenerate.mfderiv_hamiltonianVectorField_comp_of_mem_range` : Hamiltonian
  vector fields tangent to a map are natural.
- `SmoothTwoForm.IsNondegenerate.isMIntegralCurve_comp_hamiltonianVectorField` : Hamiltonian
  integral curves are natural.

## iii. Table of contents

- A. Hamiltonian vector fields on symplectic manifolds

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Geometry.Symplectic.Hamiltonian.Manifold`.

-/

/-! ## A. Hamiltonian vector fields on symplectic manifolds -/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold Topology

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {f g : M → ℝ} {X : (x : M) → TangentSpace I x}

/-- A vector field `X` is a Hamiltonian vector field of `f` for the two-form `σ` when
`ι_X σ = df`: `σ(X x, v) = df_x(v)` for every tangent vector `v` at every point `x`. -/
def IsHamiltonianVectorField (σ : SmoothTwoForm I M) (f : M → ℝ)
    (X : (x : M) → TangentSpace I x) : Prop :=
  ∀ x v, SmoothBundleForm.eval₂ σ x (X x) v = mvfderiv I f x v

/-- The defining characterization of a Hamiltonian vector field. -/
theorem isHamiltonianVectorField_iff :
    σ.IsHamiltonianVectorField f X ↔ ∀ x v, SmoothBundleForm.eval₂ σ x (X x) v = mvfderiv I f x v :=
  Iff.rfl

/-- A Hamiltonian vector field is one whose flat is the differential of the Hamiltonian. -/
theorem isHamiltonianVectorField_iff_flat :
    σ.IsHamiltonianVectorField f X ↔ ∀ x, σ.flat x (X x) = mvfderiv I f x := by
  simp only [isHamiltonianVectorField_iff, ContinuousLinearMap.ext_iff, flat_apply]

namespace IsHamiltonianVectorField

/-- A Hamiltonian is stationary along its Hamiltonian vector field: `df(X) = σ(X, X) = 0`. -/
theorem mvfderiv_apply_self (hX : σ.IsHamiltonianVectorField f X) (x : M) :
    mvfderiv I f x (X x) = 0 := by
  rw [← hX x, ← SmoothForm.bilinFormAt_apply]
  exact SmoothForm.isAlt_bilinFormAt σ x (X x)

/-- Conservation of energy. A Hamiltonian, differentiable along an integral curve of its
Hamiltonian vector field on an interval of times (or any preconnected set of times), is constant
along that curve. -/
theorem apply_eq_of_isMIntegralCurveOn (hX : σ.IsHamiltonianVectorField f X) {γ : ℝ → M}
    {s : Set ℝ} (hs' : IsPreconnected s) (hγ : IsMIntegralCurveOn γ X s)
    (hf : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ) f (γ t)) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    f (γ t) = f (γ t₀) :=
  hγ.apply_eq_of_mvfderiv_apply_eq_zero hs' hf (fun u _ ↦ hX.mvfderiv_apply_self (γ u)) ht₀ ht

/-- Conservation of energy along a global integral curve: a Hamiltonian, differentiable along
an integral curve of its Hamiltonian vector field, is constant along that curve. -/
theorem apply_eq_of_isMIntegralCurve (hX : σ.IsHamiltonianVectorField f X) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ X) (hf : ∀ t, MDifferentiableAt I 𝓘(ℝ) f (γ t)) (s t : ℝ) :
    f (γ t) = f (γ s) :=
  hX.apply_eq_of_isMIntegralCurveOn isPreconnected_univ (hγ.isMIntegralCurveOn _)
    (fun t _ ↦ hf t) (Set.mem_univ s) (Set.mem_univ t)

end IsHamiltonianVectorField

/-- The Hamiltonian vector field `X_f = (σ♭)⁻¹ df` of a function `f`. It satisfies
`ι_{X_f} σ = df` when `σ` is nondegenerate and `M` is finite-dimensional
(`SmoothTwoForm.IsNondegenerate.isHamiltonianVectorField_hamiltonianVectorField`); the
inverse is `ContinuousLinearMap.inverse`, so the field vanishes at points where the flat map is
not invertible. -/
def hamiltonianVectorField (σ : SmoothTwoForm I M) (f : M → ℝ) (x : M) : TangentSpace I x :=
  (σ.flat x).inverse (mvfderiv I f x)

namespace IsNondegenerate

variable [FiniteDimensional ℝ E] (h : σ.IsNondegenerate)
include h

/-- The flat of the Hamiltonian vector field is the differential of the Hamiltonian. -/
@[simp]
theorem flat_hamiltonianVectorField (f : M → ℝ) (x : M) :
    σ.flat x (σ.hamiltonianVectorField f x) = mvfderiv I f x :=
  (h.isInvertible_flat x).self_apply_inverse _

/-- Contraction with the Hamiltonian vector field is the differential of the Hamiltonian,
`σ(X_f, v) = df(v)`. -/
theorem eval₂_hamiltonianVectorField (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    SmoothBundleForm.eval₂ σ x (σ.hamiltonianVectorField f x) v = mvfderiv I f x v := by
  rw [← flat_apply, h.flat_hamiltonianVectorField]

/-- The Hamiltonian vector field of `f` is a Hamiltonian vector field of `f`. -/
theorem isHamiltonianVectorField_hamiltonianVectorField (f : M → ℝ) :
    σ.IsHamiltonianVectorField f (σ.hamiltonianVectorField f) :=
  h.eval₂_hamiltonianVectorField f

/-- Existence and uniqueness of Hamiltonian vector fields. For a nondegenerate two-form on a
finite-dimensional manifold, `X_f` is the only Hamiltonian vector field of `f`. -/
theorem isHamiltonianVectorField_iff_eq :
    σ.IsHamiltonianVectorField f X ↔ X = σ.hamiltonianVectorField f := by
  refine ⟨fun hX ↦ funext fun x ↦ (h.isInvertible_flat x).injective ?_, fun hX ↦ hX ▸
    h.isHamiltonianVectorField_hamiltonianVectorField f⟩
  rw [h.flat_hamiltonianVectorField, isHamiltonianVectorField_iff_flat.1 hX x]

end IsNondegenerate

section Naturality

variable {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₂] {σ₂ : SmoothTwoForm I₂ M₂} {φ : M → M₂}
  {x : M}

namespace IsNondegenerate

/-- Linear maps preserving nondegenerate forms carry Hamiltonian vectors. Let `D` be a
linear map from the tangent space of `M` at `x` to the tangent space of `M₂` at `y` with
`σ₂_y(D u, D v) = σ_x(u, v)` and `dg_y ∘ D = df_x`. If `X_g(y)` lies in the range of `D`, then
`D` carries `X_f(x)` to `X_g(y)`. -/
theorem map_hamiltonianVectorField_of_eval₂ (hσ : σ.IsNondegenerate) (hσ₂ : σ₂.IsNondegenerate)
    {y : M₂} {D : TangentSpace I x →L[ℝ] TangentSpace I₂ y} {f : M → ℝ} {g : M₂ → ℝ}
    (hDg : σ₂.hamiltonianVectorField g y ∈ D.range)
    (hD : ∀ u v, SmoothBundleForm.eval₂ σ₂ y (D u) (D v) = SmoothBundleForm.eval₂ σ x u v)
    (hfg : ∀ u, mvfderiv I₂ g y (D u) = mvfderiv I f x u) :
    D (σ.hamiltonianVectorField f x) = σ₂.hamiltonianVectorField g y := by
  obtain ⟨v, hv⟩ := hDg
  rw [ContinuousLinearMap.coe_coe] at hv
  -- The tangent vector `v` lifting `X_g(y)` satisfies the Hamiltonian equation of `f`.
  have hvσ : σ.flat x v = mvfderiv I f x := ContinuousLinearMap.ext fun w ↦ by
    rw [flat_apply, ← hD, hv, hσ₂.eval₂_hamiltonianVectorField, hfg]
  rwa [← (hσ.isInvertible_flat x).injective (hvσ.trans (hσ.flat_hamiltonianVectorField _ x).symm)]

end IsNondegenerate

namespace IsNondegenerate

variable (hσ : σ.IsNondegenerate) (hσ₂ : σ₂.IsNondegenerate) (hφ : ContMDiff I I₂ ∞ φ)
  (hφσ : SmoothForm.mpullback φ hφ σ₂ = σ)
include hσ hσ₂ hφσ

/-- Hamiltonian vector fields tangent to a map are natural. Let a smooth map `φ` pull a
nondegenerate form `σ₂` back to a nondegenerate form `σ`. If the Hamiltonian vector of `g` at `φ x`
is tangent to `φ`, that is in the range of the differential of `φ` at `x`, then this differential
carries the Hamiltonian vector of `g ∘ φ` at `x` to it. For the inclusion of a symplectic
submanifold, this computes the Hamiltonian vector fields of the restrictions of the ambient
functions whose Hamiltonian vector fields are tangent to the submanifold. -/
theorem mfderiv_hamiltonianVectorField_comp_of_mem_range {g : M₂ → ℝ}
    (hg : MDifferentiableAt I₂ 𝓘(ℝ) g (φ x))
    (hgx : σ₂.hamiltonianVectorField g (φ x) ∈ (mfderiv I I₂ φ x).range) :
    mfderiv I I₂ φ x (σ.hamiltonianVectorField (g ∘ φ) x) = σ₂.hamiltonianVectorField g (φ x) :=
  hσ.map_hamiltonianVectorField_of_eval₂ hσ₂ hgx
    (fun u v ↦ by rw [← hφσ, SmoothForm.eval₂_mpullback φ hφ])
    fun u ↦ (mvfderiv_comp_apply x hg ((hφ x).mdifferentiableAt (by simp)) u).symm

/-- Hamiltonian integral curves tangent to a map are natural. Let a smooth map `φ` pull a
nondegenerate form `σ₂` back to a nondegenerate form `σ`. If `γ` is an integral curve of the
Hamiltonian vector field of `g ∘ φ`, and at every point `φ (γ t)` the function `g` is
differentiable with Hamiltonian vector in the range of the differential of `φ` at `γ t`, then
`φ ∘ γ` is an integral curve of the Hamiltonian vector field of `g`. -/
theorem isMIntegralCurve_comp_hamiltonianVectorField_of_mem_range {g : M₂ → ℝ} {γ : ℝ → M}
    (hgγ : ∀ t, σ₂.hamiltonianVectorField g (φ (γ t)) ∈ (mfderiv I I₂ φ (γ t)).range)
    (hg : ∀ t, MDifferentiableAt I₂ 𝓘(ℝ) g (φ (γ t)))
    (hγ : IsMIntegralCurve γ (σ.hamiltonianVectorField (g ∘ φ))) :
    IsMIntegralCurve (φ ∘ γ) (σ₂.hamiltonianVectorField g) := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn] at hγ ⊢
  exact hγ.map_of_mfderiv_eq (fun t _ ↦ (hφ (γ t)).mdifferentiableAt (by simp))
    fun t _ ↦ hσ.mfderiv_hamiltonianVectorField_comp_of_mem_range hσ₂ hφ hφσ (hg t) (hgγ t)

/-- Hamiltonian integral curves are natural. Let a smooth map `φ` pull a nondegenerate form
`σ₂` back to a nondegenerate form `σ`. If `γ` is an integral curve of the Hamiltonian vector field
of `g ∘ φ`, along which the differential of `φ` is surjective and `g` is differentiable at the
image points, then `φ ∘ γ` is an integral curve of the Hamiltonian vector field of `g`. -/
theorem isMIntegralCurve_comp_hamiltonianVectorField {g : M₂ → ℝ} {γ : ℝ → M}
    (hsurj : ∀ t, Function.Surjective (mfderiv I I₂ φ (γ t)))
    (hg : ∀ t, MDifferentiableAt I₂ 𝓘(ℝ) g (φ (γ t)))
    (hγ : IsMIntegralCurve γ (σ.hamiltonianVectorField (g ∘ φ))) :
    IsMIntegralCurve (φ ∘ γ) (σ₂.hamiltonianVectorField g) :=
  hσ.isMIntegralCurve_comp_hamiltonianVectorField_of_mem_range hσ₂ hφ hφσ (fun t ↦ hsurj t _) hg hγ

end IsNondegenerate

end Naturality

end SmoothTwoForm
