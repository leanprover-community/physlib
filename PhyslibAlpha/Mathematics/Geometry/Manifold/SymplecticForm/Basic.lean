/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.Mathematics.Geometry.Manifold.DifferentialForm.Basic
public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Tactic.Module
public import PhyslibAlpha.Mathematics.Geometry.Manifold.DifferentialForm.Closed
public import PhyslibAlpha.Mathematics.Geometry.Manifold.DifferentialForm.ExtDeriv
public import PhyslibAlpha.Mathematics.Geometry.Manifold.DifferentialForm.Pullback
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.LocalDiffeomorph
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import PhyslibAlpha.Mathematics.LinearAlgebra.SymplecticForm
public import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Normed.Module.Alternating
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Algebra.Module.BilinearForm
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Bundle
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Notation
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.FiberBundle.Constructions
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.VectorBundle.FiniteDimensional
public import Mathlib.Topology.VectorBundle.Hom
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.Trivialization
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorField
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.ContinuousAlternatingMap

/-!

# Basic

## i. Overview

The generic smooth differential-form carrier already records the alternating map in each tangent
fibre. This module supplies the degree-two view used by the symplectic API: `SmoothTwoForm` is
the scalar degree-two specialization, and its bilinear, evaluation, and constant-form operations
are derived from `SmoothForm`.

This file supplies the fiberwise part of a symplectic structure on a smooth manifold. A smooth
two-form is nondegenerate when its value on every tangent space is a nondegenerate alternating
bilinear form. Such a value is therefore a `TauCeti.SymplecticForm`, so the pointwise linear theory
can be reused without restating it.

A two-form `σ` on a manifold `M` gives at each point its **flat map**
`σ♭_x : T_x M → T_x^* M`, `v ↦ ι_v σ = σ(v, ·)` (`TauCeti.SmoothTwoForm.flat`), the continuous
form of the algebraic bilinear form `TauCeti.SmoothForm.bilinFormAt`. The flat maps of a smooth
two-form form a smooth section of the bundle `Hom(TM, Hom(TM, ℝ))`
(`TauCeti.SmoothTwoForm.contMDiff_flat`). On a finite-dimensional manifold, the form is
nondegenerate exactly when every flat map is invertible
(`TauCeti.SmoothTwoForm.isNondegenerate_iff_isInvertible_flat`); the inverse maps then form a
smooth section as well, by `ContMDiff.clm_bundle_inverse`.

## ii. Key results

TODO

## iii. Table of contents

- A. Smooth differential two-forms on manifolds
- B. Nondegenerate, tame, and compatible two-forms on manifolds
- C. The flat map of a two-form on a manifold

## iv. References

- Adapted from the Tau Ceti library (`TauCeti.Geometry.Manifold.TwoForm.Basic`, `TauCeti.Geometry.Symplectic.Manifold.TwoForm`, `TauCeti.Geometry.Symplectic.Manifold.Flat`).

-/

/-! ## A. Smooth differential two-forms on manifolds -/

public section

open Bundle
open scoped ContDiff Manifold

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth real differential two-form is the generic smooth scalar form in degree two. -/

abbrev SmoothTwoForm (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] : Type _ :=
  SmoothForm I M ℝ 2

namespace SmoothTwoForm

variable {form form' : SmoothTwoForm I M}

end SmoothTwoForm

end

end

/-! ## B. Nondegenerate, tame, and compatible two-forms on manifolds -/

public section

open scoped ContDiff Manifold

noncomputable section

variable {E H M : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace SmoothTwoForm

variable {form : SmoothTwoForm I M}
/-- A smooth two-form is fiberwise nondegenerate when its algebraic bilinear form on every tangent
space is nondegenerate. Closedness is a separate condition. -/

def IsNondegenerate (form : SmoothTwoForm I M) : Prop :=
  ∀ x, (form.bilinFormAt x).Nondegenerate

/-- Fiberwise nondegeneracy in terms of vectors annihilating every vector on the right. For an
alternating form this one-sided condition implies the corresponding condition on the other side. -/

lemma isNondegenerate_iff_separatingLeft :
    form.IsNondegenerate ↔
      ∀ (x : M) (v : TangentSpace I x),
        (∀ w, SmoothBundleForm.eval₂ form x v w = 0) → v = 0 := by
  constructor
  · intro h x v hv
    apply (h x).1 v
    intro w
    simpa only [SmoothForm.bilinFormAt_apply] using hv w
  · intro h x
    have hrefl := (SmoothForm.isAlt_bilinFormAt form x).isRefl
    apply (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hrefl).mpr
    intro v hv
    apply h x v
    intro w
    simpa only [SmoothForm.bilinFormAt_apply] using hv w

/-- Fiberwise nondegeneracy says that the null space `{v | ∀ w, form x v w = 0}` of the form is
zero at every point. -/

lemma isNondegenerate_iff_forall_ker_bilinFormAt_eq_bot :
    form.IsNondegenerate ↔ ∀ x, LinearMap.ker (form.bilinFormAt x) = ⊥ := by
  simp only [isNondegenerate_iff_separatingLeft, LinearMap.ker_eq_bot', LinearMap.ext_iff,
    SmoothForm.bilinFormAt_apply, LinearMap.zero_apply]

/-- A smooth two-form is **symplectic** when it is closed and fiberwise nondegenerate. This is the
manifold-level notion of a symplectic form; a symplectic manifold is a manifold carrying one. -/

structure IsSymplectic (form : SmoothTwoForm I M) : Prop where
  /-- A symplectic form is closed. -/
  isClosed : form.IsClosed
  /-- A symplectic form is fiberwise nondegenerate. -/
  isNondegenerate : form.IsNondegenerate

section Transport

variable {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] {σ : SmoothTwoForm I M} {σ₂ : SmoothTwoForm I₂ M₂}
  (hσ : σ.IsNondegenerate) {hσ₂ : σ₂.IsNondegenerate}

include hσ in
/-- A local diffeomorphism, such as a diffeomorphism, pulls a nondegenerate form back to a
nondegenerate form. -/

theorem IsNondegenerate.isNondegenerate_mpullback_of_isLocalDiffeomorph {f : M₂ → M}
    (hf : IsLocalDiffeomorph I₂ I ∞ f) :
    SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback f hf.contMDiff σ) := by
  rw [isNondegenerate_iff_separatingLeft] at hσ ⊢
  intro x v hv
  -- The differential at `x` is invertible, so `df v` pairs to zero with every tangent vector.
  have hinv := hf.isInvertible_mfderiv (by simp) x
  refine (injective_iff_map_eq_zero _).1 hinv.injective v (hσ (f x) _ fun w ↦ ?_)
  obtain ⟨u, rfl⟩ := hinv.surjective w
  simpa only [SmoothForm.eval₂_mpullback] using hv u

end Transport

section Pullback

open Function

variable {E H Z E' H' Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
  {p : Z → Q} {σ : SmoothTwoForm I Z} {η : SmoothTwoForm J Q}

end Pullback

section Chart

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ω₀ : SymplecticForm V} {φ : M → V}
  {x : M}

end Chart

end SmoothTwoForm

namespace SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

end SymplecticForm

namespace SmoothTwoForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

end SmoothTwoForm

end

end

/-! ## C. The flat map of a two-form on a manifold -/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M}

/-- The **flat map** of a two-form at a point: the contraction `v ↦ ι_v σ = σ(v, ·)`, as a
continuous linear map from the tangent space to its dual. -/

def flat (σ : SmoothTwoForm I M) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  -- The tangent space is the model space `E`, whose norm gives continuous currying.
  ContinuousAlternatingMap.flatL ℝ E ℝ (σ.1 x)

/-- The flat map evaluates as the two-form. -/

@[simp]

theorem flat_apply (σ : SmoothTwoForm I M) (x : M) (v w : TangentSpace I x) :
    σ.flat x v w = SmoothBundleForm.eval₂ σ x v w := by
  rw [SmoothBundleForm.eval₂_apply]
  exact ContinuousAlternatingMap.flatL_apply_apply (E := E) (σ.1 x) v w

/-- The flat map is the continuous form of the algebraic bilinear form of `σ` at a point. -/

theorem toBilinForm_flat (σ : SmoothTwoForm I M) (x : M) :
    (σ.flat x).toBilinForm = σ.bilinFormAt x := by
  ext v w
  simp

/-- In finite dimensions, the flat map of a two-form at a point is invertible exactly when the
form is nondegenerate there. -/

theorem isInvertible_flat_iff [FiniteDimensional ℝ E] {x : M} :
    (σ.flat x).IsInvertible ↔ (σ.bilinFormAt x).Nondegenerate := by
  rw [← toBilinForm_flat]
  exact ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm

/-- In finite dimensions, a two-form is nondegenerate exactly when all its flat maps are
invertible. -/

theorem isNondegenerate_iff_isInvertible_flat [FiniteDimensional ℝ E] :
    σ.IsNondegenerate ↔ ∀ x, (σ.flat x).IsInvertible := by
  rw [isNondegenerate_iff_forall_ker_bilinFormAt_eq_bot]
  -- For the alternating form at `x`, nondegeneracy is triviality of the kernel.
  refine forall_congr' fun x ↦ Iff.symm <| isInvertible_flat_iff.trans ?_
  exact (SmoothForm.isAlt_bilinFormAt σ x).isRefl.nondegenerate_iff_separatingLeft.trans
    LinearMap.separatingLeft_iff_ker_eq_bot

/-- The flat maps of a nondegenerate two-form on a finite-dimensional manifold are invertible. -/

theorem IsNondegenerate.isInvertible_flat [FiniteDimensional ℝ E] (h : σ.IsNondegenerate)
    (x : M) : (σ.flat x).IsInvertible :=
  isNondegenerate_iff_isInvertible_flat.1 h x

section SkewPart

local instance (x : M) : IsNormableSpace ℝ (TangentSpace I x) :=
  instIsNormableSpaceTangentSpace I x

variable [FiniteDimensional ℝ E]

end SkewPart

end SmoothTwoForm

end
end
