/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Filter.EventuallyConst
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Sets.Compacts
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.Tangent
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!

# Lie brackets of constant and coordinate vector fields

Constant vector fields on a normed space and the coordinate vector fields of a chart on a
manifold commute.

## i. Overview

The Lie bracket `[X, Y]` of two vector fields measures how far their flows fail to commute. On a
normed space the manifold Lie bracket is the usual bracket `DY(X) - DX(Y)` of vector fields as
maps of the space. The bracket of a constant vector field `a` with a vector field `W` is the
derivative of `W` in the direction `a`. Two constant vector fields therefore commute.

The trivialization of the tangent bundle at a point `x₀` is read off the chart at `x₀`. Its local
frame for a basis `b` of the model space is the coordinate frame `∂ᵢ` of that chart. Each frame
field is the pullback along the chart of the constant vector field `b i` on the model space. Since
the Lie bracket is natural under pullback, the coordinate vector fields satisfy `[∂ᵢ, ∂ⱼ] = 0` on
the chart domain.

## ii. Key results

- `VectorField.mlieBracket_eq_lieBracket` : on a normed space the manifold Lie bracket is the Lie
  bracket of vector fields as maps of the space.
- `VectorField.mlieBracket_const_left_model_space` : the Lie bracket with a constant vector field
  is a directional derivative.
- `VectorField.mlieBracket_const_model_space` : constant vector fields commute.
- `Manifold.eqOn_localFrame_trivializationAt_mpullbackWithin` : the coordinate frame of a chart
  is the pullback of constant vector fields on the model space.
- `Manifold.mlieBracket_localFrame_trivializationAt` : the coordinate frame of a chart commutes.

## iii. Table of contents

- A. The Lie bracket of vector fields on a normed space
- B. Coordinate frames of manifold charts

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Geometry.Manifold.VectorField.LieBracket` and
  `TauCeti.Geometry.Manifold.VectorField.CoordinateFrame`.

-/

/-! ## A. The Lie bracket of vector fields on a normed space -/

public section

noncomputable section

open Bundle Filter Manifold VectorField
open scoped ContDiff Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section

variable [IsManifold I (minSmoothness 𝕜 2) M]

namespace VectorField

/-- On a normed space, the manifold Lie bracket of two vector fields is their Lie bracket as maps
of the space. -/

theorem mlieBracket_eq_lieBracket {V W : ∀ y : F, TangentSpace 𝓘(𝕜, F) y} :
    VectorField.mlieBracket 𝓘(𝕜, F) V W = VectorField.lieBracket 𝕜 V W := by
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  exact VectorField.lieBracketWithin_univ

/-- The manifold Lie bracket of a constant vector field `a` with a vector field `W` on a normed
space is the derivative of `W` in the direction `a`. -/

@[simp]

theorem mlieBracket_const_left_model_space (a : F) (W : ∀ y : F, TangentSpace 𝓘(𝕜, F) y)
    (x : F) :
    VectorField.mlieBracket 𝓘(𝕜, F) (fun _ : F ↦ a) W x = fderiv 𝕜 W x a := by
  let A : ∀ y : F, TangentSpace 𝓘(𝕜, F) y := fun _ ↦ a
  -- The explicit dependent section exposes the model-space representative.
  change VectorField.mlieBracket 𝓘(𝕜, F) A W x = _
  rw [mlieBracket_eq_lieBracket]
  -- The tangent space of the model manifold is definitionally its model vector space.
  change fderiv 𝕜 W x a - fderiv 𝕜 (fun _ : F ↦ a) x (W x) = _
  simp only [fderiv_const_apply, sub_eq_self]
  rfl

/-- Constant vector fields on a normed vector space have zero manifold Lie bracket. -/

@[simp]

theorem mlieBracket_const_model_space (a b x : F) :
    VectorField.mlieBracket 𝓘(𝕜, F) (fun _ : F ↦ a) (fun _ : F ↦ b) x = 0 :=
  (mlieBracket_const_left_model_space a _ x).trans (by simp; rfl)

end VectorField

namespace VectorField

end VectorField

end

namespace VectorField

end VectorField

end
end

/-! ## B. Coordinate frames of manifold charts -/

public section

open Bundle Filter Manifold Module Set VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {x : M}

section Frame

variable [IsManifold I 1 M]

/-- Vector fields with constant coordinates are coordinate vector fields. Over the source of
the chart at `x₀`, the vector field whose coordinates in the canonical trivialization at `x₀` are
the constant `v` is the pullback, along the extended chart, of the constant model-space vector
field with value `v`. -/

theorem eqOn_symm_trivializationAt_mpullbackWithin (x₀ : M) (v : E) :
    EqOn (fun y ↦ (trivializationAt E (TangentSpace I) x₀).symm y v)
      (mpullbackWithin I 𝓘(𝕜, E) (extChartAt I x₀)
        (fun _ ↦ v : Π z : E, TangentSpace 𝓘(𝕜, E) z) (extChartAt I x₀).source)
      (extChartAt I x₀).source := by
  intro y hy
  -- No rewrite reaches the pullback here: `TangentSpace 𝓘(𝕜, E) z` is only definitionally the
  -- model space, so the constant field makes the goal ill-typed at `implicit` transparency.
  have hpull : mpullbackWithin I 𝓘(𝕜, E) (extChartAt I x₀)
      (fun _ ↦ v : Π z : E, TangentSpace 𝓘(𝕜, E) z) (extChartAt I x₀).source y =
      (mfderiv[(extChartAt I x₀).source] (extChartAt I x₀) y).inverse v := rfl
  rw [hpull, mfderivWithin_of_isOpen (isOpen_extChartAt_source x₀) hy,
    inverse_mfderiv_extChartAt x₀ hy]
  exact (Bundle.Trivialization.symmL_apply _ (by simpa using hy) v).symm

/-- The local frame of the canonical trivialization is the coordinate frame of the chart. Over
the source of the chart at `x₀`, the `i`-th section of the local frame induced by a basis `b` is
the pullback, along the extended chart, of the constant model-space vector field with value
`b i`. -/

theorem eqOn_localFrame_trivializationAt_mpullbackWithin (b : Basis ι 𝕜 E) (x₀ : M) (i : ι) :
    EqOn ((trivializationAt E (TangentSpace I) x₀).localFrame b i)
      (mpullbackWithin I 𝓘(𝕜, E) (extChartAt I x₀)
        (fun _ ↦ b i : Π z : E, TangentSpace 𝓘(𝕜, E) z) (extChartAt I x₀).source)
      (extChartAt I x₀).source := fun y hy ↦ by
  rw [← eqOn_symm_trivializationAt_mpullbackWithin x₀ (b i) hy,
    ← symmL_basis_eq_localFrame b (by simpa using hy) i,
    Bundle.Trivialization.symmL_apply _ (by simpa using hy)]

end Frame

variable [CompleteSpace E] [IsManifold I (minSmoothness 𝕜 2) M]

/-- Two vector fields which agree on the chart source at `x₀` with the pullbacks of constant
model-space vector fields commute on that source. -/

private theorem mlieBracket_eq_zero_of_eqOn_mpullbackWithin (x₀ : M)
    (hx : x ∈ (extChartAt I x₀).source) {X Y : Π y : M, TangentSpace I y} (v w : E)
    (hX : EqOn X (mpullbackWithin I 𝓘(𝕜, E) (extChartAt I x₀)
      (fun _ ↦ v : Π z : E, TangentSpace 𝓘(𝕜, E) z) (extChartAt I x₀).source)
      (extChartAt I x₀).source)
    (hY : EqOn Y (mpullbackWithin I 𝓘(𝕜, E) (extChartAt I x₀)
      (fun _ ↦ w : Π z : E, TangentSpace 𝓘(𝕜, E) z) (extChartAt I x₀).source)
      (extChartAt I x₀).source) :
    mlieBracket I X Y x = 0 := by
  have hsopen : IsOpen (extChartAt I x₀).source := isOpen_extChartAt_source x₀
  -- Naturality of the manifold Lie bracket under the pullback along the chart at `x₀`.
  have key := mpullbackWithin_mlieBracketWithin (I := I) (I' := 𝓘(𝕜, E))
    (f := (extChartAt I x₀ : M → E))
    (V := (fun _ ↦ v : Π z : E, TangentSpace 𝓘(𝕜, E) z))
    (W := (fun _ ↦ w : Π z : E, TangentSpace 𝓘(𝕜, E) z))
    (s := (extChartAt I x₀).source) (t := univ) (x₀ := x) (n := minSmoothness 𝕜 2)
    (hV := ((contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt (n := 1)).2
      contDiffWithinAt_const).mdifferentiableWithinAt one_ne_zero)
    (hW := ((contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt (n := 1)).2
      contDiffWithinAt_const).mdifferentiableWithinAt one_ne_zero)
    (hu := hsopen.uniqueMDiffOn)
    (hf := (contMDiffAt_extChartAt' (by simpa using hx)).contMDiffWithinAt)
    (hx₀ := hx) (hn := le_rfl) (hst := by simp)
    (h'x₀ := by rw [hsopen.interior_eq]; exact subset_closure hx)
  -- Constant vector fields on the model space commute.
  have hconst : mlieBracketWithin 𝓘(𝕜, E)
      (fun _ ↦ v : Π z : E, TangentSpace 𝓘(𝕜, E) z)
      (fun _ ↦ w : Π z : E, TangentSpace 𝓘(𝕜, E) z) univ =
      (0 : Π z : E, TangentSpace 𝓘(𝕜, E) z) := by
    refine (mlieBracketWithin_univ (I := 𝓘(𝕜, E))
      (V := (fun _ ↦ v : Π z : E, TangentSpace 𝓘(𝕜, E) z))
      (W := (fun _ ↦ w : Π z : E, TangentSpace 𝓘(𝕜, E) z))).trans ?_
    funext z
    exact mlieBracket_const_model_space (𝕜 := 𝕜) (F := E) v w z
  rw [hconst] at key
  -- As above, the pullback of the zero field is reached definitionally rather than by rewriting.
  have hpull : mpullbackWithin I 𝓘(𝕜, E) (extChartAt I x₀)
      (0 : Π z : E, TangentSpace 𝓘(𝕜, E) z) (extChartAt I x₀).source x =
      (mfderiv[(extChartAt I x₀).source] (extChartAt I x₀) x).inverse 0 := rfl
  rw [hpull, map_zero] at key
  rw [← mlieBracketWithin_of_isOpen (I := I) hsopen hx, mlieBracketWithin_congr' hX hY hx]
  exact key.symm

/-- The coordinate frame of a chart commutes. The local frame that a basis of the model space
induces through the canonical tangent-bundle trivialization at `x₀` has vanishing Lie brackets on
the source of the chart at `x₀`. -/

theorem mlieBracket_localFrame_trivializationAt (b : Basis ι 𝕜 E) (x₀ : M)
    (hx : x ∈ (extChartAt I x₀).source) (i j : ι) :
    mlieBracket I ((trivializationAt E (TangentSpace I) x₀).localFrame b i)
      ((trivializationAt E (TangentSpace I) x₀).localFrame b j) x = 0 :=
  mlieBracket_eq_zero_of_eqOn_mpullbackWithin x₀ hx (b i) (b j)
    (eqOn_localFrame_trivializationAt_mpullbackWithin b x₀ i)
    (eqOn_localFrame_trivializationAt_mpullbackWithin b x₀ j)

end Manifold

end
end
