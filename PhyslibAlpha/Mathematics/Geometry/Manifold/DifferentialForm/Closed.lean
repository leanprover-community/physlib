/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.Mathematics.Geometry.Manifold.DifferentialForm.Pullback
public import PhyslibAlpha.Mathematics.Geometry.Manifold.DifferentialForm.ExtDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import PhyslibAlpha.Mathematics.Geometry.Manifold.DifferentialForm.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.VectorBundle.ContinuousAlternatingMap

/-!

# Closed smooth differential forms

A smooth form is closed when its exterior derivative vanishes.

## i. Overview

A smooth differential form is closed when its manifold exterior derivative `mextDeriv` vanishes.
Pullback commutes with the exterior derivative, so the smooth pullback of a closed form is closed.
The predicate lives here so that it can be used at every degree, for instance for symplectic
forms.

## ii. Key results

- `SmoothForm.IsClosed` : a smooth form is closed when its exterior derivative vanishes.
- `SmoothForm.isClosed_def` : closedness is the vanishing of the manifold exterior derivative.
- `SmoothForm.IsClosed.mpullback` : the smooth pullback of a closed form is closed.

## iii. Table of contents

- A. Closed smooth differential forms

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Geometry.Manifold.DifferentialForm.Closed`.

-/

/-! ## A. Closed smooth differential forms -/

public section

noncomputable section

open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

namespace SmoothForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

section OnceDifferentiable

variable [IsManifold I 1 M] {form : SmoothForm I M F k}

/-- A smooth form is closed when the generic manifold exterior derivative vanishes. -/
def IsClosed (form : SmoothForm I M F k) : Prop := mextDeriv form.1 = 0

/-- Closedness is exactly the vanishing of the manifold exterior derivative. -/
theorem isClosed_def (form : SmoothForm I M F k) :
    form.IsClosed ↔ mextDeriv form.1 = 0 :=
  Iff.rfl

end OnceDifferentiable

section TwiceDifferentiable

variable [IsManifold I 2 M] {form : SmoothForm I M F k}

section Pullback

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 2 M']

/-- The smooth pullback of a closed form is closed. -/
theorem IsClosed.mpullback {φ : SmoothForm I' M' F k} (hφ : φ.IsClosed) (f : M → M')
    (hf : ContMDiff I I' ∞ f) : (mpullback f hf φ).IsClosed := by
  rw [isClosed_def, ← mextDerivₗ_apply, mextDerivₗ_mpullback, coe_mpullback, mextDerivₗ_apply,
    (isClosed_def φ).mp hφ, mpullback_zero]

end Pullback

end TwiceDifferentiable

end SmoothForm

end
