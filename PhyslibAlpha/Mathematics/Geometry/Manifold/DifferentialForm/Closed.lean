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

## i. Overview

Closedness is the vanishing of the generic manifold exterior derivative of a smooth form. This
module also characterizes it by vanishing of the exterior derivatives of the chart expressions
(and hence of ordinary `extDeriv` on the interior of any chart target,
`TauCeti.SmoothForm.IsClosed.extDeriv_inChartAt_eq_zero`).
It also restates closedness through the bundled derivative `mextDerivₗ` and shows that
exterior derivatives are closed, as is a one-form equal to a constant multiple of a differential
(`TauCeti.SmoothForm.isClosed_of_degreeOneEquiv_eq_smul_mfderiv`, with the coordinate form
`TauCeti.SmoothForm.isClosed_of_degreeOneEquiv_eq_mul_mfderiv_apply`).
The degree-two specialization in `TwoForm.Closed` supplies a constant-form convenience theorem.
Since pullback commutes with the exterior derivative, smooth pullback sends closed forms to closed
forms (`TauCeti.SmoothForm.IsClosed.mpullback`).
The predicate and its generic API live here so they can be reused at every degree.

## ii. Key results

TODO

## iii. Table of contents

- A. Closed smooth differential forms

## iv. References

- Adapted from the Tau Ceti library (`TauCeti.Geometry.Manifold.DifferentialForm.Closed`).

-/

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
    (isClosed_def φ).mp hφ, _root_.mpullback_zero]

end Pullback

end TwiceDifferentiable

end SmoothForm

end
