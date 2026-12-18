/-
Copyright (c) 2026 Myeongjin Kang. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
The PhyslibAlpha port is released under Apache 2.0 as described in LICENSE.
The original MIT notice and permission terms follow.
Authors: Myeongjin Kang, Matteo Cipollina

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.ContMDiffMFDeriv
public import PhyslibAlpha.Mathematics.ForMathlib.Manifold.VectorField.Pullback

/-!
# Lie brackets act by commutators of directional derivatives

On a real `C¹` manifold, possibly with boundary or corners, the Lie bracket of two vector fields
`X` and `Y` differentiable at `x` acts on a function `f` that is `C²` at `x` by the commutator of
directional derivatives: $df([X, Y]) = X(df(Y)) - Y(df(X))$ at `x`
(`VectorField.mvfderiv_mlieBracket`).

## i. Overview

Both sides are read in the chart at `x`, with derivatives
within the range of the model.

## ii. Key results

* `fderivWithin_apply_mpullbackWithin_extChartAt_symm`
* `mvfderiv_mlieBracket`

## iii. Table of contents

- A. Lie brackets act by commutators of directional derivatives

## iv. References

* `Mathlib.Geometry.Manifold.VectorField.LieBracket`
-/

/-!
## A. Lie brackets act by commutators of directional derivatives
-/

public section

open Set Function Filter
open scoped Topology Manifold ContDiff Bundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace VectorField

section Chart

variable [IsManifold I 1 M] {f : M → F} {x : M}
  {U : Π y : M, TangentSpace I y}

/-- Differentiation along the inverse-chart pullback agrees with intrinsic differentiation. -/
lemma fderivWithin_apply_mpullbackWithin_extChartAt_symm
    {z : E} (hz : z ∈ (extChartAt I x).target)
    (hf : MDiffAt f ((extChartAt I x).symm z)) :
    fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) (range I) z
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm U (range I) z) =
      d% f ((extChartAt I x).symm z) (U ((extChartAt I x).symm z)) := by
  refine (DFunLike.congr_fun (mfderivWithin_eq_fderivWithin (f := f ∘ (extChartAt I x).symm)
    (s := range I) (x := z)) _).symm.trans ?_
  rw [mfderiv_comp_mfderivWithin z hf (mdifferentiableWithinAt_extChartAt_symm hz)
      (I.uniqueMDiffOn z (extChartAt_target_subset_range x hz))]
  change (mfderiv% f ((extChartAt I x).symm z))
      ((mfderiv[range I] (extChartAt I x).symm z)
        ((mfderiv[range I] (extChartAt I x).symm z).inverse
          (U ((extChartAt I x).symm z)))) = _
  rw [(isInvertible_mfderivWithin_extChartAt_symm hz).self_apply_inverse]
  rfl

end Chart

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : M → F} {X Y : Π y : M, TangentSpace I y} {x : M}

/-- The Lie bracket acts on functions by the commutator of their directional derivatives.
Derivatives within the range of the model include boundary points. -/
lemma mvfderiv_mlieBracket
    (hf : CMDiffAt 2 f x) (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    d% f x (mlieBracket I X Y x) =
      d% (fun y ↦ d% f y (Y y)) x (X x) -
        d% (fun y ↦ d% f y (X y)) x (Y x) := by
  let e := extChartAt I x
  let f' := f ∘ e.symm
  let pull (U : Π y : M, TangentSpace I y) :=
    mpullbackWithin 𝓘(ℝ, E) I e.symm U (range I)
  have hf' : ContDiffWithinAt ℝ 2 f' (range I) (e x) := by
    simpa [f', e, extChartAt_self_eq, chartAt_self_eq] using (contMDiffAt_iff.mp hf).2
  have hpull (U : Π y : M, TangentSpace I y) (hU : MDiffAt (T% U) x) :
      DifferentiableWithinAt ℝ (pull U) (range I) (e x) := by
    exact hU.differentiableWithinAt_mpullbackWithin_vectorField I
  have hfev : ∀ᶠ y in 𝓝 x, MDiffAt f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (1 : ℕ∞ω) ≠ ∞)).mp
      (hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))).mono
      fun y hy ↦ hy.mdifferentiableAt one_ne_zero
  have hfev' : ∀ᶠ z in 𝓝 (e x), MDiffAt f (e.symm z) :=
    (continuousAt_extChartAt_symm x).eventually (by simpa [e] using hfev)
  have heq (U : Π y : M, TangentSpace I y) :
      ((fun y ↦ d% f y (U y)) ∘ e.symm) =ᶠ[𝓝[range I] (e x)]
        (fun z ↦ fderivWithin ℝ f' (range I) z (pull U z)) := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x,
      hfev'.filter_mono nhdsWithin_le_nhds] with z hz hfz
    exact (fderivWithin_apply_mpullbackWithin_extChartAt_symm hz hfz).symm
  have hterm (U : Π y : M, TangentSpace I y) (hU : MDiffAt (T% U) x)
      (v : TangentSpace I x) :
      d% (fun y ↦ d% f y (U y)) x v =
        fderivWithin ℝ (fun z ↦ fderivWithin ℝ f' (range I) z (pull U z))
          (range I) (e x) v := by
    rw [(hf.mdifferentiableAt_mvfderiv hU).mvfderiv]
    simpa [writtenInExtChartAt, extChartAt_self_eq, chartAt_self_eq, e] using!
      congrArg (fun A : E →L[ℝ] F ↦ A v)
        ((heq U).fderivWithin_eq_of_mem (show e x ∈ range I from mem_range_self _))
  have hpull_self (U : Π y : M, TangentSpace I y) : pull U (e x) = U x := by
    simp only [pull, e, mpullbackWithin_apply]
    rw [extChartAt_to_inv]
    exact mfderivWithin_extChartAt_symm_inverse_apply _
  rw [(hf.mdifferentiableAt two_ne_zero).mvfderiv,
    ← mlieBracketWithin_univ, mlieBracketWithin_apply, mfderiv_extChartAt_self]
  change fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ, F) x f) (range I) (e x)
      ((ContinuousLinearMap.id ℝ E).inverse
        (lieBracketWithin ℝ (pull X) (pull Y) (e.symm ⁻¹' univ ∩ range I) (e x))) = _
  simp only [ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply,
    preimage_univ, univ_inter, writtenInExtChartAt, extChartAt_self_eq,
    modelWithCornersSelf_coe, Function.id_comp]
  change fderivWithin ℝ f' (range I) (e x)
      (lieBracketWithin ℝ (pull X) (pull Y) (range I) (e x)) = _
  rw [fderivWithin_apply_lieBracket hf' (by simp) I.uniqueDiffOn
    (I.range_subset_closure_interior (mem_range_self _)) (mem_range_self _)
    (hpull X hX) (hpull Y hY), hpull_self X, hpull_self Y,
    hterm Y hY, hterm X hX]

end Real

end VectorField
