/-
Copyright (c) 2026 Marcello Sega (modifications). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marcello Sega, lean-mechanics contributors

The proof of `hasDerivAt_spatial_fderiv` is adapted from the Apache-2.0
licensed lean-mechanics project, `hasDerivAt_fderiv_of_uncurry`, in
ClassicalMechanics/LiouvilleFlow.lean, commit
7e41dfe34f43b0095be77a8ab85a2ae9def7adf2:
https://github.com/raphos-com/lean-mechanics/blob/7e41dfe34f43b0095be77a8ab85a2ae9def7adf2/ClassicalMechanics/LiouvilleFlow.lean
The hypothesis on time derivatives is localised to the time in question
and the matrix-coordinate version is added.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Variational equation of a smooth flow

Differentiation of a flow with respect to its initial conditions.

## i. Overview

The derivative with respect to the initial condition of a jointly twice
continuously differentiable flow satisfies the variational equation.
We first prove the statement for continuous linear derivatives and then
express it in a basis, so it can be used with the matrix symplectic group.

The equation is local in time.

## ii. Key results

- `hasDerivAt_spatial_fderiv` : the variational equation for the spatial
  derivative as a continuous linear map.
- `hasDerivAt_spatial_jacobian` : the corresponding matrix-coordinate equation.

## iii. Table of contents

- A. Variational equation

## iv. References

* The proof of `hasDerivAt_spatial_fderiv` adapts
  `hasDerivAt_fderiv_of_uncurry` from the lean-mechanics project.
  See the copyright header for the source and revision.
* Mathlib: `Mathlib.Analysis.Calculus.FDeriv.Symmetric`.
* E. Hairer, C. Lubich and G. Wanner, Geometric Numerical Integration:
  Structure-Preserving Algorithms for Ordinary Differential Equations,
  2nd ed., Springer (2006), Chapter VI, Section 2, Theorem 2.4. [ref: hairer_geometric]
-/

@[expose] public section

open Module
open scoped Matrix.Norms.Frobenius

namespace ClassicalMechanics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-!
## A. Variational equation
-/

/-- The spatial derivative of a `C²` flow satisfies the variational equation at
time `t` if the time derivative of the flow at that time is given by the
vector field `X`. The time derivative identity is required for all initial
conditions, so it can be differentiated with respect to the initial state. -/
lemma hasDerivAt_spatial_fderiv {F : ℝ × E → E} (hF : ContDiff ℝ 2 F) {X : E → E}
    (t : ℝ) (z : E)
    (hT : ∀ w, HasDerivAt (fun r => F (r, w)) (X (F (t, w))) t)
    (hX : DifferentiableAt ℝ X (F (t, z))) :
    HasDerivAt (fun s => fderiv ℝ (fun w => F (s, w)) z)
      ((fderiv ℝ X (F (t, z))).comp (fderiv ℝ (fun w => F (t, w)) z)) t := by
  have hF1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hG : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (t, z)) (t, z) :=
    (hD (t, z)).hasFDerivAt
  have hs := (hF.contDiffAt (x := (t, z))).isSymmSndFDerivAt (by simp)
  have hJ : ∀ s w, HasFDerivAt (fun w => F (s, w))
      ((fderiv ℝ F (s, w)).comp (ContinuousLinearMap.inr ℝ ℝ E)) w := fun s w =>
    (hF1 (s, w)).hasFDerivAt.comp w (hasFDerivAt_prodMk_right s w)
  have hc : HasDerivAt (fun s : ℝ => (s, z)) ((1 : ℝ), (0 : E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
  have hTime : ∀ w, fderiv ℝ F (t, w) (1, 0) = X (F (t, w)) := fun w =>
    ((hF1 (t, w)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t w))).unique (hT w)
  have h1 : HasDerivAt (fun s => (fderiv ℝ F (s, z)).comp (ContinuousLinearMap.inr ℝ ℝ E))
      ((fderiv ℝ (fderiv ℝ F) (t, z) (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ E)) t := by
    have hA : HasDerivAt (fun s => fderiv ℝ F (s, z)) (fderiv ℝ (fderiv ℝ F) (t, z) (1, 0)) t :=
      hG.comp_hasDerivAt t hc
    have h := hA.clm_comp (hasDerivAt_const t (ContinuousLinearMap.inr ℝ ℝ E))
    rw [ContinuousLinearMap.comp_zero, add_zero] at h
    exact h
  have e1 : (fun s => fderiv ℝ (fun w => F (s, w)) z) =
      fun s => (fderiv ℝ F (s, z)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    funext fun s => (hJ s z).fderiv
  rw [e1]
  convert h1 using 1
  have h3 : HasFDerivAt (fun w => fderiv ℝ F (t, w) (1, 0))
      (((fderiv ℝ (fderiv ℝ F) (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ E)).flip (1, 0)) z := by
    have h := (hG.comp z (hasFDerivAt_prodMk_right t z)).clm_apply
      (hasFDerivAt_const ((1 : ℝ), (0 : E)) z)
    rw [ContinuousLinearMap.comp_zero, zero_add] at h
    exact h
  have e3 : (fun w => fderiv ℝ F (t, w) (1, 0)) = fun w => X (F (t, w)) := funext hTime
  rw [e3] at h3
  have h4 := hX.hasFDerivAt.comp z (hJ t z)
  rw [(hJ t z).fderiv, h4.unique h3]
  ext v
  simp [hs (1, 0) (0, v)]


/-- The variational equation in the coordinates of a finite-dimensional basis. -/
lemma hasDerivAt_spatial_jacobian
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) {F : ℝ × E → E} (hF : ContDiff ℝ 2 F) {X : E → E}
    (t : ℝ) (z : E)
    (hT : ∀ w, HasDerivAt (fun r => F (r, w)) (X (F (t, w))) t)
    (hX : DifferentiableAt ℝ X (F (t, z))) :
    HasDerivAt (fun u => LinearMap.toMatrix b b (fderiv ℝ (fun w => F (u, w)) z).toLinearMap)
      (LinearMap.toMatrix b b (fderiv ℝ X (F (t, z))).toLinearMap *
        LinearMap.toMatrix b b (fderiv ℝ (fun w => F (t, w)) z).toLinearMap) t := by
  let L : (E →L[ℝ] E) →ₗ[ℝ] Matrix ι ι ℝ :=
    (LinearMap.toMatrix b b).toLinearMap.comp
      ((LinearMap.toContinuousLinearMap :
        (E →ₗ[ℝ] E) ≃ₗ[ℝ] (E →L[ℝ] E)).symm.toLinearMap)
  let T : (E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ :=
    LinearMap.toContinuousLinearMap L
  have h := T.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_spatial_fderiv hF t z hT hX)
  change HasDerivAt
    (fun u => LinearMap.toMatrix b b (fderiv ℝ (fun w => F (u, w)) z).toLinearMap)
    (LinearMap.toMatrix b b
      ((fderiv ℝ X (F (t, z))).comp (fderiv ℝ (fun w => F (t, w)) z)).toLinearMap) t at h
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.toMatrix_comp b b b] at h
  exact h

end ClassicalMechanics
