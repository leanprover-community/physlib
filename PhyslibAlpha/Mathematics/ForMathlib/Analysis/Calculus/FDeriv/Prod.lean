/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Tactic.Abel
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!

# Derivatives of functions on a product

Partial derivatives of a function on a product `E × F` and of its slices.

## i. Overview

The derivatives of the slices `fun x ↦ f (x, b)` and `fun y ↦ f (a, y)` of a function `f` on a
product `E × F` are the restrictions of the derivative of `f` to the two factors. The derivative
of `f` is the sum of the two slice derivatives. The coordinate lines `s ↦ (s, b)` and `t ↦ (a, t)`
have velocities `(1, 0)` and `(0, 1)`. Along them a first partial derivative `fderiv 𝕜 u · v`
changes by the second derivative of `u` in the direction of the line. A partial derivative in a
scalar variable is the derivative applied to the corresponding coordinate vector.

## ii. Key results

- `fderiv_slice_left` : the derivative of the first-variable slice.
- `fderiv_slice_right` : the derivative of the second-variable slice.
- `fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right` : the derivative is the sum of the
  derivatives of the two slices.
- `hasDerivAt_prodMk_left` : the horizontal line `s ↦ (s, b)` has velocity `(1, 0)`.
- `hasDerivAt_fderiv_apply_fst` : the first-variable derivative of a first partial derivative.
- `hasDerivAt_fderiv_apply_snd` : the second-variable derivative of a first partial derivative.
- `hasDerivAt_slice_left` : the partial derivative in a scalar first variable is the derivative
  applied to `(1, 0)`.
- `eventually_deriv_eq_fderiv_slice` : near a point of `C¹` regularity the partial derivative in
  a scalar second variable is the derivative applied to `(0, 1)`.

## iii. Table of contents

- A. Derivatives of functions on a product
- B. Slices and coordinate lines

## iv. References

- Adapted from the Tau Ceti library, `TauCeti.Analysis.Calculus.FDeriv.Prod`.

-/

/-! ## A. Derivatives of functions on a product -/

public section

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {φ : E → G} {ψ : F → G} {φ' : E →L[𝕜] G} {ψ' : F →L[𝕜] G} {a : E} {b : F}

/-- The derivative of the first-variable slice `fun x ↦ f (x, b)` is the derivative of `f`
restricted to the first factor. -/
theorem fderiv_slice_left {f : E × F → G} (hf : DifferentiableAt 𝕜 f (a, b)) :
    fderiv 𝕜 (fun x ↦ f (x, b)) a = (fderiv 𝕜 f (a, b)).comp (ContinuousLinearMap.inl 𝕜 E F) :=
  (hf.hasFDerivAt.comp a (hasFDerivAt_prodMk_left a b)).fderiv

/-- The derivative of the second-variable slice `fun y ↦ f (a, y)` is the derivative of `f`
restricted to the second factor. -/
theorem fderiv_slice_right {f : E × F → G} (hf : DifferentiableAt 𝕜 f (a, b)) :
    fderiv 𝕜 (fun y ↦ f (a, y)) b = (fderiv 𝕜 f (a, b)).comp (ContinuousLinearMap.inr 𝕜 E F) :=
  (hf.hasFDerivAt.comp b (hasFDerivAt_prodMk_right a b)).fderiv

/-- The derivative of a function on a product is the sum of the derivatives of its two slices,
applied to the two components of the direction. -/
theorem fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right {f : E × F → G}
    (hf : DifferentiableAt 𝕜 f (a, b)) (w : E × F) :
    fderiv 𝕜 f (a, b) w =
      fderiv 𝕜 (fun x ↦ f (x, b)) a w.1 + fderiv 𝕜 (fun y ↦ f (a, y)) b w.2 := by
  rw [fderiv_slice_left hf, fderiv_slice_right hf]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

section CoordinateLines

variable {u : 𝕜 × F → G}

/-- The horizontal line `s ↦ (s, b)` has velocity `(1, 0)`. -/
theorem hasDerivAt_prodMk_left (s : 𝕜) (b : F) :
    HasDerivAt (fun s : 𝕜 ↦ (s, b)) ((1 : 𝕜), (0 : F)) s :=
  (hasDerivAt_id s).prodMk (hasDerivAt_const s b)

/-- The vertical line `t ↦ (a, t)` has velocity `(0, 1)`. -/
theorem hasDerivAt_prodMk_right (a : E) (t : 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ (a, t)) ((0 : E), (1 : 𝕜)) t :=
  (hasDerivAt_const t a).prodMk (hasDerivAt_id t)

/-- The derivative in the first variable of a first partial derivative `fderiv 𝕜 u · v` is the
second derivative of `u` in the direction `(1, 0)`. -/
theorem hasDerivAt_fderiv_apply_fst {s : 𝕜} {b : F} (hu : DifferentiableAt 𝕜 (fderiv 𝕜 u) (s, b))
    (v : 𝕜 × F) :
    HasDerivAt (fun s ↦ fderiv 𝕜 u (s, b) v) (fderiv 𝕜 (fderiv 𝕜 u) (s, b) (1, 0) v) s := by
  simpa [Function.comp_def] using
    (hu.hasFDerivAt.clm_apply (hasFDerivAt_const v _)).comp_hasDerivAt s
      (hasDerivAt_prodMk_left s b)

end CoordinateLines

/-- Where `u` is differentiable, its partial derivative in the second variable is its derivative
applied to `(0, 1)`. -/
theorem hasDerivAt_slice_right {u : E × 𝕜 → G} {a : E} {t : 𝕜}
    (hu : DifferentiableAt 𝕜 u (a, t)) :
    HasDerivAt (fun t ↦ u (a, t)) (fderiv 𝕜 u (a, t) (0, 1)) t :=
  hu.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_prodMk_right a t)

/-- The derivative in the second variable of a first partial derivative `fderiv 𝕜 u · v` is the
second derivative of `u` in the direction `(0, 1)`. -/
theorem hasDerivAt_fderiv_apply_snd {u : E × 𝕜 → G} {a : E} {t : 𝕜}
    (hu : DifferentiableAt 𝕜 (fderiv 𝕜 u) (a, t)) (v : E × 𝕜) :
    HasDerivAt (fun t ↦ fderiv 𝕜 u (a, t) v) (fderiv 𝕜 (fderiv 𝕜 u) (a, t) (0, 1) v) t := by
  simpa [Function.comp_def] using
    (hu.hasFDerivAt.clm_apply (hasFDerivAt_const v _)).comp_hasDerivAt t
      (hasDerivAt_prodMk_right a t)


/-!

## B. Slices and coordinate lines

-/

noncomputable section

open scoped ContDiff Topology

section

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {φ : E → G} {ψ : F → G} {φ' : E →L[𝕜] G} {ψ' : F →L[𝕜] G} {a : E} {b : F}

section CoordinateLines

variable {u : 𝕜 × F → G}

/-- Where `u` is differentiable, its partial derivative in the first variable is its derivative
applied to `(1, 0)`. -/
theorem hasDerivAt_slice_left {s : 𝕜} {b : F} (hu : DifferentiableAt 𝕜 u (s, b)) :
    HasDerivAt (fun s ↦ u (s, b)) (fderiv 𝕜 u (s, b) (1, 0)) s :=
  hu.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_prodMk_left s b)

/-- Where `u` is differentiable, its derivative applied to `(1, 0)` is its partial derivative in
the first variable. -/
theorem fderiv_apply_mk_one_zero {z : 𝕜 × F} (hu : DifferentiableAt 𝕜 u z) :
    fderiv 𝕜 u z (1, 0) = deriv (fun s ↦ u (s, z.2)) z.1 :=
  (hasDerivAt_slice_left (s := z.1) (b := z.2) hu).deriv.symm

end CoordinateLines

/-- Near `a`, the partial derivative `(f s)'(t)` in the scalar second variable of a family `f`
whose uncurried form is `C¹` at `(a, t)` is the derivative of `uncurry f` at `(s, t)` applied to
`(0, 1)`. -/
theorem eventually_deriv_eq_fderiv_slice {f : E → 𝕜 → G} {a : E} {t : 𝕜}
    (hf : ContDiffAt 𝕜 1 (Function.uncurry f) (a, t)) :
    (fun s ↦ deriv (f s) t) =ᶠ[nhds a] fun s ↦ fderiv 𝕜 (Function.uncurry f) (s, t) (0, 1) := by
  have hdiff : ∀ᶠ s in nhds a, DifferentiableAt 𝕜 (Function.uncurry f) (s, t) :=
    ((continuous_id.prodMk continuous_const).continuousAt (x := a)).preimage_mem_nhds
      ((hf.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt one_ne_zero)
  exact hdiff.mono fun s hs ↦ (hasDerivAt_slice_right hs).deriv

end

end
