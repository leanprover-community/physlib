/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# The continuous functional calculus through inner products

Mathlib's continuous functional calculus is available on `H →L[ℂ] H` for a complex Hilbert space
`H`: the `CStarAlgebra` instance is in `Mathlib/Analysis/CStarAlgebra/ContinuousLinearMap.lean`
and the calculus for normal elements in
`Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Basic.lean`.  What is not recorded is
the elementary bridge between the *order* on operators, which is how `cfc` states positivity and
*inner products*, which is how the spectral measure is built.

`ContinuousLinearMap.le_def` unfolds `0 ≤ T` to `IsSymmetric T` together with nonnegativity of
`T.reApplyInnerSelf`, so the bridge is short; but it is needed at every step of the passage from
the functional calculus to a projection-valued measure and stating it once keeps that passage
readable.

The second result is the reason it matters.  For self-adjoint `a` and a vector `x`, the map
`f ↦ ⟪x, cfc f a x⟫` is a *positive* linear functional on continuous functions on the spectrum.
Positivity is exactly the hypothesis of the Riesz--Markov--Kakutani theorem
(`MeasureTheory.rieszMeasure`), so this is what turns the functional calculus into the scalar
spectral measures `μ_x` and -- after polarisation -- into the complex measures `μ_{x,y}` whose
assembly is a projection-valued measure.

## Main results

* `ContinuousLinearMap.re_inner_nonneg_of_nonneg`
* `ContinuousLinearMap.re_inner_cfc_nonneg`

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/Analysis/InnerProductSpace/CfcPositive.lean`, with the author's permission.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A nonnegative operator has nonnegative diagonal inner products.  This is
`ContinuousLinearMap.le_def` read through `inner_re_symm`. -/
theorem re_inner_nonneg_of_nonneg [CompleteSpace H] {T : H →L[ℂ] H} (hT : 0 ≤ T) (x : H) :
    0 ≤ RCLike.re (inner ℂ x (T x)) := by
  rw [ContinuousLinearMap.le_def] at hT
  simpa [ContinuousLinearMap.reApplyInnerSelf, inner_re_symm] using hT.2 x

variable [CompleteSpace H]

/-- The positive functional behind the spectral measure.  For a self-adjoint operator `a` and
a vector `x`, the map `f ↦ ⟪x, cfc f a x⟫` sends functions nonnegative on `_root_.spectrum ℝ a` to
nonnegative reals.

This is the positivity hypothesis of Riesz--Markov--Kakutani and so the point at which mathlib's
continuous functional calculus produces the scalar spectral measure of `a` at `x`. -/
theorem re_inner_cfc_nonneg {a : H →L[ℂ] H} (f : ℝ → ℝ)
    (hf : ∀ t ∈ _root_.spectrum ℝ a, 0 ≤ f t) (x : H) :
    0 ≤ RCLike.re (inner ℂ x (cfc f a x)) :=
  re_inner_nonneg_of_nonneg (cfc_nonneg hf) x


/-- A positive operator vanishes where its diagonal vanishes (pointwise Cauchy--Schwarz):
if `T` is positive and `re ⟪T x, x⟫ = 0`, then `T x = 0`.

For every `y` and real `t`, `0 ≤ re ⟪T (x + t·y), x + t·y⟫ = 2t·re ⟪T x, y⟫ + t²·re ⟪T y, y⟫`,
so the discriminant condition forces `re ⟪T x, y⟫ = 0`; applying this to `I • y` kills the
imaginary part and `y := T x` finishes.  No completeness, no functional calculus, any `RCLike`
field.  This is the pointwise companion of `LinearMap.IsSymmetric.inner_map_self_eq_zero`. -/
theorem _root_.LinearMap.IsPositive.apply_eq_zero_of_re_inner_eq_zero
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {T : E →ₗ[𝕜] E} (hT : T.IsPositive) {x : E}
    (hx : RCLike.re (inner 𝕜 (T x) x) = 0) : T x = 0 := by
  have hsymm := hT.isSymmetric
  have expand : ∀ (y : E) (t : ℝ),
      RCLike.re (inner 𝕜 (T (x + (t : 𝕜) • y)) (x + (t : 𝕜) • y))
        = 2 * RCLike.re (inner 𝕜 (T x) y) * t + RCLike.re (inner 𝕜 (T y) y) * (t * t) := by
    intro y t
    have hyx : RCLike.re (inner 𝕜 (T y) x) = RCLike.re (inner 𝕜 (T x) y) := by
      rw [hsymm y x, ← inner_conj_symm, RCLike.conj_re]
    simp only [map_add, map_smul, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
      RCLike.re_ofReal_mul]
    rw [hx, hyx]; ring
  have key : ∀ y : E, RCLike.re (inner 𝕜 (T x) y) = 0 := by
    intro y
    have hq : ∀ t : ℝ, 0 ≤ RCLike.re (inner 𝕜 (T y) y) * (t * t)
        + (2 * RCLike.re (inner 𝕜 (T x) y)) * t + 0 := by
      intro t
      have h0 := hT.2 (x + (t : 𝕜) • y)
      rw [expand y t] at h0
      linarith
    have hd := discrim_le_zero hq
    simp only [discrim] at hd
    nlinarith [hd]
  have hall : ∀ y : E, (inner 𝕜 (T x) y : 𝕜) = 0 := by
    intro y
    have h1 := key y
    have h2 := key ((RCLike.I : 𝕜) • y)
    rw [inner_smul_right, RCLike.mul_re, RCLike.I_re] at h2
    have him : RCLike.im (inner 𝕜 (T x) y : 𝕜) = 0 := by
      rcases @RCLike.I_eq_zero_or_im_I_eq_one 𝕜 _ with hI | hI
      · exact RCLike.im_eq_zero hI _
      · rw [hI] at h2; simpa using h2
    exact RCLike.ext (by simpa using h1) (by simpa using him)
  exact inner_self_eq_zero.mp (hall (T x))

omit [CompleteSpace H] in
/-- The operator-order form on Hilbert space: a nonnegative `P : H →L[ℂ] H` vanishes at `x` as
soon as `re ⟪x, P x⟫ = 0`. -/
theorem apply_eq_zero_of_re_inner_eq_zero {P : H →L[ℂ] H} (hP : 0 ≤ P) (x : H)
    (h : RCLike.re (inner ℂ x (P x)) = 0) : P x = 0 := by
  have hpos : (P : H →ₗ[ℂ] H).IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff P).mpr
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hP)
  exact hpos.apply_eq_zero_of_re_inner_eq_zero (by rw [← inner_re_symm]; exact h)

end ContinuousLinearMap
