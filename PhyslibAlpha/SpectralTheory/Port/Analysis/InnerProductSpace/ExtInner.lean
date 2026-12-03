/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Krystian Nowakowski
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Extensionality for continuous linear maps via inner products

A continuous linear map between inner product spaces is determined by the inner products
`⟪x, A y⟫`.  Mathlib has `ext_inner_left`/`ext_inner_right` for *vectors* and
`LinearMap.ext_inner_map` for the polarisation form `⟪S x, x⟫ = ⟪T x, x⟫` of an endomorphism of a
complex space; the two-argument statement for a continuous linear map between possibly different
spaces, over an arbitrary `RCLike` field, is not recorded there.

## Main results

* `ContinuousLinearMap.ext_inner`

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/Analysis/InnerProductSpace/ExtInner.lean`, with the author's permission.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- A continuous linear map is determined by all of its inner products: if
`⟪x, A y⟫ = ⟪x, B y⟫` for every `y` in the domain and every `x` in the codomain, then `A = B`. -/
theorem ext_inner {A B : E →L[𝕜] F}
    (h : ∀ (x : F) (y : E), inner 𝕜 x (A y) = inner 𝕜 x (B y)) : A = B :=
  ContinuousLinearMap.ext fun y => ext_inner_left 𝕜 fun x => h x y

end ContinuousLinearMap

/-! ### The quadratic form controls the operator norm

On a complex inner product space the sesquilinear form of `T` is recovered from its quadratic
form by polarization (`ContinuousLinearMap.inner_apply_polarization`) and so
`‖T‖ ≤ 2 sup_{‖v‖ = 1} |⟪v, T v⟫|` (`ContinuousLinearMap.opNorm_le_two_mul_of_norm_inner_self_le`).
Moved here from the retired AIQ-style `ProjValMeasure/Integral` (c2353d3). -/

public section

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace ContinuousLinearMap

/-- Complex polarization of the sesquilinear form of `T` through its quadratic form
`v ↦ ⟪v, T v⟫`; `inner_map_polarization'` is the same identity for `⟪T x, y⟫`. -/
theorem inner_apply_polarization (T : H →L[ℂ] H) (x y : H) :
    ⟪x, T y⟫_ℂ = (⟪x + y, T (x + y)⟫_ℂ - ⟪x - y, T (x - y)⟫_ℂ
      - Complex.I * ⟪x + Complex.I • y, T (x + Complex.I • y)⟫_ℂ
      + Complex.I * ⟪x - Complex.I • y, T (x - Complex.I • y)⟫_ℂ) / 4 := by
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- On a complex inner product space, `‖⟪v, T v⟫‖ ≤ r ‖v‖ ^ 2` for all `v` gives
`‖T‖ ≤ 2 r`: polarization (`inner_apply_polarization`) and the parallelogram law bound
`‖⟪x, T y⟫‖` by `r (‖x‖ ^ 2 + ‖y‖ ^ 2)` and `x = T y / ‖T y‖` with `‖y‖ = 1` does the rest. -/
theorem opNorm_le_two_mul_of_norm_inner_self_le {T : H →L[ℂ] H} {r : ℝ} (hr : 0 ≤ r)
    (hT : ∀ v, ‖⟪v, T v⟫_ℂ‖ ≤ r * ‖v‖ ^ 2) : ‖T‖ ≤ 2 * r := by
  have hpol (x y : H) : ‖⟪x, T y⟫_ℂ‖ ≤ r * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have tri (a b c d : ℂ) : ‖(a - b - Complex.I * c + Complex.I * d) / 4‖ ≤
        (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) / 4 := by
      rw [norm_div, Complex.norm_ofNat]
      gcongr
      calc ‖a - b - Complex.I * c + Complex.I * d‖
          ≤ ‖a - b - Complex.I * c‖ + ‖Complex.I * d‖ := norm_add_le _ _
        _ ≤ ‖a - b‖ + ‖Complex.I * c‖ + ‖Complex.I * d‖ := by
          gcongr
          exact norm_sub_le _ _
        _ ≤ ‖a‖ + ‖b‖ + ‖Complex.I * c‖ + ‖Complex.I * d‖ := by
          gcongr
          exact norm_sub_le _ _
        _ = ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by simp
    have hIy : ‖Complex.I • y‖ = ‖y‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    have e1 : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      simpa only [sq] using parallelogram_law_with_norm ℂ x y
    have e2 : ‖x + Complex.I • y‖ ^ 2 + ‖x - Complex.I • y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      simpa only [sq, hIy] using parallelogram_law_with_norm ℂ x (Complex.I • y)
    rw [T.inner_apply_polarization]
    refine (tri _ _ _ _).trans ?_
    calc _ ≤ (r * ‖x + y‖ ^ 2 + r * ‖x - y‖ ^ 2 + r * ‖x + Complex.I • y‖ ^ 2
          + r * ‖x - Complex.I • y‖ ^ 2) / 4 := by gcongr <;> exact hT _
      _ = r * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by linear_combination (r / 4) * e1 + (r / 4) * e2
  refine T.opNorm_le_of_unit_norm (by positivity) fun y hy => ?_
  rcases eq_or_ne (T y) 0 with h0 | h0
  · rw [h0, norm_zero]
    positivity
  have hTy : 0 < ‖T y‖ := norm_pos_iff.2 h0
  have hx : ‖((‖T y‖ : ℂ)⁻¹ • T y)‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hTy.ne']
  have hxy : ⟪(‖T y‖ : ℂ)⁻¹ • T y, T y⟫_ℂ = ‖T y‖ := by
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
    simp [sq, hTy.ne']
  have := hpol ((‖T y‖ : ℂ)⁻¹ • T y) y
  rw [hxy, hx, hy, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at this
  linarith

end ContinuousLinearMap

end
