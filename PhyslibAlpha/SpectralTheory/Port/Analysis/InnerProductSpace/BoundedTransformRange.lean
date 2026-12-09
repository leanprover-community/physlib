/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.BoundedTransform

/-!
# `range (1 + T†T)^{-1/2} = D(T)`

Recover the domain of a closed operator from its resolvent.

## i. Overview

The positive square root of the von Neumann resolvent has range equal to the
operator domain.

## ii. Key results

- `ContinuousLinearMap.mem_range_adjoint_of_norm_inner_le` gives a criterion
  for the range of an adjoint.
- `LinearPMap.range_vonNeumannResolventSqrt` identifies the range with the operator domain.

## iii. Table of contents

- A. Range criterion for adjoints
- B. Range of the square root of the resolvent

## iv. References

* [N. Bourbaki, *Théories spectrales*, IV §5 no. 1 formula (1)][bourbaki2023spectral]
* [K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*,
  Lemma 5.8][schmudgen2012unbounded]

Ported from or4nge19/lgt-ym at `0671122046fa`,
`EuclideanQFT/ToMathlib/Analysis/InnerProductSpace/BoundedTransformRange.lean`, with the author's
permission.
-/

@[expose] public section

open ContinuousLinearMap
open scoped LinearPMap

/-! ## A. Range criterion for adjoints -/

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- A bound on the pairing by the image norm realizes the vector in the adjoint range. -/
lemma mem_range_adjoint_of_norm_inner_le (A : E →L[𝕜] F) (hA : Function.Injective A)
    {x : E} {M : ℝ} (h : ∀ y, ‖inner 𝕜 x y‖ ≤ M * ‖A y‖) :
    x ∈ LinearMap.range A.adjoint.toLinearMap := by
  let e := LinearEquiv.ofInjective A.toLinearMap hA
  let f := (innerSL 𝕜 x).toLinearMap.comp e.symm.toLinearMap
  have hf (w : LinearMap.range A.toLinearMap) : ‖f w‖ ≤ M * ‖w‖ := by
    obtain ⟨y, rfl⟩ := e.surjective w
    change ‖inner 𝕜 x (e.symm (e y))‖ ≤ M * ‖e y‖
    rw [e.symm_apply_apply]
    exact h y
  let g := f.mkContinuous M hf
  obtain ⟨G, hG, _⟩ := exists_extension_norm_eq _ g
  refine ⟨(InnerProductSpace.toDual 𝕜 F).symm G, ?_⟩
  apply ext_inner_right 𝕜
  intro y
  rw [coe_coe, adjoint_inner_left, InnerProductSpace.toDual_symm_apply]
  calc
    G (A y) = g (e y) := hG (e y)
    _ = inner 𝕜 x y := by
      change inner 𝕜 x (e.symm (e y)) = _
      rw [e.symm_apply_apply]

end ContinuousLinearMap

/-! ## B. Range of the square root of the resolvent -/

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →ₗ.[ℂ] H}

/-- `‖√B y‖² = re ⟪B y, y⟫`. -/
lemma norm_sq_vonNeumannResolventSqrt (hclosed : T.IsClosed) (hdense : Dense (T.domain : Set H))
    (y : H) :
    ‖vonNeumannResolventSqrt T y‖ ^ 2 = RCLike.re (inner ℂ (vonNeumannResolvent T y) y) := by
  have hsym : ∀ a b, inner ℂ (vonNeumannResolventSqrt T a) b
      = inner ℂ a (vonNeumannResolventSqrt T b) :=
    isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_vonNeumannResolventSqrt T)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hsym]
  have h : vonNeumannResolventSqrt T (vonNeumannResolventSqrt T y) = vonNeumannResolvent T y := by
    change (vonNeumannResolventSqrt T * vonNeumannResolventSqrt T) y = _
    rw [vonNeumannResolventSqrt_mul_self T hclosed hdense]
  have hBsym : ∀ a b, inner ℂ (vonNeumannResolvent T a) b = inner ℂ a (vonNeumannResolvent T b) :=
    isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_vonNeumannResolvent T hclosed hdense)
  rw [h, ← hBsym y y]

/-- The graph inequality: for `x ∈ D(T)`, `|⟪x, y⟫| ≤ √(‖x‖² + ‖T x‖²) · ‖√B y‖`.  Indeed
`⟪x, y⟫ = ⟪T x, T(B y)⟫ + ⟪x, B y⟫` and `‖T(By)‖² + ‖By‖² = re ⟪B y, y⟫ = ‖√B y‖²`. -/
lemma norm_inner_le_of_mem_domain (hclosed : T.IsClosed) (hdense : Dense (T.domain : Set H))
    (x : T.domain) (y : H) :
    ‖inner ℂ (x : H) y‖
      ≤ Real.sqrt (‖(x : H)‖ ^ 2 + ‖T x‖ ^ 2) * ‖vonNeumannResolventSqrt T y‖ := by
  obtain ⟨hz, hTz, hrel⟩ := vonNeumannResolvent_spec T hclosed hdense y
  have hfa := adjoint_isFormalAdjoint (T := T) hdense
  -- `⟪x, y⟫ = ⟪T x, T (B y)⟫ + ⟪x, B y⟫`
  have h1 : inner ℂ (x : H) y
      = inner ℂ (T x) (T ⟨vonNeumannResolvent T y, hz⟩)
        + inner ℂ (x : H) (vonNeumannResolvent T y) := by
    conv_lhs => rw [← hrel]
    rw [inner_add_right]
    congr 1
    rw [← inner_conj_symm, hfa ⟨_, hTz⟩ x, inner_conj_symm]
  -- `‖T (B y)‖² + ‖B y‖² = re ⟪B y, y⟫ = ‖√B y‖²`
  have h2 : ‖T ⟨vonNeumannResolvent T y, hz⟩‖ ^ 2 + ‖vonNeumannResolvent T y‖ ^ 2
      = ‖vonNeumannResolventSqrt T y‖ ^ 2 := by
    rw [norm_sq_vonNeumannResolventSqrt hclosed hdense]
    have h3 : inner ℂ (vonNeumannResolvent T y) (T† ⟨T ⟨vonNeumannResolvent T y, hz⟩, hTz⟩)
        = inner ℂ (T ⟨vonNeumannResolvent T y, hz⟩) (T ⟨vonNeumannResolvent T y, hz⟩) := by
      rw [← inner_conj_symm, hfa ⟨_, hTz⟩ ⟨_, hz⟩, inner_conj_symm]
    have key : inner ℂ (vonNeumannResolvent T y) y
        = inner ℂ (vonNeumannResolvent T y)
          (T† ⟨T ⟨vonNeumannResolvent T y, hz⟩, hTz⟩ + vonNeumannResolvent T y) := by
      congr 1
      exact hrel.symm
    rw [key, inner_add_right, h3, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [h1]
  calc ‖inner ℂ (T x) (T ⟨vonNeumannResolvent T y, hz⟩)
        + inner ℂ (x : H) (vonNeumannResolvent T y)‖
      ≤ ‖T x‖ * ‖T ⟨vonNeumannResolvent T y, hz⟩‖ + ‖(x : H)‖ * ‖vonNeumannResolvent T y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ Real.sqrt (‖(x : H)‖ ^ 2 + ‖T x‖ ^ 2)
          * Real.sqrt (‖T ⟨vonNeumannResolvent T y, hz⟩‖ ^ 2 + ‖vonNeumannResolvent T y‖ ^ 2) := by
        -- Cauchy–Schwarz in `ℝ²`
        have ha := norm_nonneg (x : H); have hb := norm_nonneg (T x)
        have hc := norm_nonneg (T ⟨vonNeumannResolvent T y, hz⟩)
        have hd := norm_nonneg (vonNeumannResolvent T y)
        rw [← Real.sqrt_mul (by positivity)]
        apply Real.le_sqrt_of_sq_le
        nlinarith [sq_nonneg (‖T x‖ * ‖vonNeumannResolvent T y‖
          - ‖(x : H)‖ * ‖T ⟨vonNeumannResolvent T y, hz⟩‖)]
    _ = _ := by rw [h2, Real.sqrt_sq (norm_nonneg _)]

/-- The range of the square root of the von Neumann resolvent is the operator domain. -/
lemma range_vonNeumannResolventSqrt (hclosed : T.IsClosed) (hdense : Dense (T.domain : Set H)) :
    LinearMap.range (vonNeumannResolventSqrt T : H →ₗ[ℂ] H) = T.domain := by
  let C := vonNeumannResolventSqrt T
  have hC : Function.Injective C := by
    intro x y heq
    apply vonNeumannResolvent_injective T hclosed hdense
    rw [← vonNeumannResolventSqrt_mul_self T hclosed hdense]
    exact congrArg C heq
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    exact (vonNeumannResolventSqrt_mem_domain_all T hclosed hdense y).choose
  · intro x hx
    have hr := C.mem_range_adjoint_of_norm_inner_le hC
      (norm_inner_le_of_mem_domain hclosed hdense ⟨x, hx⟩)
    rwa [← ContinuousLinearMap.star_eq_adjoint, (isSelfAdjoint_vonNeumannResolventSqrt T).star_eq]
      at hr

end LinearPMap
