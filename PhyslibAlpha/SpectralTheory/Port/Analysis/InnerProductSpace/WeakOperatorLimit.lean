/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Weak-operator limits of norm-bounded families

Construct weak operator limits from diagonal coefficients.

## i. Overview

Limits of diagonal matrix coefficients determine a weak operator limit by
polarization for uniformly bounded operators.

## ii. Key results

- `ContinuousLinearMap.exists_tendsto_inner_of_norm_le` obtains a weak limit
  from bounded diagonal data.

## iii. Table of contents

- A. Limits of matrix coefficients

## iv. References

Ported from or4nge19/lgt-ym at `0671122046fa`,
`EuclideanQFT/ToMathlib/Analysis/InnerProductSpace/WeakOperatorLimit.lean`, with the author's
permission.
-/

@[expose] public section

open Filter Topology Set TopologicalSpace
open scoped InnerProductSpace

/-! ## A. Limits of matrix coefficients -/


namespace ContinuousLinearMap

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Weak-operator limits of norm-bounded families exist: if `‖T i‖ ≤ C` eventually and every
matrix coefficient `⟪T i x, y⟫` converges, then there is an operator `S` with `‖S‖ ≤ C` and
`⟪T i x, y⟫ → ⟪S x, y⟫` for all `x, y`.

The limit coefficients form a bounded sesquilinear map and the native Riesz isometry
`InnerProductSpace.toDual` turns it into the operator. The norm bound comes from
`‖S x‖² = ⟪S x, S x⟫ ≤ C ‖x‖ ‖S x‖`. -/
lemma exists_tendsto_inner_of_norm_le {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {l : Filter ι} [l.NeBot]
    {T : ι → E →L[𝕜] H} {C : ℝ} (hC : ∀ᶠ i in l, ‖T i‖ ≤ C)
    (h : ∀ (x : E) (y : H), ∃ c : 𝕜, Tendsto (fun i => inner 𝕜 (T i x) y) l (𝓝 c)) :
    ∃ S : E →L[𝕜] H, ‖S‖ ≤ C ∧
      ∀ x y, Tendsto (fun i => inner 𝕜 (T i x) y) l (𝓝 (inner 𝕜 (S x) y)) := by
  choose c hc using h
  have hC0 : 0 ≤ C := by
    obtain ⟨i, hi⟩ := hC.exists
    exact (norm_nonneg _).trans hi
  have hbound : ∀ x y, ‖c x y‖ ≤ C * ‖x‖ * ‖y‖ := by
    intro x y
    refine le_of_tendsto (hc x y).norm ?_
    filter_upwards [hC] with i hi
    calc ‖inner 𝕜 (T i x) y‖ ≤ ‖T i x‖ * ‖y‖ := norm_inner_le_norm _ _
      _ ≤ ‖T i‖ * ‖x‖ * ‖y‖ := by gcongr; exact le_opNorm _ _
      _ ≤ C * ‖x‖ * ‖y‖ := by gcongr
  let B : E →ₗ⋆[𝕜] H →ₗ[𝕜] 𝕜 := LinearMap.mk₂'ₛₗ (starRingEnd 𝕜) (RingHom.id 𝕜) c
    (fun x₁ x₂ y => tendsto_nhds_unique (hc (x₁ + x₂) y)
      (by simpa only [map_add, inner_add_left] using (hc x₁ y).add (hc x₂ y)))
    (fun r x y => tendsto_nhds_unique (hc (r • x) y)
      (by simpa only [map_smul, inner_smul_left, smul_eq_mul] using
        (hc x y).const_mul (starRingEnd 𝕜 r)))
    (fun x y₁ y₂ => tendsto_nhds_unique (hc x (y₁ + y₂))
      (by simpa only [inner_add_right] using (hc x y₁).add (hc x y₂)))
    (fun r x y => tendsto_nhds_unique (hc x (r • y))
      (by simpa only [inner_smul_right, smul_eq_mul, RingHom.id_apply] using
        (hc x y).const_mul r))
  let Bc : E →L⋆[𝕜] H →L[𝕜] 𝕜 := LinearMap.mkContinuous₂ B C hbound
  let S : E →L[𝕜] H :=
    (InnerProductSpace.toDual 𝕜 H).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp Bc
  have hSx (x : E) (y : H) : inner 𝕜 (S x) y = c x y := by
    change inner 𝕜 ((InnerProductSpace.toDual 𝕜 H).symm (Bc x)) y = c x y
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  refine ⟨S, ?_, fun x y => ?_⟩
  · refine opNorm_le_bound _ hC0 fun x => ?_
    set Sx := S x
    rcases eq_or_ne ‖Sx‖ 0 with h0 | h0
    · rw [h0]; positivity
    · have h1 : ‖Sx‖ ^ 2 = ‖inner 𝕜 Sx Sx‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
      have h2 : ‖inner 𝕜 Sx Sx‖ ≤ C * ‖x‖ * ‖Sx‖ := by rw [hSx]; exact hbound x Sx
      have h3 : ‖Sx‖ * ‖Sx‖ ≤ (C * ‖x‖) * ‖Sx‖ := by nlinarith [h1, h2]
      exact le_of_mul_le_mul_right h3 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  · rw [hSx]
    exact hc x y

/-- A weak-operator limit of self-adjoint operators is self-adjoint. -/
lemma isSelfAdjoint_of_tendsto_inner {ι : Type*} {l : Filter ι} [l.NeBot]
    {T : ι → H →L[𝕜] H} (hT : ∀ i, IsSelfAdjoint (T i)) {S : H →L[𝕜] H}
    (h : ∀ x y, Tendsto (fun i => inner 𝕜 (T i x) y) l (𝓝 (inner 𝕜 (S x) y))) :
    IsSelfAdjoint S := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro x y
  refine tendsto_nhds_unique (h x y) ?_
  have := h y x
  have hconj : (fun i => inner 𝕜 (T i x) y) = fun i => inner 𝕜 x (T i y) := by
    funext i
    exact (hT i).isSymmetric x y
  rw [hconj]
  have h2 := (RCLike.continuous_conj.tendsto _).comp this
  simp only [Function.comp_def, inner_conj_symm] at h2
  exact h2

/-- Polarisation: over `ℂ`, convergence of the quadratic forms `⟪T i x, x⟫` for every `x`
already gives convergence of all matrix coefficients, hence a weak-operator limit. -/
lemma exists_tendsto_inner_of_norm_le_of_tendsto_inner_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} {l : Filter ι} [l.NeBot]
    {T : ι → H →L[ℂ] H} {C : ℝ} (hC : ∀ᶠ i in l, ‖T i‖ ≤ C)
    (h : ∀ x : H, ∃ c : ℂ, Tendsto (fun i => inner ℂ (T i x) x) l (𝓝 c)) :
    ∃ S : H →L[ℂ] H, ‖S‖ ≤ C ∧
      ∀ x y, Tendsto (fun i => inner ℂ (T i x) y) l (𝓝 (inner ℂ (S x) y)) := by
  refine exists_tendsto_inner_of_norm_le hC fun y x => ?_
  choose c hc using h
  refine ⟨(c (x + y) - c (x - y) + Complex.I * c (x + Complex.I • y)
    - Complex.I * c (x - Complex.I • y)) / 4, ?_⟩
  have hpol : ∀ i, inner ℂ (T i y) x
      = (inner ℂ (T i (x + y)) (x + y) - inner ℂ (T i (x - y)) (x - y)
      + Complex.I * inner ℂ (T i (x + Complex.I • y)) (x + Complex.I • y)
      - Complex.I * inner ℂ (T i (x - Complex.I • y)) (x - Complex.I • y)) / 4 :=
    fun i => inner_map_polarization (T i : H →ₗ[ℂ] H) x y
  simp_rw [hpol]
  exact ((((hc _).sub (hc _)).add ((hc _).const_mul _)).sub ((hc _).const_mul _)).div_const _

end ContinuousLinearMap
