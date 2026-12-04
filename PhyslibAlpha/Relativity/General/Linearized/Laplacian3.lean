/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Physlib.SpaceAndTime.Space.Derivatives.Laplacian
public import PhyslibAlpha.Relativity.Metrics.CoordinateMetric
import Mathlib.Tactic.Ring

/-!

# Three-dimensional spatial Laplacian on spacetime coordinates

The spatial Laplacian `∇² Φ = ∂₁² Φ + ∂₂² Φ + ∂₃² Φ` and its bridge to `Space.laplacian`.

## i. Overview

For static weak-field sources on four-dimensional spacetime coordinates `(x₀, x₁, x₂, x₃)`, the
flat spatial Laplacian `laplacian3 Φ x` sums the second partial derivatives along the spatial
coordinates `1, 2, 3`. This module introduces the constant-time slice embedding
`spatialSliceEmbedding t s = ![t, s 0, s 1, s 2]`, proves the first-derivative chain rule
`spaceDeriv_comp_spatialSliceEmbedding`, and deduces `laplacian3_eq_space_laplacian`, equating
`laplacian3` to `Space.laplacian` on the constant-time slice `x 0` for every `C²` potential `Φ`.

## ii. Key results

- `laplacian3` : spatial Laplacian `∂₁² Φ + ∂₂² Φ + ∂₃² Φ` on `Fin 4 → ℝ`.
- `spatialSliceEmbedding`, `spaceDeriv_comp_spatialSliceEmbedding` : constant-time spatial slice
  embedding and first-derivative bridge to `Space.deriv`.
- `laplacian3_eq_space_laplacian` : identification with `Space.laplacian` on spatial slices.

## iii. Table of contents

- A. Spatial Laplacian and `Space.laplacian` bridge

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 18.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 6
  (https://arxiv.org/pdf/gr-qc/9712019#page=144). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity.Metrics

namespace GeneralRelativity.Linearized

open CoordinateCurvature

/-!

## A. Spatial Laplacian and `Space.laplacian` bridge

The spatial part `∂₁² + ∂₂² + ∂₃²` of the Minkowski d'Alembertian restricts on each constant-time
slice to the Euclidean Laplacian `Space.laplacian` in `Physlib`.

-/

/-- Three-dimensional spatial Laplacian `∇² Φ = ∂₁² Φ + ∂₂² Φ + ∂₃² Φ`. -/
noncomputable def laplacian3 (Φ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  CoordinateCurvature.coordDeriv 1 (CoordinateCurvature.coordDeriv 1 Φ) x +
      CoordinateCurvature.coordDeriv 2 (CoordinateCurvature.coordDeriv 2 Φ) x +
    CoordinateCurvature.coordDeriv 3 (CoordinateCurvature.coordDeriv 3 Φ) x

/-- Embedding of a three-dimensional `Space 3` point `s` into spacetime coordinates at fixed time
slice `t`, sending `s ↦ (t, s₀, s₁, s₂)`. -/
def spatialSliceEmbedding (t : ℝ) (s : Space 3) : Fin 4 → ℝ :=
  ![t, s 0, s 1, s 2]

private noncomputable def spatialSliceLinearMap : Space 3 →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun s => ![0, s 0, s 1, s 2]
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun c a => by ext i; fin_cases i <;> simp }

private lemma spatialSliceEmbedding_eq_add (t : ℝ) (s : Space 3) :
    spatialSliceEmbedding t s = ![t, 0, 0, 0] + spatialSliceLinearMap s := by
  ext i
  fin_cases i <;> simp [spatialSliceEmbedding, spatialSliceLinearMap]

private lemma spatialSliceLinearMap_basis (k : Fin 3) :
    spatialSliceLinearMap (Space.basis k) = Pi.single k.succ 1 := by
  ext i
  fin_cases k <;> fin_cases i <;> simp [spatialSliceLinearMap, Space.basis_apply]

/-- First-derivative chain rule relating `Space.deriv` along `spatialSliceEmbedding t` to the
spacetime coordinate partial derivative `CoordinateCurvature.coordDeriv k.succ`. -/
lemma spaceDeriv_comp_spatialSliceEmbedding (g : (Fin 4 → ℝ) → ℝ) (t : ℝ) (s : Space 3)
    (k : Fin 3) (hg : DifferentiableAt ℝ g (spatialSliceEmbedding t s)) :
    Space.deriv k (fun u => g (spatialSliceEmbedding t u)) s =
      CoordinateCurvature.coordDeriv k.succ g (spatialSliceEmbedding t s) := by
  have hfun : (fun u => g (spatialSliceEmbedding t u)) =
      fun u => g (![t, 0, 0, 0] + spatialSliceLinearMap u) :=
    funext fun u => congrArg g (spatialSliceEmbedding_eq_add t u)
  have hf_deriv : HasFDerivAt (fun u => ![t, 0, 0, 0] + spatialSliceLinearMap u)
      spatialSliceLinearMap s :=
    ((hasFDerivAt_const ![t, 0, 0, 0] s).add spatialSliceLinearMap.hasFDerivAt).congr_fderiv
      (by simp)
  have hg' : DifferentiableAt ℝ g (![t, 0, 0, 0] + spatialSliceLinearMap s) :=
    spatialSliceEmbedding_eq_add t s ▸ hg
  have hcomp : HasFDerivAt (fun u => g (![t, 0, 0, 0] + spatialSliceLinearMap u))
      ((fderiv ℝ g (![t, 0, 0, 0] + spatialSliceLinearMap s)).comp spatialSliceLinearMap) s :=
    hg'.hasFDerivAt.comp s hf_deriv
  rw [hfun, Space.deriv_eq_fderiv_basis, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    spatialSliceLinearMap_basis k, ← spatialSliceEmbedding_eq_add t s,
        CoordinateCurvature.coordDeriv_eq_fderiv hg]

/-- `laplacian3 Φ x` coincides with `Space.laplacian` on the constant-time spatial slice at
`x 0`. -/
lemma laplacian3_eq_space_laplacian (Φ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (hΦ : ContDiffAt ℝ 2 Φ x) :
    laplacian3 Φ x =
      Space.laplacian (fun s : Space 3 => Φ (spatialSliceEmbedding (x 0) s))
        ⟨![x 1, x 2, x 3]⟩ := by
  let s₀ : Space 3 := ⟨![x 1, x 2, x 3]⟩
  have hfs0 : spatialSliceEmbedding (x 0) s₀ = x := by
    ext i; fin_cases i <;> rfl
  have hf_cont : Continuous (spatialSliceEmbedding (x 0)) := by
    have heq : spatialSliceEmbedding (x 0) = fun s => ![x 0, 0, 0, 0] + spatialSliceLinearMap s :=
      funext (spatialSliceEmbedding_eq_add (x 0))
    rw [heq]
    exact continuous_const.add spatialSliceLinearMap.continuous
  have hf_tend : Filter.Tendsto (spatialSliceEmbedding (x 0)) (nhds s₀) (nhds x) := by
    rw [← hfs0]
    exact hf_cont.continuousAt.tendsto
  have hs_nhds : ∀ᶠ s in nhds s₀, ContDiffAt ℝ 2 Φ (spatialSliceEmbedding (x 0) s) :=
    Filter.Tendsto.eventually hf_tend (hΦ.eventually (by simp))
  have hΦs0 : ContDiffAt ℝ 2 Φ (spatialSliceEmbedding (x 0) s₀) := hfs0.symm ▸ hΦ
  have h_snd : ∀ k : Fin 3,
      Space.deriv k (Space.deriv k (fun u : Space 3 => Φ (spatialSliceEmbedding (x 0) u))) s₀ =
        CoordinateCurvature.coordDeriv k.succ (CoordinateCurvature.coordDeriv k.succ Φ) x := by
    intro k
    have hev : Space.deriv k (fun u => Φ (spatialSliceEmbedding (x 0) u)) =ᶠ[nhds s₀]
        fun u => CoordinateCurvature.coordDeriv k.succ Φ (spatialSliceEmbedding (x 0) u) := by
      filter_upwards [hs_nhds] with u hu
      exact spaceDeriv_comp_spatialSliceEmbedding Φ (x 0) u k (hu.differentiableAt (by norm_num))
    rw [Space.deriv_eq_fderiv_basis, hev.fderiv_eq, ← Space.deriv_eq_fderiv_basis,
      spaceDeriv_comp_spatialSliceEmbedding (CoordinateCurvature.coordDeriv k.succ Φ) (x 0) s₀ k
        (CoordinateCurvature.coordDeriv_differentiableAt k.succ hΦs0), hfs0]
  rw [congrFun (Space.laplacian_eq_sum_snd_deriv
    (fun s => Φ (spatialSliceEmbedding (x 0) s))) s₀, Fin.sum_univ_three,
    h_snd 0, h_snd 1, h_snd 2]
  simp only [laplacian3, Fin.succ_zero_eq_one]
  rfl

end GeneralRelativity.Linearized
