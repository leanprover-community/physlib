/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.SpectralTheory.Port.Analysis.InnerProductSpace.CfcPositive
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Scalar spectral measures of a representation of `C(X)`

For a unital ⋆-representation `Φ : C(X, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H)` of the real continuous
functions on a compact metric space and a vector `x`, the positive functional `f ↦ ⟪x, Φ f x⟫`
is represented by a finite Borel measure `Φ.spectralMeasure x` on `X` (Riesz–Markov–Kakutani):

  `∫ f dμ_x = ⟪x, Φ f x⟫` for continuous `f`.

This is the scalar spectral measure of `x`.

## Main declarations

* `StarAlgHom.spectralFunctional`, `StarAlgHom.spectralMeasure`
* `StarAlgHom.apply_nonneg`, `StarAlgHom.integral_spectralMeasure`
* `StarAlgHom.spectralMeasure_comp`: the change of measure principle

## References

* [N. Bourbaki, *Théories spectrales*, IV §5 Def. 4][bourbaki2023spectral]
* [W. Rudin, *Functional Analysis*, 12.17 and 13.28][rudin1991functional]

Ported from or4nge19/lgt-ym at `0671122046fa`, `EuclideanQFT/ToMathlib/Analysis/InnerProductSpace/SpectralMeasure.lean`, with the author's permission.
-/

@[expose] public section

open MeasureTheory CompactlySupported CompactlySupportedContinuousMap

namespace StarAlgHom

section Positivity

variable {X : Type*} [TopologicalSpace X] {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]

/-- Every value of a ⋆-homomorphism from `C(X, ℝ)` is self-adjoint. -/
theorem isSelfAdjoint_apply (Φ : C(X, ℝ) →⋆ₐ[ℝ] A) (f : C(X, ℝ)) : IsSelfAdjoint (Φ f) := by
  rw [IsSelfAdjoint, ← map_star, star_trivial]

/-- A ⋆-homomorphism from `C(X, ℝ)` into a star-ordered ring is positive: `f = √f · √f`, so
`Φ f = (Φ √f)⋆ (Φ √f)`. -/
theorem apply_nonneg [PartialOrder A] [StarOrderedRing A] (Φ : C(X, ℝ) →⋆ₐ[ℝ] A) {f : C(X, ℝ)}
    (hf : 0 ≤ f) : 0 ≤ Φ f := by
  let g : C(X, ℝ) := ⟨fun x => Real.sqrt (f x), f.continuous.sqrt⟩
  have hg : g * g = f := by
    ext x
    exact Real.mul_self_sqrt (hf x)
  rw [← hg, map_mul]
  nth_rw 1 [← (Φ.isSelfAdjoint_apply g).star_eq]
  exact star_mul_self_nonneg (Φ g)

end Positivity

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (Φ : C(X, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H))

/-- The positive linear functional `f ↦ ⟪x, Φ f x⟫` on the continuous functions on `X`. -/
noncomputable def spectralFunctional (x : H) : C_c(X, ℝ) →ₚ[ℝ] ℝ where
  toFun f := RCLike.re (inner ℂ x (Φ (continuousMapEquiv.symm f) x))
  map_add' f g := by
    have : (continuousMapEquiv.symm (f + g) : C(X, ℝ))
        = continuousMapEquiv.symm f + continuousMapEquiv.symm g := rfl
    rw [this, map_add]
    simp [inner_add_right]
  map_smul' r f := by
    have : (continuousMapEquiv.symm (r • f) : C(X, ℝ)) = r • continuousMapEquiv.symm f := rfl
    rw [this, map_smul, _root_.smul_apply, ← IsScalarTower.algebraMap_smul ℂ r,
      inner_smul_right, RingHom.id_apply, smul_eq_mul]
    simp [Complex.ofReal_re, RCLike.mul_re]
  monotone' f g hfg := by
    have hle : Φ (continuousMapEquiv.symm f) ≤ Φ (continuousMapEquiv.symm g) := by
      rw [← sub_nonneg, ← map_sub]
      exact Φ.apply_nonneg (sub_nonneg.mpr hfg)
    have := ContinuousLinearMap.re_inner_nonneg_of_nonneg (sub_nonneg.mpr hle) x
    simpa [_root_.sub_apply, inner_sub_right, sub_nonneg] using this

/-- The scalar spectral measure of the representation `Φ` at the vector `x`, from Riesz–Markov. -/
noncomputable def spectralMeasure (x : H) : Measure X :=
  RealRMK.rieszMeasure (Φ.spectralFunctional x)

instance (x : H) : IsFiniteMeasure (Φ.spectralMeasure x) := by
  unfold spectralMeasure; infer_instance

/-- The defining property: integrating a continuous function against the scalar spectral
measure is applying the representation and pairing with `x`. -/
theorem integral_spectralMeasure (x : H) (f : C_c(X, ℝ)) :
    ∫ t, f t ∂(Φ.spectralMeasure x) = RCLike.re (inner ℂ x (Φ (continuousMapEquiv.symm f) x)) :=
  RealRMK.integral_rieszMeasure _ f

/-- `integral_spectralMeasure` phrased on `C(X, ℝ)`, where the representation actually lives. -/
theorem integral_spectralMeasure' (x : H) (f : C(X, ℝ)) :
    ∫ t, f t ∂(Φ.spectralMeasure x) = RCLike.re (inner ℂ x (Φ f x)) := by
  simpa using Φ.integral_spectralMeasure x (continuousMapEquiv f)

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The change of measure principle on scalar spectral measures: precomposing a representation
with `e` pushes every scalar spectral measure forward along `e`.

This is the scalar half of [W. Rudin, *Functional Analysis*, Thm. 13.28][rudin1991functional]
(`E'(ω') = E(e⁻¹ ω')`); the other half — `∫ f dE' = ∫ f ∘ e dE` — is then `integral_map`. -/
theorem spectralMeasure_comp (e : C(X, Y)) (x : H) :
    (Φ.comp (e.compStarAlgHom' ℝ ℝ)).spectralMeasure x = (Φ.spectralMeasure x).map e := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have h₁ : ∫ y, f y ∂((Φ.comp (e.compStarAlgHom' ℝ ℝ)).spectralMeasure x)
      = RCLike.re (inner ℂ x (Φ (f.toContinuousMap.comp e) x)) :=
    integral_spectralMeasure' _ x f.toContinuousMap
  have h₂ : ∫ y, f y ∂((Φ.spectralMeasure x).map e)
      = RCLike.re (inner ℂ x (Φ (f.toContinuousMap.comp e) x)) := by
    rw [integral_map e.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    exact integral_spectralMeasure' Φ x (f.toContinuousMap.comp e)
  rw [h₁, h₂]

end StarAlgHom
