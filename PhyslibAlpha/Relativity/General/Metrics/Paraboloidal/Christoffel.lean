/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Paraboloidal.Derivatives
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Christoffel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Christoffel symbols of the static paraboloidal metric

The ten nonvanishing Levi-Civita symbols of `g = -f(σ) dt² + f(σ)⁻¹ dσ² + (σ² + τ²) dτ² +
σ²τ² dφ²`, in closed form.

## i. Overview

The metric is diagonal, so the contraction in `Γ^k_{ij} = ½ g^{kl}(∂_i g_{jl} + ∂_j g_{il} -
∂_l g_{ij})` keeps only the term `l = k`. The static pair behaves as in every chart of the family,
and the angular symbols are half-log-derivatives of the two polynomial scales
`A² = σ² + τ²` and `B² = σ²τ²`: `Γ^τ_{στ} = ½ ∂_σ log A² = σ/A²`, `Γ^τ_{ττ} = ½ ∂_τ log A² = τ/A²`,
`Γ^φ_{στ} = ½ ∂_σ log B² = 1/σ`, `Γ^φ_{τφ} = ½ ∂_τ log B² = 1/τ`, together with
`Γ^τ_{φφ} = -½ (B²/A²) ∂_τ log B²` and the two with an upper radial index, `Γ^σ_{ττ}` and
`Γ^σ_{φφ}`.

The two `1/σ` and `1/τ` symbols are recorded as `στ²/B²` and `σ²τ/B²` rather than reduced, so that
no nonzero hypothesis is needed and the form matches the curvature components.

## ii. Key results

- `ParaboloidalMetric.christoffel_eq_diag`, `deriv_gComp_zero` : the reduction the proofs use.
- `ParaboloidalMetric.christoffel_ttsigma`, `christoffel_sigmatt`,
  `christoffel_sigmasigmasigma` : the static pair.
- `ParaboloidalMetric.christoffel_tausigmatau`, `christoffel_tautautau` : `σ/A²` and `τ/A²`.
- `ParaboloidalMetric.christoffel_phisigmaphi`, `christoffel_phitauphi` : `στ²/B²` and `σ²τ/B²`.
- `ParaboloidalMetric.christoffel_tauphiphi` : `-σ²τ/A²`.
- `ParaboloidalMetric.christoffel_sigmatautau`, `christoffel_sigmaphiphi` : `-fσ` and `-fστ²`.
- `ParaboloidalMetric.christoffel_phisigmaphi_eq_inv`, `christoffel_phitauphi_eq_inv` : the axial
  symbols as `1/σ` and `1/τ` on the regular chart.

## iii. Table of contents

- A. The diagonal reduction and the static pair
- B. The angular symbols
- C. The axial symbols
- D. The axial symbols as reciprocals

## iv. References

* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
  [ref: morse_feshbach_1953]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Paraboloidal

namespace ParaboloidalMetric

/-!

## A. The diagonal reduction and the static pair

-/

/-- The contraction of the Christoffel formula collapses to the diagonal term. -/
lemma christoffel_eq_diag (S : ParaboloidalMetric) (x : SpaceTime 3) (k i j : Fin 1 ⊕ Fin 3) :
    S.toCoordinateMetric.christoffel x k i j =
      (1 / 2) * (S.ginvComp x k k *
        (∂_ i (fun y => S.gComp y j k) x + ∂_ j (fun y => S.gComp y i k) x
          - ∂_ k (fun y => S.gComp y i j) x)) := by
  have hdiag : ∀ l : Fin 1 ⊕ Fin 3, l ≠ k → S.toCoordinateMetric.ginvComp x k l = 0 := by
    intro l hl
    simpa only [toCoordinateMetric_ginvComp] using ginvComp_off S x (Ne.symm hl)
  simpa only [toCoordinateMetric_gComp, toCoordinateMetric_ginvComp] using
    CoordinateMetric.christoffel_diag (C := S.toCoordinateMetric) x k i j hdiag

/-- An off-diagonal component has vanishing derivative. -/
lemma deriv_gComp_zero (S : ParaboloidalMetric) (x : SpaceTime 3) (a b : Fin 1 ⊕ Fin 3)
    (μ : Fin 1 ⊕ Fin 3) (h : a ≠ b) :
    ∂_ μ (fun y : SpaceTime 3 => S.gComp y a b) x = 0 := by
  rw [SpaceTime.deriv_congr_nhds μ (Filter.Eventually.of_forall fun y => gComp_off S y h)]
  exact SpaceTime.deriv_const_at μ 0 x

/-- `Γ^t_{tσ} = f'/(2f)`. -/
lemma christoffel_ttsigma (S : ParaboloidalMetric) (x : SpaceTime 3) (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) :
    S.toCoordinateMetric.christoffel x (Sum.inl i) (Sum.inl i) (Sum.inr 0) =
      deriv S.metricFn (radialCoord x) / (2 * S.metricFn (radialCoord x)) := by
  rw [christoffel_eq_diag S x (Sum.inl i) (Sum.inl i) (Sum.inr 0)]
  simp only [deriv_gComp_tt_radial (x := x) S i hf,
    deriv_gComp_zero S x (Sum.inr 0) (Sum.inl i) (Sum.inl i) (by simp),
    deriv_gComp_zero S x (Sum.inl i) (Sum.inr 0) (Sum.inl i) (by simp), ginvComp_tt]
  field_simp
  ring

/-- `Γ^σ_{tt} = f f'/2`. -/
lemma christoffel_sigmatt (S : ParaboloidalMetric) (x : SpaceTime 3) (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.christoffel x (Sum.inr 0) (Sum.inl i) (Sum.inl i) =
      S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) / 2 := by
  rw [christoffel_eq_diag S x (Sum.inr 0) (Sum.inl i) (Sum.inl i)]
  simp only [deriv_gComp_tt_radial (x := x) S i hf,
    deriv_gComp_zero S x (Sum.inl i) (Sum.inr 0) (Sum.inl i) (by simp), ginvComp_sigmasigma]
  ring

/-- `Γ^σ_{σσ} = -f'/(2f)`. -/
lemma christoffel_sigmasigmasigma (S : ParaboloidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) :
    S.toCoordinateMetric.christoffel x (Sum.inr 0) (Sum.inr 0) (Sum.inr 0) =
      -(deriv S.metricFn (radialCoord x)) / (2 * S.metricFn (radialCoord x)) := by
  rw [christoffel_eq_diag S x (Sum.inr 0) (Sum.inr 0) (Sum.inr 0)]
  simp only [deriv_gComp_sigmasigma_radial (x := x) S hf hf0, ginvComp_sigmasigma]
  field_simp
  ring

/-!

## B. The angular symbols

-/

/-- `Γ^τ_{στ} = σ/A²`. -/
lemma christoffel_tausigmatau (S : ParaboloidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.christoffel x (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) =
      radialCoord x / S.scale x := by
  rw [christoffel_eq_diag S x (Sum.inr 1) (Sum.inr 0) (Sum.inr 1)]
  simp only [deriv_gComp_tautau_radial S x,
    deriv_gComp_zero S x (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) (by simp), ginvComp_tautau]
  ring

/-- `Γ^τ_{ττ} = τ/A²`. -/
lemma christoffel_tautautau (S : ParaboloidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.christoffel x (Sum.inr 1) (Sum.inr 1) (Sum.inr 1) =
      polarAngle x / S.scale x := by
  rw [christoffel_eq_diag S x (Sum.inr 1) (Sum.inr 1) (Sum.inr 1)]
  simp only [deriv_gComp_tautau_polar S x, ginvComp_tautau]
  ring

/-- `Γ^τ_{φφ} = -σ²τ/A²`. -/
lemma christoffel_tauphiphi (S : ParaboloidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.christoffel x (Sum.inr 1) (Sum.inr 2) (Sum.inr 2) =
      -(radialCoord x ^ 2 * polarAngle x / S.scale x) := by
  rw [christoffel_eq_diag S x (Sum.inr 1) (Sum.inr 2) (Sum.inr 2)]
  simp only [deriv_gComp_phiphi_polar S x,
    deriv_gComp_zero S x (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) (by simp), ginvComp_tautau]
  ring

/-- `Γ^σ_{ττ} = -fσ`. -/
lemma christoffel_sigmatautau (S : ParaboloidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.christoffel x (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) =
      -(S.metricFn (radialCoord x) * radialCoord x) := by
  rw [christoffel_eq_diag S x (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)]
  simp only [deriv_gComp_tautau_radial S x,
    deriv_gComp_zero S x (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) (by simp), ginvComp_sigmasigma]
  ring

/-- `Γ^σ_{φφ} = -fστ²`. -/
lemma christoffel_sigmaphiphi (S : ParaboloidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.christoffel x (Sum.inr 0) (Sum.inr 2) (Sum.inr 2) =
      -(S.metricFn (radialCoord x) * radialCoord x * polarAngle x ^ 2) := by
  rw [christoffel_eq_diag S x (Sum.inr 0) (Sum.inr 2) (Sum.inr 2)]
  simp only [deriv_gComp_phiphi_radial S x,
    deriv_gComp_zero S x (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) (by simp), ginvComp_sigmasigma]
  ring

/-!

## C. The axial symbols

-/

/-- `Γ^φ_{στ} = στ²/B²`, that is `1/σ`. -/
lemma christoffel_phisigmaphi (S : ParaboloidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.christoffel x (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) =
      radialCoord x * polarAngle x ^ 2 / S.axialScale x := by
  rw [christoffel_eq_diag S x (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)]
  simp only [deriv_gComp_phiphi_radial S x, ginvComp_phiphi]
  ring

/-- `Γ^φ_{τφ} = σ²τ/B²`, that is `1/τ`. -/
lemma christoffel_phitauphi (S : ParaboloidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.christoffel x (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      radialCoord x ^ 2 * polarAngle x / S.axialScale x := by
  rw [christoffel_eq_diag S x (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)]
  simp only [deriv_gComp_phiphi_polar S x,
    deriv_gComp_zero S x (Sum.inr 1) (Sum.inr 2) (Sum.inr 2) (by simp), ginvComp_phiphi]
  ring

/-!

## D. The axial symbols as reciprocals

On the regular chart the two axial symbols collapse to `1/σ` and `1/τ`, which is the form their
derivatives take.

-/

/-- `Γ^φ_{στ} = 1/σ` on the regular chart. -/
lemma christoffel_phisigmaphi_eq_inv (S : ParaboloidalMetric)
    (x : SpaceTime 3) (hx : x ∈ S.regular) :
    S.toCoordinateMetric.christoffel x (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) =
      (radialCoord x)⁻¹ := by
  have hσ : radialCoord x ≠ 0 := fun h0 => hx.2.2 (by simp [axialScale, h0])
  rw [christoffel_phisigmaphi, div_eq_iff hx.2.2, axialScale]
  field_simp [hσ]

/-- `Γ^φ_{τφ} = 1/τ` on the regular chart. -/
lemma christoffel_phitauphi_eq_inv (S : ParaboloidalMetric) (x : SpaceTime 3)
    (hx : x ∈ S.regular) :
    S.toCoordinateMetric.christoffel x (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      (polarAngle x)⁻¹ := by
  have hτ : polarAngle x ≠ 0 := fun h0 => hx.2.2 (by simp [axialScale, h0])
  rw [christoffel_phitauphi, div_eq_iff hx.2.2, axialScale]
  field_simp [hτ]

end ParaboloidalMetric

end Metrics.Paraboloidal

end GeneralRelativity
