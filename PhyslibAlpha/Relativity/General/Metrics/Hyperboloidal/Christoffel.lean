/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Hyperboloidal.Derivatives
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Christoffel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Christoffel symbols of the static hyperboloidal metric

The nine nonvanishing Levi-Civita symbols of `g = -f(μ) dt² + f(μ)⁻¹ dμ² + a²(cosh²μ - sin²ν) dν²
+ a² cosh²μ sin²ν dφ²`, in closed form.

## i. Overview

The metric is diagonal, so the contraction keeps only the `l = k` term. The static pair is the one
every chart of the family shares; the angular symbols are half-log-derivatives of the two scales,
`Γ^ν_{μν} = ½ ∂_μ log A²`, `Γ^ν_{νν} = ½ ∂_ν log A²`, `Γ^φ_{μφ} = ½ ∂_μ log B²`,
`Γ^φ_{νφ} = ½ ∂_ν log B²` and `Γ^ν_{φφ} = -½ (B²/A²) ∂_ν log B²`, with `Γ^μ_{νν}` and
`Γ^μ_{φφ}` the same radial derivatives scaled by `f/2`.

The difference from the prolate spheroidal chart is confined to the signs: `A²` is a difference
rather than a sum, so `∂_ν log A²` carries a minus, and the whole set reduces to the sphere's
`cot ν` and `-sin ν cos ν` together with `coth μ` when `A² = B² = r²`.

## ii. Key results

- `HyperboloidalMetric.christoffel_eq_diag`, `deriv_gComp_zero` : the reduction the proofs use.
- `HyperboloidalMetric.christoffel_ttr`, `christoffel_rtt`, `christoffel_rrr` : the static pair.
- `HyperboloidalMetric.christoffel_thetather`, `christoffel_thetathetatheta`: `∂_μ log A²` and
  `∂_ν log A²`.
- `HyperboloidalMetric.christoffel_phiphir`, `christoffel_phiphitheta` : the two `∂ log B²`.
- `HyperboloidalMetric.christoffel_thetaphiphi` : `-½ (B²/A²) ∂_ν log B²`.
- `HyperboloidalMetric.christoffel_rthetatheta`, `christoffel_rphiphi` : the two with an upper
  radial index.

## iii. Table of contents

- A. The diagonal reduction and the static pair
- B. The angular symbols
- C. The axial symbols

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.3). [ref: wald_1984_general_relativity]
* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Hyperboloidal

namespace HyperboloidalMetric

/-!

## A. The diagonal reduction and the static pair

-/

/-- The contraction of the Christoffel formula collapses to the diagonal term. -/
lemma christoffel_eq_diag (S : HyperboloidalMetric) (x : SpaceTime 3) (k i j : Fin 1 ⊕ Fin 3) :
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
lemma deriv_gComp_zero (S : HyperboloidalMetric) (x : SpaceTime 3) (a b : Fin 1 ⊕ Fin 3)
    (μ : Fin 1 ⊕ Fin 3) (h : a ≠ b) :
    ∂_ μ (fun y : SpaceTime 3 => S.gComp y a b) x = 0 := by
  rw [SpaceTime.deriv_congr_nhds μ (Filter.Eventually.of_forall fun y => gComp_off S y h)]
  exact SpaceTime.deriv_const_at μ 0 x

/-- `Γ^t_{tμ} = f'/(2f)`. -/
lemma christoffel_ttr (S : HyperboloidalMetric) (x : SpaceTime 3) (i : Fin 1)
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

/-- `Γ^μ_{tt} = f f'/2`. -/
lemma christoffel_rtt (S : HyperboloidalMetric) (x : SpaceTime 3) (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.christoffel x (Sum.inr 0) (Sum.inl i) (Sum.inl i) =
      S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) / 2 := by
  rw [christoffel_eq_diag S x (Sum.inr 0) (Sum.inl i) (Sum.inl i)]
  simp only [deriv_gComp_tt_radial (x := x) S i hf,
    deriv_gComp_zero S x (Sum.inl i) (Sum.inr 0) (Sum.inl i) (by simp), ginvComp_rr]
  ring

/-- `Γ^μ_{μμ} = -f'/(2f)`. -/
lemma christoffel_rrr (S : HyperboloidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf0 : S.metricFn (radialCoord x) ≠ 0) :
    S.toCoordinateMetric.christoffel x (Sum.inr 0) (Sum.inr 0) (Sum.inr 0) =
      -(deriv S.metricFn (radialCoord x)) / (2 * S.metricFn (radialCoord x)) := by
  rw [christoffel_eq_diag S x (Sum.inr 0) (Sum.inr 0) (Sum.inr 0)]
  simp only [deriv_gComp_rr_radial (x := x) S hf hf0, ginvComp_rr]
  field_simp
  ring

/-!

## B. The angular symbols

-/

/-- `Γ^ν_{μν} = a² cosh μ sinh μ / A²`. -/
lemma christoffel_thetather (S : HyperboloidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.christoffel x (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) =
      S.a ^ 2 * (Real.cosh (radialCoord x) * Real.sinh (radialCoord x)) / S.scale x := by
  rw [christoffel_eq_diag S x (Sum.inr 1) (Sum.inr 0) (Sum.inr 1)]
  simp only [deriv_gComp_thetatheta_radial S x,
    deriv_gComp_zero S x (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) (by simp),
     ginvComp_thetatheta]
  ring

/-- `Γ^ν_{νν} = -a² sin ν cos ν / A²`. -/
lemma christoffel_thetathetatheta (S : HyperboloidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.christoffel x (Sum.inr 1) (Sum.inr 1) (Sum.inr 1) =
      -(S.a ^ 2 * (Real.sin (polarAngle x) * Real.cos (polarAngle x)) / S.scale x) := by
  rw [christoffel_eq_diag S x (Sum.inr 1) (Sum.inr 1) (Sum.inr 1)]
  simp only [deriv_gComp_thetatheta_polar S x, ginvComp_thetatheta]
  ring

/-- `Γ^ν_{φφ} = -a² cosh²μ sin ν cos ν / A²`. -/
lemma christoffel_thetaphiphi (S : HyperboloidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.christoffel x (Sum.inr 1) (Sum.inr 2) (Sum.inr 2) =
      -(S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
        Real.cos (polarAngle x)) / S.scale x) := by
  rw [christoffel_eq_diag S x (Sum.inr 1) (Sum.inr 2) (Sum.inr 2)]
  simp only [deriv_gComp_phiphi_polar S x,
    deriv_gComp_zero S x (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) (by simp),
     ginvComp_thetatheta]
  ring

/-- `Γ^μ_{νν} = -a² f cosh μ sinh μ`. -/
lemma christoffel_rthetatheta (S : HyperboloidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.christoffel x (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) =
      -(S.a ^ 2 * S.metricFn (radialCoord x) * Real.cosh (radialCoord x) *
        Real.sinh (radialCoord x)) := by
  rw [christoffel_eq_diag S x (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)]
  simp only [deriv_gComp_thetatheta_radial S x,
    deriv_gComp_zero S x (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) (by simp), ginvComp_rr]
  ring

/-- `Γ^μ_{φφ} = -a² f cosh μ sinh μ sin²ν`. -/
lemma christoffel_rphiphi (S : HyperboloidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.christoffel x (Sum.inr 0) (Sum.inr 2) (Sum.inr 2) =
      -(S.a ^ 2 * S.metricFn (radialCoord x) * Real.cosh (radialCoord x) *
        Real.sinh (radialCoord x) * Real.sin (polarAngle x) ^ 2) := by
  rw [christoffel_eq_diag S x (Sum.inr 0) (Sum.inr 2) (Sum.inr 2)]
  simp only [deriv_gComp_phiphi_radial S x,
    deriv_gComp_zero S x (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) (by simp), ginvComp_rr]
  ring

/-!

## C. The axial symbols

-/

/-- `Γ^φ_{μφ} = a² cosh μ sinh μ sin²ν / B²`, that is `coth μ`. -/
lemma christoffel_phiphir (S : HyperboloidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.christoffel x (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) =
      S.a ^ 2 * (Real.cosh (radialCoord x) * Real.sinh (radialCoord x) *
        Real.sin (polarAngle x) ^ 2) / S.axialScale x := by
  rw [christoffel_eq_diag S x (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)]
  simp only [deriv_gComp_phiphi_radial S x,
     ginvComp_phiphi]
  ring

/-- `Γ^φ_{νφ} = a² cosh²μ sin ν cos ν / B²`, that is `cot ν`. -/
lemma christoffel_phiphitheta (S : HyperboloidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.christoffel x (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
        Real.cos (polarAngle x)) / S.axialScale x := by
  rw [christoffel_eq_diag S x (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)]
  simp only [deriv_gComp_phiphi_polar S x,
    deriv_gComp_zero S x (Sum.inr 1) (Sum.inr 2) (Sum.inr 2) (by simp), ginvComp_phiphi]
  ring

end HyperboloidalMetric

end Metrics.Hyperboloidal

end GeneralRelativity
