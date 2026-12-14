/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Spheroidal.Derivatives
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Christoffel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Christoffel symbols of the static spheroidal metric

The nine nonvanishing Levi-Civita symbols of `g = -f(ξ) dt² + f(ξ)⁻¹ dξ² +
a²(sinh²ξ + sin²η) dη² + a² sinh²ξ sin²η dφ²`, in closed form.

## i. Overview

The metric is diagonal, so the contraction in `Γ^k_{ij} = ½ g^{kl}(∂_i g_{jl} + ∂_j g_{il} -
∂_l g_{ij})` keeps only the term `l = k`, which is what `christoffel_eq_diag` records.

Every symbol is then one of two things. The symbols with an upper time or radial index see only the
static pair `g_tt = -f(ξ)`, `g_ξξ = f(ξ)⁻¹` and are the ones any static diagonal `tt`/`rr` metric
has. The remaining five are half-log-derivatives of the two scale functions
`A² = a²(sinh²ξ + sin²η)` and `B² = a² sinh²ξ sin²η`: writing `∂_ξ log A² = 2 coth ξ`,
`∂_η log A² = 2 cot η`, `∂_ξ log B² = 2 coth ξ` and `∂_η log B² = 2 cot η`, they are
`Γ^η_{ξη} = ½ ∂_ξ log A²`, `Γ^η_{ηη} = ½ ∂_η log A²`, `Γ^φ_{ξφ} = ½ ∂_ξ log B²`,
`Γ^φ_{ηφ} = ½ ∂_η log B²` and `Γ^η_{φφ} = -½ (B²/A²) ∂_η log B²`, with `Γ^ξ_{ηη}` and
`Γ^ξ_{φφ}` the same derivatives multiplied by `f/2`. The sphere's `cot θ` and `-sin θ cos θ` are
the special case `A² = B² = r²`.

The formulas are left in terms of the scales rather than reduced to `coth` and `cot`, because the
curvature components use them in that form and the ratios would only be undone there.

## ii. Key results

- `SpheroidalMetric.christoffel_eq_diag` : the diagonal reduction of the Christoffel formula.
- `SpheroidalMetric.deriv_gComp_zero` : off-diagonal components have vanishing derivative.
- `SpheroidalMetric.christoffel_ttr`, `christoffel_rtt`, `christoffel_rrr` : `f'/(2f)`, `f f'/2`
  and `-f'/(2f)`.
- `SpheroidalMetric.christoffel_thetather`, `christoffel_thetathetatheta`,
  `christoffel_thetaphiphi` : the three symbols with an upper angular index.
- `SpheroidalMetric.christoffel_rthetatheta`, `christoffel_rphiphi` : their two companions with an
  upper radial index.
- `SpheroidalMetric.christoffel_phiphir`, `christoffel_phiphitheta` : the two axial ones.

## iii. Table of contents

- A. The diagonal reduction and the static pair
- B. The angular symbols
- C. The axial symbols

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.3). [ref: wald_1984_general_relativity]
* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
  [ref: morse_feshbach_1953]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Spheroidal

namespace SpheroidalMetric

/-!

## A. The diagonal reduction and the static pair

The inverse metric is diagonal, so the contraction over `l` keeps only `l = k`, and the symbols
with an upper time or radial index see only `g_tt` and `g_ξξ`.

-/

/-- The contraction of the Christoffel formula collapses to the diagonal term. -/
lemma christoffel_eq_diag (S : SpheroidalMetric) (x : SpaceTime 3) (k i j : Fin 1 ⊕ Fin 3) :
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
lemma deriv_gComp_zero (S : SpheroidalMetric) (x : SpaceTime 3) (a b : Fin 1 ⊕ Fin 3)
    (μ : Fin 1 ⊕ Fin 3) (h : a ≠ b) :
    ∂_ μ (fun y : SpaceTime 3 => S.gComp y a b) x = 0 := by
  rw [SpaceTime.deriv_congr_nhds μ (Filter.Eventually.of_forall fun y => gComp_off S y h)]
  exact SpaceTime.deriv_const_at μ 0 x

/-- `Γ^t_{tξ} = f'/(2f)`. -/
lemma christoffel_ttr (S : SpheroidalMetric) (x : SpaceTime 3) (i : Fin 1)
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

/-- `Γ^ξ_{tt} = f f'/2`. -/
lemma christoffel_rtt (S : SpheroidalMetric) (x : SpaceTime 3) (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.christoffel x (Sum.inr 0) (Sum.inl i) (Sum.inl i) =
      S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) / 2 := by
  rw [christoffel_eq_diag S x (Sum.inr 0) (Sum.inl i) (Sum.inl i)]
  simp only [deriv_gComp_tt_radial (x := x) S i hf,
    deriv_gComp_zero S x (Sum.inl i) (Sum.inr 0) (Sum.inl i) (by simp), ginvComp_rr]
  ring

/-- `Γ^ξ_{ξξ} = -f'/(2f)`. -/
lemma christoffel_rrr (S : SpheroidalMetric) (x : SpaceTime 3)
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

The angular component `A² = a²(sinh²ξ + sin²η)` drives the three symbols with an upper angular
index and, through the axial component, the two with an upper radial index.

-/

/-- `Γ^η_{ξη} = a² sinh ξ cosh ξ / A²`. -/
lemma christoffel_thetather (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.christoffel x (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) =
      S.a ^ 2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) / S.scale x := by
  rw [christoffel_eq_diag S x (Sum.inr 1) (Sum.inr 0) (Sum.inr 1)]
  simp only [deriv_gComp_thetatheta_radial S x,
    deriv_gComp_zero S x (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) (by simp),
    ginvComp_thetatheta, add_zero, sub_zero]
  ring

/-- `Γ^η_{ηη} = a² sin η cos η / A²`. -/
lemma christoffel_thetathetatheta (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.christoffel x (Sum.inr 1) (Sum.inr 1) (Sum.inr 1) =
      S.a ^ 2 * Real.sin (polarAngle x) * Real.cos (polarAngle x) / S.scale x := by
  rw [christoffel_eq_diag S x (Sum.inr 1) (Sum.inr 1) (Sum.inr 1)]
  simp only [deriv_gComp_thetatheta_polar S x, ginvComp_thetatheta]
  ring

/-- `Γ^η_{φφ} = -a² sinh²ξ sin η cos η / A²`. -/
lemma christoffel_thetaphiphi (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.christoffel x (Sum.inr 1) (Sum.inr 2) (Sum.inr 2) =
      -(S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
        Real.cos (polarAngle x) / S.scale x) := by
  rw [christoffel_eq_diag S x (Sum.inr 1) (Sum.inr 2) (Sum.inr 2)]
  simp only [deriv_gComp_phiphi_polar S x,
    deriv_gComp_zero S x (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) (by simp), ginvComp_thetatheta]
  ring

/-- `Γ^ξ_{ηη} = -a² f sinh ξ cosh ξ`. -/
lemma christoffel_rthetatheta (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.christoffel x (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) =
      -(S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
        Real.cosh (radialCoord x)) := by
  rw [christoffel_eq_diag S x (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)]
  simp only [deriv_gComp_thetatheta_radial S x,
    deriv_gComp_zero S x (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) (by simp)
    , ginvComp_rr]
  ring

/-- `Γ^ξ_{φφ} = -a² f sinh ξ cosh ξ sin²η`. -/
lemma christoffel_rphiphi (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.christoffel x (Sum.inr 0) (Sum.inr 2) (Sum.inr 2) =
      -(S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
        Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2) := by
  rw [christoffel_eq_diag S x (Sum.inr 0) (Sum.inr 2) (Sum.inr 2)]
  simp only [deriv_gComp_phiphi_radial S x,
    deriv_gComp_zero S x (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) (by simp), ginvComp_rr]
  ring

/-!

## C. The axial symbols

The axial component `B² = a² sinh²ξ sin²η` gives the two log-derivatives `coth ξ` and `cot η`.

-/

/-- `Γ^φ_{ξφ} = a² sinh ξ cosh ξ sin²η / B²`, that is `coth ξ`. -/
lemma christoffel_phiphir (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.christoffel x (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) =
      S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
        Real.sin (polarAngle x) ^ 2) / S.axialScale x := by
  rw [christoffel_eq_diag S x (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)]
  simp only [deriv_gComp_phiphi_radial S x, ginvComp_phiphi]
  ring

/-- `Γ^φ_{ηφ} = a² sinh²ξ sin η cos η / B²`, that is `cot η`. -/
lemma christoffel_phiphitheta (S : SpheroidalMetric) (x : SpaceTime 3) :
    S.toCoordinateMetric.christoffel x (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
        Real.cos (polarAngle x)) / S.axialScale x := by
  rw [christoffel_eq_diag S x (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)]
  simp only [deriv_gComp_phiphi_polar S x,
    deriv_gComp_zero S x (Sum.inr 1) (Sum.inr 2) (Sum.inr 2) (by simp)
    , ginvComp_phiphi]
  ring

end SpheroidalMetric

end Metrics.Spheroidal

end GeneralRelativity
