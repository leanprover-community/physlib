/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Toroidal.Derivatives
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Christoffel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Christoffel symbols of the static toroidal metric

The spatial Levi-Civita symbols of `g = -f(ξ) dt² + f(ξ)⁻¹ dξ² + a²(cosh ξ - cos η)⁻² dη² +
a² sinh²ξ (cosh ξ - cos η)⁻² dφ²`, in closed form.

## i. Overview

The metric is diagonal, so the contraction in `Γ^k_{ij} = ½ g^{kl}(∂_i g_{jl} + ∂_j g_{il} -
∂_l g_{ij})` keeps only the term `l = k`, which is what `christoffel_eq_diag` records.

In this chart the two scales share the conformal factor and neither derivative of either scale
vanishes in either spatial direction, so every spatial symbol is a genuine log-derivative rather
than a one-variable function of `ξ` alone. The static pair is the one every chart of the family
shares, `Γ^t_{tξ} = f'/(2f)`, `Γ^ξ_{tt} = f f'/2` and `Γ^ξ_{ξξ} = -f'/(2f)`, and it is recorded in
section B. The values of the angular and axial symbols are

`Γ^η_{ξη} = -sinh ξ/D`, `Γ^η_{ηη} = Γ^φ_{ηφ} = -sin η/D`,

`Γ^φ_{ξφ} = (1 - cosh ξ cos η)/(sinh ξ D)`, `Γ^η_{φφ} = sinh²ξ sin η/D`,

with `D = cosh ξ - cos η`; the two symbols with an upper radial index carry the profile as a
factor, `Γ^ξ_{ηη} = a² f sinh ξ/D³` and `Γ^ξ_{φφ} = -a² f sinh ξ(1 - cosh ξ cos η)/D³`. Two of
them, `Γ^η_{ξξ}` and `Γ^η_{ξη}`, have no counterpart in the other three charts, where the angular
scale depends on `ξ` through a single factor.

## ii. Key results

- `ToroidalMetric.christoffel_eq_diag` : the diagonal reduction of the Christoffel formula.
- `ToroidalMetric.christoffel_ttxi`, `christoffel_xitt`, `christoffel_xixixi` : the static pair
  `Γ^t_{tξ}`, `Γ^ξ_{tt}` and `Γ^ξ_{ξξ}`.
- `ToroidalMetric.christoffel_etaxieta`, `christoffel_etaetaeta` : the two log-derivatives
  of the angular scale against `D`.
- `ToroidalMetric.christoffel_phixiphi`, `christoffel_phietaphi` : their axial counterparts.
- `ToroidalMetric.christoffel_etaphiphi` : `Γ^η_{φφ}`.
- `ToroidalMetric.christoffel_xietaeta`, `christoffel_xiphiphi` : the two symbols with an upper
  radial index.

## iii. Table of contents

- A. The diagonal reduction
- B. The static pair
- C. The two log-derivatives of the angular scale
- D. The axial symbols

## iv. References

* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
  [ref: morse_feshbach_1953]
* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.3). [ref: wald_1984_general_relativity]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Toroidal

namespace ToroidalMetric

/-!

## A. The diagonal reduction

-/

/-- The contraction of the Christoffel formula collapses to the diagonal term. -/
lemma christoffel_eq_diag (S : ToroidalMetric) (x : SpaceTime 3) (k i j : Fin 1 ⊕ Fin 3) :
    S.toCoordinateMetric.christoffel x k i j =
      (1 / 2) * (S.ginvComp x k k *
        (∂_ i (fun y => S.gComp y j k) x + ∂_ j (fun y => S.gComp y i k) x
          - ∂_ k (fun y => S.gComp y i j) x)) := by
  have hdiag : ∀ l : Fin 1 ⊕ Fin 3, l ≠ k → S.toCoordinateMetric.ginvComp x k l = 0 := by
    intro l hl
    simpa only [toCoordinateMetric_ginvComp] using ginvComp_off S x (Ne.symm hl)
  simpa only [toCoordinateMetric_gComp, toCoordinateMetric_ginvComp] using
    CoordinateMetric.christoffel_diag (C := S.toCoordinateMetric) x k i j hdiag

/-!

## B. The static pair

The symbols with an upper time or upper radial index take the profile `f` only, so their values are
the ones every static diagonal chart carries, whatever the spatial part of the metric is.

-/

/-- `Γ^t_{tξ} = f'/(2f)`. -/
lemma christoffel_ttxi (S : ToroidalMetric) (x : SpaceTime 3) (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf0 : S.metricFn (xiCoord x) ≠ 0) :
    S.toCoordinateMetric.christoffel x (Sum.inl i) (Sum.inl i) (Sum.inr 0) =
      deriv S.metricFn (xiCoord x) / (2 * S.metricFn (xiCoord x)) := by
  rw [S.toCoordinateMetric.christoffel_symm x (Sum.inl i) (Sum.inl i) (Sum.inr 0),
    christoffel_eq_diag S x (Sum.inl i) (Sum.inr 0) (Sum.inl i)]
  simp only [deriv_gComp_tt_xi (x := x) S i hf,
    deriv_gComp_zero S x (Sum.inl i) (Sum.inr 0) (Sum.inl i) (by simp), ginvComp_tt]
  field_simp
  ring

/-- `Γ^ξ_{tt} = f f'/2`. -/
lemma christoffel_xitt (S : ToroidalMetric) (x : SpaceTime 3) (i : Fin 1)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x)) :
    S.toCoordinateMetric.christoffel x (Sum.inr 0) (Sum.inl i) (Sum.inl i) =
      S.metricFn (xiCoord x) * deriv S.metricFn (xiCoord x) / 2 := by
  rw [christoffel_eq_diag S x (Sum.inr 0) (Sum.inl i) (Sum.inl i)]
  simp only [deriv_gComp_tt_xi (x := x) S i hf,
    deriv_gComp_zero S x (Sum.inl i) (Sum.inl i) (Sum.inr 0) (by simp), ginvComp_xixi]
  ring

/-- `Γ^ξ_{ξξ} = -f'/(2f)`. -/
lemma christoffel_xixixi (S : ToroidalMetric) (x : SpaceTime 3)
    (hf : DifferentiableAt ℝ S.metricFn (xiCoord x))
    (hf0 : S.metricFn (xiCoord x) ≠ 0) :
    S.toCoordinateMetric.christoffel x (Sum.inr 0) (Sum.inr 0) (Sum.inr 0) =
      -(deriv S.metricFn (xiCoord x)) / (2 * S.metricFn (xiCoord x)) := by
  rw [christoffel_eq_diag S x (Sum.inr 0) (Sum.inr 0) (Sum.inr 0)]
  simp only [deriv_gComp_xixi_xi (x := x) S hf hf0, ginvComp_xixi]
  field_simp
  ring

/-!

## C. The two log-derivatives of the angular scale

-/

/-- `Γ^η_{ξη} = -sinh ξ/D`. -/
lemma christoffel_etaxieta (S : ToroidalMetric) (x : SpaceTime 3)
    (ha : S.a ≠ 0) (hD : Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0) :
    S.toCoordinateMetric.christoffel x (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) =
      -Real.sinh (xiCoord x) /
        (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) := by
  rw [christoffel_eq_diag S x (Sum.inr 1) (Sum.inr 0) (Sum.inr 1)]
  simp only [deriv_gComp_etaeta_xi S x hD,
    deriv_gComp_zero S x (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) (by simp),
    ginvComp_etaeta]
  have hD2 : (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  rw [scale_eq, conformal]
  field_simp
  ring

/-- `Γ^η_{ηη} = -sin η/D`. -/
lemma christoffel_etaetaeta (S : ToroidalMetric) (x : SpaceTime 3)
    (ha : S.a ≠ 0) (hD : Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0) :
    S.toCoordinateMetric.christoffel x (Sum.inr 1) (Sum.inr 1) (Sum.inr 1) =
      -Real.sin (etaCoord x) /
        (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) := by
  rw [christoffel_eq_diag S x (Sum.inr 1) (Sum.inr 1) (Sum.inr 1)]
  simp only [deriv_gComp_etaeta_eta S x hD, ginvComp_etaeta]
  have hD2 : (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  rw [scale_eq, conformal]
  field_simp
  ring

/-- `Γ^η_{φφ} = sinh²ξ sin η/D`. -/
lemma christoffel_etaphiphi (S : ToroidalMetric) (x : SpaceTime 3)
    (ha : S.a ≠ 0) (hD : Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0) :
    S.toCoordinateMetric.christoffel x (Sum.inr 1) (Sum.inr 2) (Sum.inr 2) =
      Real.sinh (xiCoord x) ^ 2 * Real.sin (etaCoord x) /
        (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) := by
  rw [christoffel_eq_diag S x (Sum.inr 1) (Sum.inr 2) (Sum.inr 2)]
  simp only [deriv_gComp_phiphi_eta S x hD,
    deriv_gComp_zero S x (Sum.inr 2) (Sum.inr 2) (Sum.inr 1) (by simp),
    ginvComp_etaeta]
  have hD2 : (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  rw [scale_eq, conformal]
  field_simp
  ring

/-!

## D. The axial symbols

-/

/-- `Γ^φ_{ξφ} = (1 - cosh ξ cos η)/(sinh ξ D)`. -/
lemma christoffel_phixiphi (S : ToroidalMetric) (x : SpaceTime 3)
    (ha : S.a ≠ 0) (hD : Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0)
    (hs : Real.sinh (xiCoord x) ≠ 0) :
    S.toCoordinateMetric.christoffel x (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) =
      (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x)) /
        (Real.sinh (xiCoord x) *
          (Real.cosh (xiCoord x) - Real.cos (etaCoord x))) := by
  rw [christoffel_eq_diag S x (Sum.inr 2) (Sum.inr 0) (Sum.inr 2)]
  simp only [deriv_gComp_phiphi_xi S x hD,
    deriv_gComp_zero S x (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) (by simp),
    ginvComp_phiphi]
  have hD2 : (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hs2 : Real.sinh (xiCoord x) ^ 2 ≠ 0 := pow_ne_zero 2 hs
  rw [axialScale_eq, conformal]
  field_simp
  ring

/-- `Γ^φ_{ηφ} = -sin η/D`. -/
lemma christoffel_phietaphi (S : ToroidalMetric) (x : SpaceTime 3)
    (ha : S.a ≠ 0) (hD : Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0)
    (hs : Real.sinh (xiCoord x) ≠ 0) :
    S.toCoordinateMetric.christoffel x (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      -Real.sin (etaCoord x) /
        (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) := by
  rw [christoffel_eq_diag S x (Sum.inr 2) (Sum.inr 1) (Sum.inr 2)]
  simp only [deriv_gComp_phiphi_eta S x hD,
    deriv_gComp_zero S x (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) (by simp),
    ginvComp_phiphi]
  have hD2 : (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hs2 : Real.sinh (xiCoord x) ^ 2 ≠ 0 := pow_ne_zero 2 hs
  rw [axialScale_eq, conformal]
  field_simp
  ring

/-- `Γ^ξ_{ηη} = a² f sinh ξ/D³`. -/
lemma christoffel_xietaeta (S : ToroidalMetric) (x : SpaceTime 3)
    (hD : Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0) :
    S.toCoordinateMetric.christoffel x (Sum.inr 0) (Sum.inr 1) (Sum.inr 1) =
      S.a ^ 2 * S.metricFn (xiCoord x) * Real.sinh (xiCoord x) /
        (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 3 := by
  rw [christoffel_eq_diag S x (Sum.inr 0) (Sum.inr 1) (Sum.inr 1)]
  simp only [deriv_gComp_etaeta_xi S x hD,
    deriv_gComp_zero S x (Sum.inr 1) (Sum.inr 1) (Sum.inr 0) (by simp),
    ginvComp_xixi]
  field_simp
  ring

/-- `Γ^ξ_{φφ} = -a² f sinh ξ(1 - cosh ξ cos η)/D³`. -/
lemma christoffel_xiphiphi (S : ToroidalMetric) (x : SpaceTime 3)
    (hD : Real.cosh (xiCoord x) - Real.cos (etaCoord x) ≠ 0) :
    S.toCoordinateMetric.christoffel x (Sum.inr 0) (Sum.inr 2) (Sum.inr 2) =
      -(S.a ^ 2 * S.metricFn (xiCoord x) * Real.sinh (xiCoord x) *
          (1 - Real.cosh (xiCoord x) * Real.cos (etaCoord x)) /
        (Real.cosh (xiCoord x) - Real.cos (etaCoord x)) ^ 3) := by
  rw [christoffel_eq_diag S x (Sum.inr 0) (Sum.inr 2) (Sum.inr 2)]
  simp only [deriv_gComp_phiphi_xi S x hD,
    deriv_gComp_zero S x (Sum.inr 2) (Sum.inr 2) (Sum.inr 0) (by simp),
    ginvComp_xixi]
  field_simp
  ring

end ToroidalMetric

end Metrics.Toroidal

end GeneralRelativity
