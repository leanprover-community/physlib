/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import PhyslibAlpha.Relativity.General.Metrics.Hyperboloidal.Tables
public import PhyslibAlpha.Relativity.General.Metrics.Hyperboloidal.ChristoffelDeriv
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Riemann
public import Physlib.SpaceAndTime.SpaceTime.Derivatives

/-!

# Riemann components of the static hyperboloidal metric

The Riemann components of `g = -f(μ) dt² + f(μ)⁻¹ dμ² + a²(cosh²μ - sin²ν) dν² +
a² cosh²μ sin²ν dφ²` that carry exactly one time index, and the first of the spatial ones, in
closed form.

## i. Overview

The hyperboloidal chart shares its time and radial slots with every static diagonal metric, so the
components `R^t_{μtμ}` and `R^μ_{tμt}` take the profile alone: they are `-f''/(2f)` and `f f''/2`.
The two angular directions see the static part of the connection only, `Γ^μ_{tt} = f f'/2`, and the
hyperboloidal scales `A² = a²(cosh²μ - sin²ν)` and `B² = a² cosh²μ sin²ν`.

Each component is computed from `CoordinateMetric.riemannComp_formula`. The two derivative terms are
either zero-valued table entries, whose derivatives vanish by `SpaceTime.deriv_eq_of_eventuallyEq`
together with `eventual_christoffel_eq`, or derivatives of the profile, which are the lemmas of
`Hyperboloidal/ChristoffelDeriv.lean`. The remaining contraction is expanded with
`Fintype.sum_sum_type` and closed by `field_simp` and `ring`.

The sign against the spheroidal chart is the one carried by `A²`: here `cosh²μ - sin²ν` replaces
`sinh²μ + sin²ν`, so `Γ^ν_{νμ}` is positive where the spheroidal `Γ^η_{ηξ}` is negative.

## ii. Key results

- `HyperboloidalMetric.riemann_tmutmu` and `riemann_mutmut` : `R^t_{μtμ} = -f''/(2f)` and
  `R^μ_{tμt} = f f''/2`.
- `HyperboloidalMetric.riemann_nutnut` and `riemann_tnutnu` : the `ν` pair,
  `a² f f' cosh μ sinh μ/(2A²)` and `-a² f' cosh μ sinh μ/2`.
- `HyperboloidalMetric.riemann_phitphit` and `riemann_tphitphi` : the `φ` pair,
  `a² f f' cosh μ sinh μ sin²ν/(2B²)` and `-a² f' cosh μ sinh μ sin²ν/2`.
- `HyperboloidalMetric.riemann_numunumu`, `riemann_phimuphimu`, `riemann_muphimuphi` : the spatial
  components `R^ν_{μνμ}`, `R^φ_{μφμ}` and `R^μ_{φμφ}`.
- `HyperboloidalMetric.riemann_munumunu`, `riemann_phinuphinu`,
  `riemann_nuphinuphi`, `riemann_muphinuphi` : the remaining spatial components, including
  the mixed `R^μ_{φνφ}`.

## iii. Table of contents

- A. The components `R^t_{μtμ}` and `R^μ_{tμt}`
- B. The components `R^t_{νtν}` and `R^ν_{tνt}`
- C. The components `R^t_{φtφ}` and `R^φ_{tφt}`
- D. The spatial components
- E. The component `R^μ_{φνφ}`

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2) and Ch. 6 (Sec. 6.1).
  [ref: wald_1984_general_relativity]
* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open SpaceTime
open scoped SpaceTime

namespace Metrics.Hyperboloidal

namespace HyperboloidalMetric

/-- The profile is eventually differentiable around a regular point whenever it is differentiable at
the radial coordinate there. -/
lemma eventual_metricFn_diff (S : HyperboloidalMetric) {x : SpaceTime 3}
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s) :
    ∀ᶠ y in nhds x, DifferentiableAt ℝ S.metricFn (radialCoord y) := by
  have hR : ContinuousAt (fun y : SpaceTime 3 => radialCoord y) x :=
    (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x).continuousAt
  exact hR.tendsto.eventually hd

/-- The profile is eventually nonzero around a regular point, as it is continuous and nonzero
there. -/
lemma eventually_metricFn_ne (S : HyperboloidalMetric) {x : SpaceTime 3} (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x)) :
    ∀ᶠ y in nhds x, S.metricFn (radialCoord y) ≠ 0 :=
  (hcont.comp (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x).continuousAt).eventually_ne hx.1

/-!

## A. The components `R^t_{μtμ}` and `R^μ_{tμt}`

With `ρ = t`, `σ = μ`, `μ = t` and `ν = μ`, the only derivative term is the radial derivative of
`Γ^t_{tμ}`, and for `R^μ_{tμt}` that of `Γ^μ_{tt}`; the connection products supply `-f'²/2`.

-/

/-- `R^t_{μtμ} = -f''/(2f)` for the static hyperboloidal metric. -/
lemma riemann_tmutmu (S : HyperboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) =
      -(deriv (deriv S.metricFn) (radialCoord x)) / (2 * S.metricFn (radialCoord x)) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 0) (Sum.inr 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inl 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inl 0) (Sum.inr 0)) x =
      (deriv (deriv S.metricFn) (radialCoord x) * (2 * S.metricFn (radialCoord x)) -
          deriv S.metricFn (radialCoord x) * (2 * deriv S.metricFn (radialCoord x))) /
        (2 * S.metricFn (radialCoord x)) ^ 2 :=
    deriv_christoffel_ttmu S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
      (eventually_metricFn_ne S hx hcont)
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]; field_simp [a_ne_zero S hx, hx.1]; ring

/-- `R^μ_{tμt} = f f''/2` for the static hyperboloidal metric. -/
lemma riemann_mutmut (S : HyperboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) =
      S.metricFn (radialCoord x) * deriv (deriv S.metricFn) (radialCoord x) / 2 := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inr 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inl 0) (Sum.inl 0)) x =
      (deriv S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) +
        S.metricFn (radialCoord x) * deriv (deriv S.metricFn) (radialCoord x)) / 2 :=
    deriv_christoffel_mutt S x 0 hf hf' (eventual_metricFn_diff S hd)
  have h2 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 0) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inl 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]; field_simp [a_ne_zero S hx, hx.1]; ring

/-!

## B. The components `R^t_{νtν}` and `R^ν_{tνt}`

With `ρ = ν`, `σ = t`, `μ = ν` and `ν = t`, both derivative terms vanish and the only surviving
product is `Γ^ν_{νμ} Γ^μ_{tt}`.

-/

/-- `R^ν_{tνt} = a² f f' cosh μ sinh μ/(2A²)` for the static hyperboloidal metric. -/
lemma riemann_nutnut (S : HyperboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) =
      S.a ^ 2 * S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) *
          Real.cosh (radialCoord x) * Real.sinh (radialCoord x) / (2 * S.scale x) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inr 1) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inl 0) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 1)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 1) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inl 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]; field_simp [a_ne_zero S hx, hx.1, hx.2.1,
    cosh_sq_sub_sin_sq_ne_zero S hx]

/-- `R^t_{νtν} = -a² f' cosh μ sinh μ/2` for the static hyperboloidal metric. -/
lemma riemann_tnutnu (S : HyperboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) =
      -(S.a ^ 2 * deriv S.metricFn (radialCoord x) * Real.cosh (radialCoord x) *
        Real.sinh (radialCoord x) / 2) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 1) (Sum.inr 1)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inl 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 1) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inl 0) (Sum.inr 1)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 1)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]; field_simp [a_ne_zero S hx, hx.1, hx.2.1]

/-!

## C. The components `R^t_{φtφ}` and `R^φ_{tφt}`

With `ρ = φ`, `σ = t`, `μ = φ` and `ν = t`, both derivative terms vanish and the only surviving
product is `Γ^φ_{φμ} Γ^μ_{tt}`, which carries the axial scale `B²`.

-/

/-- `R^φ_{tφt} = a² f f' cosh μ sinh μ sin²ν/(2B²)` for the static hyperboloidal metric. -/
lemma riemann_phitphit (S : HyperboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) =
      S.a ^ 2 * S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) *
          Real.cosh (radialCoord x) * Real.sinh (radialCoord x) *
          Real.sin (polarAngle x) ^ 2 / (2 * S.axialScale x) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inl 0) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 2) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inl 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel, axialScale]; field_simp [a_ne_zero S hx, hx.1, hx.2.1, hx.2.2,
    cosh_ne_zero S hx, sin_ne_zero S hx]

/-- `R^t_{φtφ} = -a² f' cosh μ sinh μ sin²ν/2` for the static hyperboloidal metric. -/
lemma riemann_tphitphi (S : HyperboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) =
      -(S.a ^ 2 * deriv S.metricFn (radialCoord x) * Real.cosh (radialCoord x) *
        Real.sinh (radialCoord x) * Real.sin (polarAngle x) ^ 2 / 2) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 2) (Sum.inr 2)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inl 0)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inl 0) (Sum.inr 2)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]; field_simp [a_ne_zero S hx, hx.1, hx.2.1]

/-!

## D. The spatial components

The Ricci trace in the angular directions needs components that carry no time index. In each of
them one of the two derivative terms vanishes, either because the symbol it differentiates is zero
identically or because the derivative is taken along a coordinate the symbol does not depend on;
the products pair the angular symbols with `Γ^μ_{μμ}` and with each other.

-/

/-- `R^ν_{μνμ}` for the static hyperboloidal metric. -/
lemma riemann_numunumu (S : HyperboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) =
      -((S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 + Real.sinh (radialCoord x) ^ 2) *
            S.scale x -
          S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) *
            (S.a ^ 2 * (2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x)))) /
        (S.scale x) ^ 2) -
        (S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) / S.scale x) ^ 2 +
      (S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) / S.scale x) *
        (-(deriv S.metricFn (radialCoord x)) / (2 * S.metricFn (radialCoord x))) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inr 1) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 0) (Sum.inr 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 1)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, deriv_christoffel_numunu_symm S x hx hcont hd (Sum.inr 0)]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  set V := S.scale x with hV
  have hV0 : V ≠ 0 := by rw [hV]; exact hx.2.1
  field_simp [hV0, hx.1]
  ring

/-- `R^φ_{μφμ}` for the static hyperboloidal metric. -/
lemma riemann_phimuphimu (S : HyperboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) =
      -((S.a ^ 2 * ((Real.cosh (radialCoord x) ^ 2 + Real.sinh (radialCoord x) ^ 2) *
              Real.sin (polarAngle x) ^ 2) * S.axialScale x -
            S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
              Real.sin (polarAngle x) ^ 2) *
              (S.a ^ 2 * (2 * Real.cosh (radialCoord x) * Real.sinh (radialCoord x) *
                Real.sin (polarAngle x) ^ 2))) /
        (S.axialScale x) ^ 2) +
      (S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
          Real.sin (polarAngle x) ^ 2) / S.axialScale x) *
        (-(deriv S.metricFn (radialCoord x)) / (2 * S.metricFn (radialCoord x))) -
      (S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
          Real.sin (polarAngle x) ^ 2) / S.axialScale x) ^ 2 := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 0) (Sum.inr 0)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, deriv_christoffel_phimuphi_symm S x hx hcont hd (Sum.inr 0)]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  set W := S.axialScale x with hW
  have hW0 : W ≠ 0 := by rw [hW]; exact hx.2.2
  field_simp [hW0, hx.1]
  ring

/-- `R^μ_{φμφ}` for the static hyperboloidal metric. -/
lemma riemann_muphimuphi (S : HyperboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) =
      -(S.a ^ 2 * (deriv S.metricFn (radialCoord x) *
              (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
                Real.sin (polarAngle x) ^ 2) +
            S.metricFn (radialCoord x) *
              ((Real.cosh (radialCoord x) ^ 2 + Real.sinh (radialCoord x) ^ 2) *
                Real.sin (polarAngle x) ^ 2))) +
      (-(deriv S.metricFn (radialCoord x)) / (2 * S.metricFn (radialCoord x))) *
          (-(S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
            Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2)) -
      (-(S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
          Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2)) *
        (S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
          Real.sin (polarAngle x) ^ 2) / S.axialScale x) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 0) (Sum.inr 2)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, deriv_christoffel_muphiphi S x hx hcont hd (Sum.inr 0)]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  set W := S.axialScale x with hW
  have hW0 : W ≠ 0 := by rw [hW]; exact hx.2.2
  field_simp [hW0, hx.1]
  ring

/-- `R^μ_{νμν}` for the static hyperboloidal metric. -/
lemma riemann_munumunu (S : HyperboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) =
      -(S.a ^ 2 *
          (deriv S.metricFn (radialCoord x) *
              (Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) +
            S.metricFn (radialCoord x) *
              (Real.cosh (radialCoord x) ^ 2 + Real.sinh (radialCoord x) ^ 2))) +
      (-(-deriv S.metricFn (radialCoord x) / (2 * S.metricFn (radialCoord x)) *
            (S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
              Real.cosh (radialCoord x))) +
        S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
            Real.cosh (radialCoord x) *
          (S.a ^ 2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) / S.scale x)) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h2 : ∂_ (Sum.inr 1) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 0) (Sum.inr 1)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 1)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h2, deriv_christoffel_mununu S x hx hcont hd (Sum.inr 0)]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  ring

/-- `R^φ_{νφν}` for the static hyperboloidal metric. -/
lemma riemann_phinuphinu (S : HyperboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) =
      ((-(S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 *
              (Real.cos (polarAngle x) ^ 2 - Real.sin (polarAngle x) ^ 2)) *
            S.axialScale x) +
          S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 *
              (Real.sin (polarAngle x) * Real.cos (polarAngle x))) *
            (S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 *
              (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)))))) /
        S.axialScale x ^ 2 -
        S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
            Real.sin (polarAngle x) ^ 2) / S.axialScale x *
          (S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
            Real.cosh (radialCoord x)) -
      S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
            Real.cos (polarAngle x)) / S.axialScale x *
        (S.a ^ 2 * (Real.sin (polarAngle x) * Real.cos (polarAngle x)) / S.scale x) -
      S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
            Real.cos (polarAngle x)) / S.axialScale x *
        (S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
          Real.cos (polarAngle x)) / S.axialScale x) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h2 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 1) (Sum.inr 1)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h2, SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 1) (Filter.Eventually.of_forall (fun y =>
    CoordinateMetric.christoffel_symm S.toCoordinateMetric y (Sum.inr 2) (Sum.inr 2)
      (Sum.inr 1)))]
  rw [deriv_christoffel_phinuphi S x hx hcont hd (Sum.inr 1)]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  ring

/-- `R^ν_{φνφ}` for the static hyperboloidal metric. -/
lemma riemann_nuphinuphi (S : HyperboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      ((-(S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 *
              (Real.cos (polarAngle x) ^ 2 - Real.sin (polarAngle x) ^ 2)) *
            S.scale x) -
          S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 *
              (Real.sin (polarAngle x) * Real.cos (polarAngle x))) *
            (S.a ^ 2 * (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))))) /
        S.scale x ^ 2 -
        S.a ^ 2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) / S.scale x *
          (S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
            Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2) +
      S.a ^ 2 * (Real.sin (polarAngle x) * Real.cos (polarAngle x)) / S.scale x *
        (S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
          Real.cos (polarAngle x)) / S.scale x) +
      S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
          Real.cos (polarAngle x)) / S.scale x *
        (S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
          Real.cos (polarAngle x)) / S.axialScale x) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h2 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 1) (Sum.inr 2)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h2, deriv_christoffel_nuphiphi S x hx hcont hd (Sum.inr 1)]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  ring

/-!

## E. The component `R^μ_{φνφ}`

The last nonvanishing spatial component pairs the two angular directions. Its first derivative term
is the angular derivative of `Γ^μ_{φφ}`, which `deriv_christoffel_muphiphi` supplies, its second
differentiates the vanishing symbol `Γ^μ_{νφ}`, and the two surviving products are
`Γ^μ_{νν}Γ^ν_{φφ}` and `Γ^μ_{φφ}Γ^φ_{φν}`.

-/

/-- `R^μ_{φνφ}` for the static hyperboloidal metric. -/
lemma riemann_muphinuphi (S : HyperboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      -(S.a ^ 2 * (S.metricFn (radialCoord x) *
          (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
            (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))))) +
      (-(S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
          Real.cosh (radialCoord x))) *
        (-(S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
            Real.cos (polarAngle x)) / S.scale x)) -
      (-(S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
          Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2)) *
        (S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
            Real.cos (polarAngle x)) / S.axialScale x) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [deriv_christoffel_muphiphi S x hx hcont hd (Sum.inr 1), h1]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  ring

end HyperboloidalMetric

end Metrics.Hyperboloidal

end GeneralRelativity
