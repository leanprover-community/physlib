/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import PhyslibAlpha.Relativity.General.Metrics.Spheroidal.ChristoffelTable
public import PhyslibAlpha.Relativity.General.Metrics.Spheroidal.ChristoffelDeriv
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Riemann
public import Physlib.SpaceAndTime.SpaceTime.Derivatives

/-!

# Riemann components of the static spheroidal metric

The Riemann components of `g = -f(ξ) dt² + f(ξ)⁻¹ dξ² + a²(sinh²ξ + sin²η) dη² +
a² sinh²ξ sin²η dφ²`, in closed form.

## i. Overview

The spheroidal chart shares its time and radial slots with every static diagonal metric, so the
components `R^t_{ξtξ}` and `R^ξ_{tξt}` take the profile alone: they are `-f''/(2f)` and `f f''/2`.
The two angular directions see the static part of the connection only, `Γ^ξ_{tt} = f f'/2`, and the
spheroidal scales `A² = a²(sinh²ξ + sin²η)` and `B² = a² sinh²ξ sin²η`.

Each component is computed from `CoordinateMetric.riemannComp_formula`. The two derivative terms are
either zero-valued table entries, whose derivatives vanish by `SpaceTime.deriv_eq_of_eventuallyEq`
together with `eventual_christoffel_eq`, or derivatives of the profile, which are the lemmas of
`Spheroidal/ChristoffelDeriv.lean`. The remaining contraction is expanded with
`Fintype.sum_sum_type` and closed by `field_simp` and `ring`.

## ii. Key results

- `SpheroidalMetric.riemann_txitxi` and `riemann_xitxit` : `R^t_{ξtξ} = -f''/(2f)` and
  `R^ξ_{tξt} = f f''/2`.
- `SpheroidalMetric.riemann_etatetat` and `riemann_tetateta` : the `η` pair,
  `a² f f' sinh ξ cosh ξ/(2A²)` and `-a² f' sinh ξ cosh ξ/2`.
- `SpheroidalMetric.riemann_phitphit` and `riemann_tphitphi` : the `φ` pair,
  `f f' cosh ξ/(2 sinh ξ)` and `-a² f' sinh ξ cosh ξ sin²η/2`.
- `SpheroidalMetric.riemann_etaxietaxi`, `riemann_phixiphixi`, `riemann_xiphixiphi` : the spatial
  components `R^η_{ξηξ}`, `R^φ_{ξφξ}` and `R^ξ_{φξφ}`, which the angular part of the Ricci trace
  requires.
- `SpheroidalMetric.riemann_xietaxieta`, `riemann_phietaphieta`, `riemann_etaphietaphi` : the
  remaining spatial components `R^ξ_{ηξη}`, `R^φ_{ηφη}` and `R^η_{φηφ}`, which complete the Ricci
  trace in the `η` and `φ` directions.
- `SpheroidalMetric.riemann_xiphietaphi` : the component `R^ξ_{φηφ}`, the only nonvanishing one
  whose two index pairs differ.

## iii. Table of contents

- A. The components `R^t_{ξtξ}` and `R^ξ_{tξt}`
- B. The components `R^t_{ηtη}` and `R^η_{tηt}`
- C. The components `R^t_{φtφ}` and `R^φ_{tφt}`
- D. The spatial components
- E. The component `R^ξ_{φηφ}`

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2) and Ch. 6 (Sec. 6.1).
  [ref: wald_1984_general_relativity]
* P. M. Morse and H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
  [ref: morse_feshbach_1953]
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open SpaceTime
open scoped SpaceTime

namespace Metrics.Spheroidal

namespace SpheroidalMetric

/-- The profile is eventually differentiable around a regular point whenever it is differentiable at
the radial coordinate there. -/
lemma eventual_metricFn_diff (S : SpheroidalMetric) {x : SpaceTime 3}
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s) :
    ∀ᶠ y in nhds x, DifferentiableAt ℝ S.metricFn (radialCoord y) := by
  have hR : ContinuousAt (fun y : SpaceTime 3 => radialCoord y) x :=
    (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x).continuousAt
  exact hR.tendsto.eventually hd

/-- The profile is eventually nonzero around a regular point, as it is continuous and nonzero
there. -/
lemma eventually_metricFn_ne (S : SpheroidalMetric) {x : SpaceTime 3} (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x)) :
    ∀ᶠ y in nhds x, S.metricFn (radialCoord y) ≠ 0 :=
  (hcont.comp (Lorentz.Vector.coord_differentiableAt (Sum.inr 0) x).continuousAt).eventually_ne hx.1

/-!

## A. The components `R^t_{ξtξ}` and `R^ξ_{tξt}`

With `ρ = t`, `σ = ξ`, `μ = t` and `ν = ξ`, the only derivative term is the radial derivative of
`Γ^t_{tξ}`, and for `R^ξ_{tξt}` that of `Γ^ξ_{tt}`; the connection products supply `-f'²/2`.

-/

/-- `R^t_{ξtξ} = -f''/(2f)` for the static spheroidal metric. -/
lemma riemann_txitxi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
    deriv_christoffel_ttxi S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
      (eventually_metricFn_ne S hx hcont)
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]; field_simp [a_ne_zero S hx, hx.1]; ring

/-- `R^ξ_{tξt} = f f''/2` for the static spheroidal metric. -/
lemma riemann_xitxit (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
    deriv_christoffel_xitt S x 0 hf hf' (eventual_metricFn_diff S hd)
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

## B. The components `R^t_{ηtη}` and `R^η_{tηt}`

With `ρ = η`, `σ = t`, `μ = t` and `ν = η`, both derivative terms vanish and the only surviving
product is `Γ^η_{ηξ} Γ^ξ_{tt}`.

-/

/-- `R^η_{tηt} = a² f f' sinh ξ cosh ξ/(2A²)` for the static spheroidal metric. -/
lemma riemann_etatetat (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) =
      S.a ^ 2 * S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) *
          Real.sinh (radialCoord x) * Real.cosh (radialCoord x) / (2 * S.scale x) := by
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
    sinh_sq_add_sin_sq_ne_zero S hx]

/-- `R^t_{ηtη} = -a² f' sinh ξ cosh ξ/2` for the static spheroidal metric. -/
lemma riemann_tetateta (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) =
      -(S.a ^ 2 * deriv S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
        Real.cosh (radialCoord x) / 2) := by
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

With `ρ = φ`, `σ = t`, `μ = t` and `ν = φ`, both derivative terms vanish and the only surviving
product is `Γ^φ_{φξ} Γ^ξ_{tt}`, which carries `coth ξ`.

-/

/-- `R^φ_{tφt} = f f' cosh ξ/(2 sinh ξ)` for the static spheroidal metric. -/
lemma riemann_phitphit (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) =
      S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) *
        Real.cosh (radialCoord x) / (2 * Real.sinh (radialCoord x)) := by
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
    sinh_ne_zero S hx, sin_ne_zero S hx]

/-- `R^t_{φtφ} = -a² f' sinh ξ cosh ξ sin²η/2` for the static spheroidal metric. -/
lemma riemann_tphitphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) =
      -(S.a ^ 2 * deriv S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
        Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2 / 2) := by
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

The Ricci trace in the angular directions needs the components that carry no time index. In this
chart the derivative terms are those of the angular symbols of sections B and C of
`Spheroidal/ChristoffelDeriv.lean`; the derivative of `Γ^ξ_{ξη}`, and of the three symbols that
vanish identically, drop out. The product terms are the ones the four `η` and `φ` directions pair
up in, and they are the only terms in `R^ξ_{ηξη}`.

-/

/-- `R^η_{ξηξ}` for the static spheroidal metric. -/
lemma riemann_etaxietaxi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) =
      -((S.a ^ 2 * (Real.cosh (radialCoord x) ^ 2 + Real.sinh (radialCoord x) ^ 2) *
            S.scale x -
          S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x)) *
            (S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x)))) /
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
  rw [h1, deriv_christoffel_etaxieta_symm S x hx hcont hd (Sum.inr 0)]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  set V := S.scale x with hV
  have hV0 : V ≠ 0 := by rw [hV]; exact hx.2.1
  field_simp [hV0, hx.1]
  ring

/-- `R^φ_{ξφξ}` for the static spheroidal metric. -/
lemma riemann_phixiphixi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) =
      -((S.a ^ 2 * ((Real.cosh (radialCoord x) ^ 2 + Real.sinh (radialCoord x) ^ 2) *
              Real.sin (polarAngle x) ^ 2) * S.axialScale x -
            S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
              Real.sin (polarAngle x) ^ 2) *
              (S.a ^ 2 * (2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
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
  rw [h1, deriv_christoffel_phixiphi_symm S x hx hcont hd (Sum.inr 0)]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  set W := S.axialScale x with hW
  have hW0 : W ≠ 0 := by rw [hW]; exact hx.2.2
  field_simp [hW0, hx.1]
  ring

/-- `R^ξ_{φξφ}` for the static spheroidal metric. -/
lemma riemann_xiphixiphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
  rw [h1, deriv_christoffel_xiphiphi S x hx hcont hd (Sum.inr 0)]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  set W := S.axialScale x with hW
  have hW0 : W ≠ 0 := by rw [hW]; exact hx.2.2
  field_simp [hW0, hx.1]
  ring

/-- `R^ξ_{ηξη}` for the static spheroidal metric. -/
lemma riemann_xietaxieta (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
  rw [h2, deriv_christoffel_xietaeta S x hx hcont hd (Sum.inr 0)]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]

/-- `R^φ_{ηφη}` for the static spheroidal metric. -/
lemma riemann_phietaphieta (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) =
      -((S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 *
              (Real.cos (polarAngle x) ^ 2 - Real.sin (polarAngle x) ^ 2)) *
            S.axialScale x -
          S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 *
              (Real.sin (polarAngle x) * Real.cos (polarAngle x))) *
            (S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 *
              (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))))) /
        S.axialScale x ^ 2) +
      (-(S.a ^ 2 * (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
              Real.sin (polarAngle x) ^ 2) / S.axialScale x *
            (S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
              Real.cosh (radialCoord x))) +
        (S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
              Real.cos (polarAngle x)) / S.axialScale x *
            (S.a ^ 2 * Real.sin (polarAngle x) * Real.cos (polarAngle x) / S.scale x) +
          -(S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
                Real.cos (polarAngle x)) / S.axialScale x *
              (S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
                Real.cos (polarAngle x)) / S.axialScale x)))) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h2 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 1) (Sum.inr 1)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h2, SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 1) (Filter.Eventually.of_forall (fun y =>
    CoordinateMetric.christoffel_symm S.toCoordinateMetric y (Sum.inr 2) (Sum.inr 2)
      (Sum.inr 1)))]
  rw [deriv_christoffel_phietaphi S x hx hcont hd (Sum.inr 1)]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
lemma riemann_etaphietaphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      (-(S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 *
              (Real.cos (polarAngle x) ^ 2 - Real.sin (polarAngle x) ^ 2)) *
            S.scale x) +
          S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 *
              (Real.sin (polarAngle x) * Real.cos (polarAngle x))) *
            (S.a ^ 2 * (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x)))) /
        S.scale x ^ 2 +
      (-(S.a ^ 2 * Real.sinh (radialCoord x) * Real.cosh (radialCoord x) / S.scale x *
            (S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
              Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2)) +
        (-(S.a ^ 2 * Real.sin (polarAngle x) * Real.cos (polarAngle x) / S.scale x *
              (S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
                Real.cos (polarAngle x) / S.scale x)) +
          S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
              Real.cos (polarAngle x) / S.scale x *
            (S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
                Real.cos (polarAngle x)) / S.axialScale x))) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h2 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 1) (Sum.inr 2)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h2, deriv_christoffel_etaphiphi S x hx hcont hd (Sum.inr 1)]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]

/-!

## E. The component `R^ξ_{φηφ}`

The last nonvanishing mixed component pairs the two angular directions. Its first derivative term is
the angular derivative of `Γ^ξ_{φφ}`, which `deriv_christoffel_xiphiphi` supplies, its second
differentiates the vanishing symbol `Γ^ξ_{ηφ}`, and the two surviving products are
`Γ^ξ_{ηη}Γ^η_{φφ}` and `Γ^ξ_{φφ}Γ^φ_{ηφ}`.

-/

/-- `R^ξ_{φηφ}` for the static spheroidal metric. -/
lemma riemann_xiphietaphi (S : SpheroidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      -(S.a ^ 2 * (S.metricFn (radialCoord x) *
          (Real.sinh (radialCoord x) * Real.cosh (radialCoord x) *
            (2 * Real.sin (polarAngle x) * Real.cos (polarAngle x))))) +
      (-(S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
          Real.cosh (radialCoord x))) *
        (-(S.a ^ 2 * Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
            Real.cos (polarAngle x) / S.scale x)) -
      (-(S.a ^ 2 * S.metricFn (radialCoord x) * Real.sinh (radialCoord x) *
          Real.cosh (radialCoord x) * Real.sin (polarAngle x) ^ 2)) *
        (S.a ^ 2 * (Real.sinh (radialCoord x) ^ 2 * Real.sin (polarAngle x) *
            Real.cos (polarAngle x)) / S.axialScale x) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)) x = 0 := by
    rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inr 2)
      (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [deriv_christoffel_xiphiphi S x hx hcont hd (Sum.inr 1), h1]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  ring

end SpheroidalMetric

end Metrics.Spheroidal

end GeneralRelativity
