/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Parabolic.Tables
public import PhyslibAlpha.Relativity.General.Metrics.Parabolic.ChristoffelDeriv
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Riemann

/-!

# Riemann components of the static parabolic metric

The Riemann components of `g = -f(σ) dt² + f(σ)⁻¹ dσ² + (σ² + τ²) dτ² + σ²τ² dφ²` that carry
exactly one time index, in closed form.

## i. Overview

The parabolic chart shares its time and radial slots with every static diagonal metric, so the
components `R^t_{σtσ}` and `R^σ_{tσt}` take the profile alone: they are `-f''/(2f)` and `f f''/2`.
The axial directions pick up the parabolic scales `A² = σ² + τ²` and `B² = σ²τ²` and the axial
connection, which is where this chart differs from the spheroidal and hyperboloidal ones.

Each component is computed from `CoordinateMetric.riemannComp_formula`. The derivative terms are
either vanishing table entries, whose derivatives are zero by `SpaceTime.deriv_congr_nhds` together
with `eventual_christoffel_eq`, or derivatives of the profile, which are the lemmas of
`Parabolic/ChristoffelDeriv.lean`. The remaining contraction is expanded with
`Fintype.sum_sum_type` and closed by `field_simp` and `ring`.

## ii. Key results

- `ParabolicMetric.riemann_ttrtr` and `riemann_rtrt` : `R^t_{σtσ} = -f''/(2f)` and
  `R^σ_{tσt} = f f''/2`.
- `ParabolicMetric.riemann_thetathetat` and `riemann_tthetattheta` : the `τ` pair,
  `f f' σ/(2A²)` and `-f'σ/2`.
- `ParabolicMetric.riemann_phiphit` and `riemann_tphitphi` : the `φ` pair,
  `f f'/(2σ)` and `-f'στ²/2`.

## iii. Table of contents

- A. The components `R^t_{σtσ}` and `R^σ_{tσt}`
- B. The components `R^t_{τtτ}` and `R^τ_{tτt}`
- C. The components `R^t_{φtφ}` and `R^φ_{tφt}`

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2) and Ch. 6 (Sec. 6.1).
  [ref: wald_1984_general_relativity]
* P. M. Morse and R. H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

namespace Metrics.Parabolic

namespace ParabolicMetric

/-!

## A. The components `R^t_{σtσ}` and `R^σ_{tσt}`

With `ρ = t`, `σ = σ`, `μ = t` and `ν = σ`, the only derivative term is the radial derivative of
`Γ^t_{tσ}`, and for `R^σ_{tσt}` that of `Γ^σ_{tt}`; the connection products supply `-f'²/2`.

-/

/-- `R^t_{σtσ} = -f''/(2f)` for the static parabolic metric. -/
lemma riemann_ttrtr (S : ParabolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x))
    (hf' : DifferentiableAt ℝ (deriv S.metricFn) (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 0) (Sum.inl 0) (Sum.inr 0) =
      -(deriv (deriv S.metricFn) (radialCoord x)) / (2 * S.metricFn (radialCoord x)) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 0) (Sum.inr 0)) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds (Sum.inl 0) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inl 0) (Sum.inr 0)) x =
      (deriv (deriv S.metricFn) (radialCoord x) * (2 * S.metricFn (radialCoord x)) -
          deriv S.metricFn (radialCoord x) * (2 * deriv S.metricFn (radialCoord x))) /
        (2 * S.metricFn (radialCoord x)) ^ 2 :=
    deriv_christoffel_ttr S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
      (eventually_metricFn_ne S hx hcont)
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  field_simp [hx.1]
  ring

/-- `R^σ_{tσt} = f f''/2` for the static parabolic metric. -/
lemma riemann_rtrt (S : ParabolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
    deriv_christoffel_rtt S x 0 hf hf' (eventual_metricFn_diff S hd)
  have h2 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 0) (Sum.inr 0) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds (Sum.inl 0) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  field_simp [hx.1]
  ring

/-!

## B. The components `R^t_{τtτ}` and `R^τ_{tτt}`

With `ρ = τ` both derivative terms vanish and the only surviving product is `Γ^t_{σt} Γ^σ_{ττ}`;
the profile cancels because `Γ^σ_{ττ} = -fσ`, leaving the scale `A² = σ² + τ²` and `σ`.

-/

/-- `R^τ_{tτt} = f f' σ/(2A²)` for the static parabolic metric. -/
lemma riemann_thetathetat (S : ParabolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) =
      S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) * radialCoord x /
        (2 * S.scale x) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inr 1) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inl 0) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds (Sum.inr 1) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 1) (Sum.inr 1) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds (Sum.inl 0) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  field_simp [hx.1, hx.2.1]

/-- `R^t_{τtτ} = -f'σ/2` for the static parabolic metric. -/
lemma riemann_tthetattheta (S : ParabolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 1) (Sum.inl 0) (Sum.inr 1) =
      -(deriv S.metricFn (radialCoord x) * radialCoord x / 2) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 1) (Sum.inr 1)) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds (Sum.inl 0) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 1) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inl 0) (Sum.inr 1)) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds (Sum.inr 1) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  field_simp [hx.1]

/-!

## C. The components `R^t_{φtφ}` and `R^φ_{tφt}`

With `ρ = φ` the same products survive as for `ρ = τ`, but here `Γ^σ_{φφ} = -fστ²` keeps an extra
`τ²` and the reciprocal symbol `Γ^φ_{σφ} = 1/σ` removes it again, so the time slot carries
`f'στ²/2` while the axial slot collapses to `f f'/(2σ)`.

-/

/-- `R^φ_{tφt} = f f'/(2σ)` for the static parabolic metric. -/
lemma riemann_phiphit (S : ParabolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) =
      S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) / (2 * radialCoord x) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inl 0) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds (Sum.inr 2) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inr 2) (Sum.inr 2) (Sum.inl 0)) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds (Sum.inl 0) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  have hσ : radialCoord x ≠ 0 := fun h0 => hx.2.2 (by simp [axialScale, h0])
  field_simp [hx.1, hσ]

/-- `R^t_{φtφ} = -f'στ²/2` for the static parabolic metric. -/
lemma riemann_tphitphi (S : ParabolicMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) (Sum.inr 2) =
      -(deriv S.metricFn (radialCoord x) * radialCoord x * polarAngle x ^ 2 / 2) := by
  rw [CoordinateMetric.riemannComp_formula]
  have h1 : ∂_ (Sum.inl 0) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inr 2) (Sum.inr 2)) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds (Sum.inl 0) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  have h2 : ∂_ (Sum.inr 2) (fun y =>
      S.toCoordinateMetric.christoffel y (Sum.inl 0) (Sum.inl 0) (Sum.inr 2)) x = 0 := by
    rw [SpaceTime.deriv_congr_nhds (Sum.inr 2) (eventual_christoffel_eq S x hx hcont hd _ _ _)]
    simp [christoffel]
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  field_simp [hx.1]

end ParabolicMetric

end Metrics.Parabolic

end GeneralRelativity
