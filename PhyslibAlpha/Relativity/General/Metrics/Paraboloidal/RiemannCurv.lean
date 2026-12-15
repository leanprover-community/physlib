/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Paraboloidal.Tables
public import PhyslibAlpha.Relativity.General.Metrics.Paraboloidal.ChristoffelDeriv
public import PhyslibAlpha.Relativity.General.CoordinateMetric.Riemann

/-!

# Riemann components of the static paraboloidal metric

The Riemann components of `g = -f(σ) dt² + f(σ)⁻¹ dσ² + (σ² + τ²) dτ² + σ²τ² dφ²`, in closed
form.

## i. Overview

The paraboloidal chart shares its time and radial slots with every static diagonal metric, so the
components `R^t_{σtσ}` and `R^σ_{tσt}` take the profile alone: they are `-f''/(2f)` and `f f''/2`.
The axial directions pick up the paraboloidal scales `A² = σ² + τ²` and `B² = σ²τ²` and the axial
connection, which is where this chart differs from the spheroidal and hyperboloidal ones.

Each component is computed from `CoordinateMetric.riemannComp_formula`. The derivative terms are
either vanishing table entries, whose derivatives are zero by `SpaceTime.deriv_congr_nhds` together
with `eventual_christoffel_eq`, or derivatives of the profile, which are the lemmas of
`Paraboloidal/ChristoffelDeriv.lean`. The remaining contraction is expanded with
`Fintype.sum_sum_type` and closed by `field_simp` and `ring`.

## ii. Key results

- `ParaboloidalMetric.riemann_tsigmatsigma` and `riemann_sigmatsigmat` : `R^t_{σtσ} = -f''/(2f)` and
  `R^σ_{tσt} = f f''/2`.
- `ParaboloidalMetric.riemann_tauttaut` and `riemann_ttauttau` : the `τ` pair,
  `f f' σ/(2A²)` and `-f'σ/2`.
- `ParaboloidalMetric.riemann_phitphit` and `riemann_tphitphi` : the `φ` pair,
  `f f'/(2σ)` and `-f'στ²/2`.
- `ParaboloidalMetric.riemann_sigmatausigmatau`, `riemann_tausigmatausigma`,
  `riemann_sigmaphisigmaphi`, `riemann_phisigmaphisigma`, `riemann_tauphitauphi`,
  `riemann_phitauphitau` : the six principal spatial components.
- `ParaboloidalMetric.riemann_sigmaphitauphi` and `riemann_tauphisigmaphi` : the two components
  that mix the axial indices `τ` and `φ`, which do not vanish because the scale couples the axial
  coordinates.

## iii. Table of contents

- A. The components `R^t_{σtσ}` and `R^σ_{tσt}`
- B. The components `R^t_{τtτ}` and `R^τ_{tτt}`
- C. The components `R^t_{φtφ}` and `R^φ_{tφt}`
- D. The spatial components
- E. The components that mix the axial indices

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2) and Ch. 6 (Sec. 6.1).
  [ref: wald_1984_general_relativity]
* P. M. Morse and R. H. Feshbach, *Methods of Theoretical Physics* (1953), Ch. 5 (Sec. 5.1).
-/

@[expose] public section

namespace GeneralRelativity

open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime

-- The branches of `repeat first` in the spatial components are tried on every goal, so the linters
-- report the ones that do not apply to a particular component.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Metrics.Paraboloidal

namespace ParaboloidalMetric

/-!

## A. The components `R^t_{σtσ}` and `R^σ_{tσt}`

With `ρ = t`, `σ = σ`, `μ = t` and `ν = σ`, the only derivative term is the radial derivative of
`Γ^t_{tσ}`, and for `R^σ_{tσt}` that of `Γ^σ_{tt}`; the connection products supply `-f'²/2`.

-/

/-- `R^t_{σtσ} = -f''/(2f)` for the static paraboloidal metric. -/
lemma riemann_tsigmatsigma (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
    deriv_christoffel_ttsigma S x 0 hf hx.1 hf' (eventual_metricFn_diff S hd)
      (eventually_metricFn_ne S hx hcont)
  rw [h1, h2]
  simp only [christoffel_eq S x hx hf]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [christoffel]
  field_simp [hx.1]
  ring

/-- `R^σ_{tσt} = f f''/2` for the static paraboloidal metric. -/
lemma riemann_sigmatsigmat (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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
    deriv_christoffel_sigmatt S x 0 hf hf' (eventual_metricFn_diff S hd)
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

/-- `R^τ_{tτt} = f f' σ/(2A²)` for the static paraboloidal metric. -/
lemma riemann_tauttaut (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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

/-- `R^t_{τtτ} = -f'σ/2` for the static paraboloidal metric. -/
lemma riemann_ttauttau (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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

/-- `R^φ_{tφt} = f f'/(2σ)` for the static paraboloidal metric. -/
lemma riemann_phitphit (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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

/-- `R^t_{φtφ} = -f'στ²/2` for the static paraboloidal metric. -/
lemma riemann_tphitphi (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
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

/-!

## D. The spatial components

The principal spatial components are `R^σ_{τστ}`, `R^τ_{στσ}`, `R^σ_{φσφ}`, `R^φ_{σφσ}`,
`R^τ_{φτφ}` and `R^φ_{τφτ}`; their derivative terms are the spatial derivatives of
`Paraboloidal/ChristoffelDeriv.lean` and their values carry the scale `A² = σ² + τ²`.

-/

/-- `R^σ_{τστ}` for the static paraboloidal metric. -/
lemma riemann_sigmatausigmatau (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) =
      -S.metricFn (radialCoord x) +
          S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) * radialCoord x *
            (S.metricFn (radialCoord x))⁻¹ * (1 / 2) +
          S.metricFn (radialCoord x) * radialCoord x ^ 2 * (S.scale x)⁻¹ -
        deriv S.metricFn (radialCoord x) * radialCoord x := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf

/-- `R^τ_{στσ}` for the static paraboloidal metric. -/
lemma riemann_tausigmatausigma (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 1) (Sum.inr 0) (Sum.inr 1) (Sum.inr 0) =
      -(polarAngle x ^ 2 * (S.scale x)⁻¹ ^ 2) +
        radialCoord x * (S.scale x)⁻¹ * deriv S.metricFn (radialCoord x) *
          (S.metricFn (radialCoord x))⁻¹ * (-1 / 2) := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf

/-- `R^σ_{φσφ}` for the static paraboloidal metric. -/
lemma riemann_sigmaphisigmaphi (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) =
      S.metricFn (radialCoord x) * deriv S.metricFn (radialCoord x) * radialCoord x *
            polarAngle x ^ 2 * (S.metricFn (radialCoord x))⁻¹ * (1 / 2) +
          S.metricFn (radialCoord x) * radialCoord x * polarAngle x ^ 2 * (radialCoord x)⁻¹ -
        S.metricFn (radialCoord x) * polarAngle x ^ 2 -
      deriv S.metricFn (radialCoord x) * radialCoord x * polarAngle x ^ 2 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf

/-- `R^φ_{σφσ}` for the static paraboloidal metric. -/
lemma riemann_phisigmaphisigma (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) (Sum.inr 0) =
      (radialCoord x)⁻¹ * deriv S.metricFn (radialCoord x) * (S.metricFn (radialCoord x))⁻¹ *
        (-1 / 2) := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf

/-- `R^τ_{φτφ}` for the static paraboloidal metric. -/
lemma riemann_tauphitauphi (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      radialCoord x ^ 2 * polarAngle x * (S.scale x)⁻¹ * (polarAngle x)⁻¹ -
          radialCoord x ^ 2 * polarAngle x ^ 2 * (S.scale x)⁻¹ * S.metricFn (radialCoord x) -
        radialCoord x ^ 4 * (S.scale x)⁻¹ ^ 2 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf

/-- `R^φ_{τφτ}` for the static paraboloidal metric. -/
lemma riemann_phitauphitau (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) (Sum.inr 1) =
      polarAngle x * (polarAngle x)⁻¹ * (S.scale x)⁻¹ -
        radialCoord x * (radialCoord x)⁻¹ * S.metricFn (radialCoord x) := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf

/-!

## E. The components that mix the axial indices

The scale `A² = σ² + τ²` couples the two axial coordinates, so two further components,
`R^σ_{φτφ}` and `R^τ_{φσφ}`, do not vanish either.

-/

/-- `R^σ_{φτφ}`, the component that mixes the two axial indices in the upper slot `σ`. -/
lemma riemann_sigmaphitauphi (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 0) (Sum.inr 2) (Sum.inr 1) (Sum.inr 2) =
      -(S.metricFn (radialCoord x) * radialCoord x * polarAngle x * 2) +
          S.metricFn (radialCoord x) * radialCoord x * polarAngle x ^ 2 * (polarAngle x)⁻¹ +
        S.metricFn (radialCoord x) * radialCoord x ^ 3 * polarAngle x * (S.scale x)⁻¹ := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf

/-- `R^τ_{φσφ}`, the component that mixes the two axial indices in the upper slot `τ`. -/
lemma riemann_tauphisigmaphi (S : ParaboloidalMetric) (x : SpaceTime 3) (hx : x ∈ S.regular)
    (hcont : ContinuousAt S.metricFn (radialCoord x))
    (hd : ∀ᶠ s in nhds (radialCoord x), DifferentiableAt ℝ S.metricFn s)
    (hf : DifferentiableAt ℝ S.metricFn (radialCoord x)) :
    S.toCoordinateMetric.riemannComp x (Sum.inr 1) (Sum.inr 2) (Sum.inr 0) (Sum.inr 2) =
      -(radialCoord x * polarAngle x ^ 3 * (S.scale x)⁻¹ ^ 2 * 2) +
          radialCoord x ^ 2 * polarAngle x * (S.scale x)⁻¹ * (radialCoord x)⁻¹ -
        radialCoord x ^ 3 * polarAngle x * (S.scale x)⁻¹ ^ 2 := by
  rw [CoordinateMetric.riemannComp_formula]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three]
  repeat first
    | rw [deriv_christoffel_tausigmatau_any S x hx]
    | rw [deriv_christoffel_tautautau_any S x hx]
    | rw [deriv_christoffel_tauphiphi_any S x hx]
    | rw [deriv_christoffel_sigmatautau_any S x hf]
    | rw [deriv_christoffel_sigmaphiphi_any S x hf]
    | rw [deriv_christoffel_phisigmaphi_any S x hx]
    | rw [deriv_christoffel_phitauphi_any S x hx]
    | rw [deriv_christoffel_ttsigma_symm S x 0]
    | rw [deriv_christoffel_tausigmatau_symm S x]
    | rw [deriv_christoffel_phisigmaphi_symm S x]
    | rw [deriv_christoffel_phitauphi_symm S x]
  repeat first
    | (rw [SpaceTime.deriv_congr_nhds _
          (eventual_christoffel_eq S x hx hcont hd _ _ _)];
       simp (config := { failIfUnchanged := false }) [christoffel])
  simp only [christoffel_eq S x hx hf]
  simp (config := { failIfUnchanged := false }) [christoffel]
  ring_nf

end ParaboloidalMetric

end Metrics.Paraboloidal

end GeneralRelativity
