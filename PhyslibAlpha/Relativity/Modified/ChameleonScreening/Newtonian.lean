/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.NewtonianPerturbation
public import PhyslibAlpha.Relativity.Modified.ChameleonScreening.ThinShell

/-!

# Chameleon screening in weak-field spacetime

Chameleon thin-shell quantities on `SpaceTime 3` and their weak-field Newtonian potential.

## i. Overview

The thin-shell parameter and fifth-force ratio use the Newtonian surface potential `Φ` of a
spherical body. On a constant-time slice of `SpaceTime 3`, the exterior Newtonian potential of a
body with radius `R` and surface potential `Φ` is `Φ R / r`, where `r` is the spatial radius. This
is the potential that enters the weak-field metric through the isotropic perturbation
`h_{μν} = -2 Φ δ_{μν}` of `GeneralRelativity.Metrics.Linearized.newtonianPerturbation`.

This module defines the spatial radius and exterior Newtonian potential on `SpaceTime 3`. It shows
that on the body surface the potential equals `Φ`, that the thin-shell parameter evaluated with the
exterior potential equals the parameter for the surface potential, and that the diagonal weak-field
metric perturbation on the surface is `-2 Φ`.

## ii. Key results

- `spatialRadius`, `exteriorNewtonianPotential` : spatial radius and exterior Newtonian potential
  on `SpaceTime 3`.
- `exteriorNewtonianPotential_surface` : the exterior potential equals `Φ` on the body surface.
- `thinShellParameter_exterior_surface` : the thin-shell parameter uses the same surface potential
  as the weak-field Newtonian metric.
- `newtonianPerturbation_exterior_diag` : the diagonal weak-field perturbation on the surface is
  `h_{μμ} = -2 Φ`.

## iii. Table of contents

- A. Spacetime embedding of the Newtonian potential

## iv. References

* Justin Khoury and Amanda Weltman, *Chameleon Fields: Awaiting Surprises for Tests of Gravity in
  Space*, *Physical Review Letters* (2004), pp. 1-4 (https://arxiv.org/pdf/astro-ph/0309300#page=1).
  [ref: KhouryWeltman2004]
* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
-/

@[expose] public section

namespace GeneralRelativity.Modified

namespace ChameleonScreening

/-!

## A. Spacetime embedding of the Newtonian potential

The exterior Newtonian potential and the weak-field metric perturbation are written on
`SpaceTime 3`, with the same surface potential `Φ` that enters the chameleon thin-shell formulas.

-/

/-- Spatial radius `r = √(x₁² + x₂² + x₃²)` of a spacetime point. -/
noncomputable def spatialRadius (x : SpaceTime 3) : ℝ :=
  Real.sqrt (∑ i : Fin 3, (x (Sum.inr i)) ^ 2)

/-- Exterior Newtonian potential `Φ R / r` outside a spherical body of radius `R` and surface
potential `Φ`. -/
noncomputable def exteriorNewtonianPotential (Phi R : ℝ) (x : SpaceTime 3) : ℝ :=
  Phi * R / spatialRadius x

/-- On the body surface `r = R`, the exterior Newtonian potential equals the surface potential
`Φ`. -/
lemma exteriorNewtonianPotential_surface (Phi R : ℝ) (hR : R ≠ 0) (x : SpaceTime 3)
    (hx : spatialRadius x = R) : exteriorNewtonianPotential Phi R x = Phi := by
  simp [exteriorNewtonianPotential, hx, hR]

/-- On the body surface, the chameleon thin-shell parameter evaluated with the exterior Newtonian
potential equals the parameter evaluated with the surface potential `Φ`. -/
lemma thinShellParameter_exterior_surface (deltaPhi β M Phi R : ℝ) (hR : R ≠ 0)
    (x : SpaceTime 3) (hx : spatialRadius x = R) :
    thinShellParameter deltaPhi β M (exteriorNewtonianPotential Phi R x) =
      thinShellParameter deltaPhi β M Phi := by
  rw [exteriorNewtonianPotential_surface Phi R hR x hx]

/-- On the body surface, the weak-field metric perturbation of the exterior Newtonian potential
has diagonal components `h_{μμ} = -2 Φ`. -/
lemma newtonianPerturbation_exterior_diag (Phi R : ℝ) (hR : R ≠ 0) (x : SpaceTime 3)
    (hx : spatialRadius x = R) (μ : Fin 1 ⊕ Fin 3) :
    (GeneralRelativity.Metrics.Linearized.newtonianPerturbation
        (exteriorNewtonianPotential Phi R)).hComp x μ μ = -2 * Phi := by
  rw [GeneralRelativity.Metrics.Linearized.newtonianPerturbation_hComp_self]
  rw [exteriorNewtonianPotential_surface Phi R hR x hx]

end ChameleonScreening

end GeneralRelativity.Modified
