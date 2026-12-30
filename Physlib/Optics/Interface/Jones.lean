/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Optics.Interface.Fresnel
public import Physlib.Optics.Polarization.Jones

/-!

# Fresnel Jones Matrices for Planar Interfaces

Diagonal Jones-matrix representation of Fresnel reflection and transmission at a lossless planar
dielectric interface, with an energy balance for arbitrary incident Jones vectors.
The transmitted intensity carries the refractive-index and direction-cosine factor appropriate
for flux through the interface.

## i. Overview

Each beam uses its own transverse basis. The common s axis (index `0`) is normal to the
incidence plane. The p axis (index `1`) lies in that plane and is chosen so the basis has
the same handedness relative to each propagation direction. At normal incidence choose any
incidence plane through the normal. The reflected p axis then reverses, explaining the sign
`r_p = -r_s` in this convention. Reflection and transmission act diagonally in these bases.

## ii. Key results

- `Optics.Interface.SnellGeometry.reflectionJonesMatrix` : Diagonal `(r_s, r_p)` Jones matrix.
- `Optics.Interface.SnellGeometry.transmissionJonesMatrix` : Diagonal `(t_s, t_p)` Jones matrix.
- `Optics.Interface.SnellGeometry.intensity_balance` : Vector-level Fresnel energy balance.

## iii. Table of contents

- A. Diagonal reflection and transmission Jones matrices
- B. Vector-level Fresnel intensity conservation

## iv. References

- M. Born and E. Wolf, *Principles of Optics*, 7th expanded ed., §1.5. [ref: born_wolf_optics]
- D. H. Goldstein, *Polarized Light*, 3rd ed., Chapter 10. [ref: goldstein_polarized_light]

-/

@[expose] public section

namespace Optics
namespace Interface
namespace SnellGeometry

variable {I : PlanarDielectricInterface}

/-!

## A. Diagonal reflection and transmission Jones matrices

-/

/-- Reflection Jones matrix in the `(s, p)` basis (`0 ↦ s`, `1 ↦ p`). -/
noncomputable def reflectionJonesMatrix (g : SnellGeometry I) : JonesMatrix :=
  ⟨Matrix.diagonal ![(g.reflectionCoeff .s : ℂ), (g.reflectionCoeff .p : ℂ)]⟩

/-- Transmission Jones matrix in the `(s, p)` basis (`0 ↦ s`, `1 ↦ p`). -/
noncomputable def transmissionJonesMatrix (g : SnellGeometry I) : JonesMatrix :=
  ⟨Matrix.diagonal ![(g.transmissionCoeff .s : ℂ), (g.transmissionCoeff .p : ℂ)]⟩

lemma reflectionJonesMatrix_smul_s (g : SnellGeometry I) (v : JonesVector) :
    (g.reflectionJonesMatrix • v).val 0 = (g.reflectionCoeff .s : ℂ) * v.val 0 := by
  simp [reflectionJonesMatrix, WithLp.ofLp_smul, Matrix.smul_eq_mulVec, Matrix.mulVec_diagonal]

lemma reflectionJonesMatrix_smul_p (g : SnellGeometry I) (v : JonesVector) :
    (g.reflectionJonesMatrix • v).val 1 = (g.reflectionCoeff .p : ℂ) * v.val 1 := by
  simp [reflectionJonesMatrix, WithLp.ofLp_smul, Matrix.smul_eq_mulVec, Matrix.mulVec_diagonal]

lemma transmissionJonesMatrix_smul_s (g : SnellGeometry I) (v : JonesVector) :
    (g.transmissionJonesMatrix • v).val 0 = (g.transmissionCoeff .s : ℂ) * v.val 0 := by
  simp [transmissionJonesMatrix, WithLp.ofLp_smul, Matrix.smul_eq_mulVec, Matrix.mulVec_diagonal]

lemma transmissionJonesMatrix_smul_p (g : SnellGeometry I) (v : JonesVector) :
    (g.transmissionJonesMatrix • v).val 1 = (g.transmissionCoeff .p : ℂ) * v.val 1 := by
  simp [transmissionJonesMatrix, WithLp.ofLp_smul, Matrix.smul_eq_mulVec, Matrix.mulVec_diagonal]

/-- At Brewster incidence the reflected field has no p component, even for an
incident superposition with arbitrary relative phase. -/
lemma reflectionJonesMatrix_smul_p_of_brewster (g : SnellGeometry I)
    (h : g.θ₁ + g.θ₂ = Real.pi / 2) (v : JonesVector) :
    (g.reflectionJonesMatrix • v).val 1 = 0 := by
  rw [g.reflectionJonesMatrix_smul_p, g.reflectionCoeff_p_eq_zero_of_brewster h]
  simp

/-!

## B. Vector-level Fresnel intensity conservation

-/

/-- Vector-level energy conservation `‖r • v‖² + (n₂ cos θ₂ / (n₁ cos θ₁)) ‖t • v‖² = ‖v‖²`
for an arbitrary incident Jones vector. -/
lemma intensity_balance (g : SnellGeometry I) (v : JonesVector) :
    (g.reflectionJonesMatrix • v).intensity +
        ((I.n₂ * Real.cos g.θ₂) / (I.n₁ * Real.cos g.θ₁)) *
          (g.transmissionJonesMatrix • v).intensity =
      v.intensity := by
  simp only [JonesVector.intensity, JonesVector.norm_eq_val, PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_two]
  rw [g.reflectionJonesMatrix_smul_s, g.reflectionJonesMatrix_smul_p,
    g.transmissionJonesMatrix_smul_s, g.transmissionJonesMatrix_smul_p]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  calc
    _ = (g.reflectance .s + g.transmittance .s) * ‖v.val 0‖ ^ 2 +
          (g.reflectance .p + g.transmittance .p) * ‖v.val 1‖ ^ 2 := by
        simp only [reflectance, transmittance]; ring
    _ = ‖v.val 0‖ ^ 2 + ‖v.val 1‖ ^ 2 := by
        simp [g.reflectance_add_transmittance]

end SnellGeometry
end Interface
end Optics
