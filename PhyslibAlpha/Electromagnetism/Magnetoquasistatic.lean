/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.Electromagnetism.ThreeDimension.MaxwellEquations
public import Physlib.SpaceAndTime.Space.Derivatives.Curl
import PhyslibAlpha.Electromagnetism.BoxChargeConservation
/-!

# The magnetoquasistatic equations

The equations of Maxwell for slowly varying fields in a conductor.

## i. Overview

In a good conductor the fields change slowly compared with the time in which light passes the
system, and the displacement current is small in comparison with the electric current. Transformers,
liquid metals and most of the large-scale motions of a plasma are described by the equations that
remain when the displacement current is neglected. These are Faraday's law, Ampère's law
`∇ ⨯ B = μ₀ J` and `∇ ⬝ B = 0`. Gauss's law for the electric field is not part of them, since it
only determines the small charge density.

The current density of a magnetoquasistatic field has no divergence. An electromagnetic potential
that satisfies Maxwell's equations, with an electric field that is constant in time, satisfies the
magnetoquasistatic equations exactly.

## ii. Key results

- `Electromagnetism.IsMagnetoquasistatic` : Faraday's law, Ampère's law without the displacement
  current, and `∇ ⬝ B = 0`.
- `Electromagnetism.IsMagnetoquasistatic.div_currentDensity` : The current density has no
  divergence.
- `Electromagnetism.IsMagnetoquasistatic.of_isExtrema` : A solution of Maxwell's equations with a
  steady electric field satisfies the magnetoquasistatic equations.

## iii. Table of contents

- A. The equations
- B. The current density
- C. The relation to Maxwell's equations

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, Cambridge
  University Press, 2017, Section 6.1, equations (6.1.28) to (6.1.30) on page 193.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

namespace Electromagnetism

open Space Time

/-!

## A. The equations

-/

/-- The electric field `E`, the magnetic field `B` and the current density `J` satisfy Faraday's
law, Ampère's law without the displacement current, and `∇ ⬝ B = 0`. These equations describe fields
that change slowly compared with the time in which light passes the system. -/
structure IsMagnetoquasistatic (𝓕 : FreeSpace) (E : ElectricField) (B : MagneticField)
    (J : CurrentDensity) : Prop where
  /-- Faraday's law `∂B/∂t = -∇ ⨯ E`. -/
  faraday : ∀ t x, ∂ₜ (fun t => B t x) t = -(∇ ⨯ E t) x
  /-- Ampère's law without the displacement current, `∇ ⨯ B = μ₀ J`. -/
  ampere : ∀ t x, (∇ ⨯ B t) x = 𝓕.μ₀ • J t x
  /-- The magnetic field has no divergence. -/
  div_magneticField : ∀ t x, (∇ ⬝ B t) x = 0
  /-- The electric field is differentiable in time and space. -/
  differentiable_electricField : Differentiable ℝ ↿E
  /-- The magnetic field is differentiable in time and space. -/
  differentiable_magneticField : Differentiable ℝ ↿B

/-!

## B. The current density

-/

namespace IsMagnetoquasistatic

variable {𝓕 : FreeSpace} {E : ElectricField} {B : MagneticField} {J : CurrentDensity} {t : Time}

/-- The current density is the curl of the magnetic field divided by the vacuum permeability. -/
lemma currentDensity_eq (h : IsMagnetoquasistatic 𝓕 E B J) (t : Time) :
    J t = 𝓕.μ₀⁻¹ • ∇ ⨯ B t := by
  funext x
  rw [Pi.smul_apply, h.ampere, inv_smul_smul₀ 𝓕.μ₀_ne_zero]

/-- The current density has no divergence when the displacement current is neglected. -/
lemma div_currentDensity (h : IsMagnetoquasistatic 𝓕 E B J) (hB : ContDiff ℝ 2 (B t)) :
    ∇ ⬝ J t = 0 := by
  rw [h.currentDensity_eq, div_smul _ _ ((curl_contDiff (n := 1) _ hB).differentiable one_ne_zero),
    div_of_curl_eq_zero _ hB, smul_zero]

/-!

## C. The relation to Maxwell's equations

-/

open ContDiff ThreeDimension in
/-- The fields of an electromagnetic potential that satisfies Maxwell's equations are
magnetoquasistatic if the electric field is constant in time. -/
lemma of_isExtrema {V : ElectromagneticPotential 3} {J₄ : LorentzCurrentDensity 3}
    (h : ElectromagneticPotential.IsExtrema 𝓕 V J₄) (hV : ContDiff ℝ ∞ V) (hJ : ContDiff ℝ ∞ J₄)
    (hE : ∀ t x, ∂ₜ (fun t => V.electricField 𝓕.c t x) t = 0) :
    IsMagnetoquasistatic 𝓕 (V.electricField 𝓕.c) (V.magneticField 𝓕.c)
      (J₄.currentDensity 𝓕.c) where
  faraday t x := by rw [faradayLaw V t x hV, neg_neg]
  ampere t x := by rw [ampereLaw V J₄ t x h hV hJ, hE, smul_zero, smul_zero, add_zero]
  div_magneticField t x := gaussLawMagnetic V t x hV
  differentiable_electricField := (ElectromagneticPotential.electricField_contDiff (n := 1)
    (hV.of_le (by norm_num))).differentiable one_ne_zero
  differentiable_magneticField := by
    rw [V.magneticField_eq_magneticFieldMatrix (hV.differentiable (by simp))]
    exact differentiable_euclidean.mpr fun i =>
      (V.magneticFieldMatrix_differentiable (hV.of_le ENat.LEInfty.out) (i + 1, i + 2)).neg

end IsMagnetoquasistatic

end Electromagnetism
