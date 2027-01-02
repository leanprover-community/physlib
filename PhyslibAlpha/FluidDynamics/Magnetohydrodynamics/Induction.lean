/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.FluidDynamics.Basic
public import Physlib.SpaceAndTime.Space.CrossProduct
public import PhyslibAlpha.Electromagnetism.Magnetoquasistatic
import PhyslibAlpha.Electromagnetism.BoxChargeConservation
import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
import PhyslibAlpha.SpaceAndTime.TimeAndSpace.FixedTime
/-!

# The induction equation

The evolution of the magnetic field in a conducting fluid.

## i. Overview

A plasma or a liquid metal that moves slowly compared with light carries its magnetic field along
with it, and electrical resistance lets the field diffuse through the fluid. Both effects are
contained in one evolution equation for the magnetic field, the induction equation of
magnetohydrodynamics.

For slow motion the electric field `E`, the magnetic field `B` and the current density `J` satisfy
the magnetoquasistatic equations `Electromagnetism.IsMagnetoquasistatic`, without the displacement
current. The motion of the fluid enters through Ohm's law `E + u ⨯ B = η J`, where `u` is the
velocity of the fluid and `η` its resistivity. The magnetic field then satisfies
`∂B/∂t = ∇ ⨯ (u ⨯ B) + (η / μ₀) Δ B`. The first term describes the transport of the field by the
fluid, and the second one the diffusion of the field. In an ideal fluid `η = 0` and only the first
term remains.

## ii. Key results

- `Electromagnetism.IsMagnetoquasistatic.ideal_induction_equation` : The induction equation of an
  ideally conducting fluid.
- `Electromagnetism.IsMagnetoquasistatic.resistive_induction_equation` : The induction equation of a
  fluid with a constant resistivity.

## iii. Table of contents

- A. An ideally conducting fluid
- B. A fluid with resistivity

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, Cambridge
  University Press, 2017: Section 6.1, equation (6.1.33) on page 194, for Ohm's law, and
  Section 6.3, equation (6.3.4) on page 196, for the induction equation with the conductivity
  `1 / η`. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

namespace Electromagnetism.IsMagnetoquasistatic

open FluidDynamics Matrix Space Time

variable {𝓕 : FreeSpace} {E : ElectricField} {B : MagneticField} {J : CurrentDensity}
  {u : VelocityField 3} {t : Time}

/-!

## A. An ideally conducting fluid

-/

/-- The magnetic field of an ideally conducting fluid changes only by transport with the fluid. -/
lemma ideal_induction_equation (h : IsMagnetoquasistatic 𝓕 E B J) (hu : Differentiable ℝ (u t))
    (ohm : ∀ x, E t x + u t x ⨯ₑ₃ B t x = 0) (x : Space) :
    ∂ₜ (fun t => B t x) t = (∇ ⨯ fun x => u t x ⨯ₑ₃ B t x) x := by
  have hB := TimeAndSpace.differentiable_fixedTime h.differentiable_magneticField t
  have hE : E t = -fun x => u t x ⨯ₑ₃ B t x := funext fun x => eq_neg_of_add_eq_zero_left (ohm x)
  rw [h.faraday, hE, curl_neg _ (differentiable_fun_cross hu hB), Pi.neg_apply, neg_neg]

/-!

## B. A fluid with resistivity

-/

/-- The magnetic field of a fluid with a constant resistivity `η` changes by transport with the
fluid and by diffusion. -/
lemma resistive_induction_equation (h : IsMagnetoquasistatic 𝓕 E B J) (hu : Differentiable ℝ (u t))
    (hB : ContDiff ℝ 2 (B t)) {η : ℝ} (ohm : ∀ x, E t x + u t x ⨯ₑ₃ B t x = η • J t x) (x : Space) :
    ∂ₜ (fun t => B t x) t = (∇ ⨯ fun x => u t x ⨯ₑ₃ B t x) x + (η / 𝓕.μ₀) • Δᵥ (B t) x := by
  have hcross := differentiable_fun_cross hu (hB.differentiable two_ne_zero)
  have hcurl : Differentiable ℝ (∇ ⨯ B t) :=
    (curl_contDiff (n := 1) _ hB).differentiable one_ne_zero
  have hdiv : ∇ ⬝ B t = 0 := funext (h.div_magneticField t)
  have hgrad : ∇ (0 : Space → ℝ) = 0 := grad_zero
  have hE : E t = (-fun x => u t x ⨯ₑ₃ B t x) + (η / 𝓕.μ₀) • ∇ ⨯ B t := by
    funext x
    rw [eq_sub_of_add_eq (ohm x), h.currentDensity_eq, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      Pi.smul_apply, smul_smul, div_eq_mul_inv]
    abel
  rw [h.faraday, hE, curl_add _ _ hcross.neg (hcurl.const_smul _), curl_neg _ hcross,
    curl_smul _ _ hcurl, curl_of_curl _ hB, hdiv, hgrad]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, zero_sub, smul_neg, neg_add, neg_neg]

end Electromagnetism.IsMagnetoquasistatic
