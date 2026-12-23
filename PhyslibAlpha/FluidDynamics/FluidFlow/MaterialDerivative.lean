/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.FluidDynamics.FluidFlow.Kinematics
public import Physlib.FluidDynamics.FluidFlow.Momentum
import PhyslibAlpha.SpaceAndTime.TimeAndSpace.FixedTime
/-!

# Rules for the material derivative

The material derivative in coordinates, its product rule and chain rule, and the components of the
material acceleration.

## i. Overview

The rate of change of a quantity `g` seen by an observer who moves with a fluid of velocity `u`
is the material derivative `D_t g = ∂g/∂t + u ⬝ ∇ g`, `FluidDynamics.FluidFlow.materialDerivative`
of Physlib. Written as a sum over the coordinates it is `∂g/∂t + ∑ u_j ∂g/∂x_j`. It obeys the
product rule and the chain rule of ordinary derivatives.

The material acceleration `Du/Dt = ∂u/∂t + (u ⬝ ∇) u` of Physlib is a vector. Where the velocity
is differentiable, its component `i` is the material derivative of the component `u_i`.

All statements are pointwise and assume the differentiability that they need at the point.

## ii. Key results

- `FluidDynamics.FluidFlow.materialDerivative_apply` : The material derivative as a sum over the
  coordinates.
- `FluidDynamics.FluidFlow.materialDerivative_mul`,
  `FluidDynamics.FluidFlow.materialDerivative_comp` : The product rule and the chain rule.
- `FluidDynamics.FluidFlow.materialAcceleration_apply` : The components of the material
  acceleration are material derivatives.
- `FluidDynamics.FluidFlow.materialAcceleration_rest` : A fluid at rest has no acceleration.

## iii. Table of contents

- A. The material derivative
- B. The material acceleration

## iv. References

* J. P. Goedbloed, R. Keppens and S. Poedts, Magnetohydrodynamics of Laboratory and Astrophysical
  Plasmas, Cambridge University Press, 2019, Section 4.1.1 on page 106: the Lagrangian time
  derivative `D/Dt ≡ ∂/∂t + v ⬝ ∇`, introduced with equations (4.5) and (4.6), and the
  acceleration `Dv/Dt` of a fluid element in equation (4.7).
  [ref: goedbloed_keppens_poedts_2019]
-/

@[expose] public section

namespace FluidDynamics

namespace FluidFlow

open Time Space InnerProductSpace TimeAndSpace

/-!

## A. The material derivative

-/

variable (fluid : FluidFlow 3) {g h : Time → Space → ℝ} {t : Time} {x : Space}

/-- The material derivative `∂g/∂t + ∑ u_j ∂g/∂x_j` written as a sum over the coordinates. -/
lemma materialDerivative_apply (g : Time → Space → ℝ) (t : Time) (x : Space) :
    materialDerivative 3 fluid g t x =
      ∂ₜ (fun t => g t x) t + ∑ j, fluid.velocity t x j * ∂[j] (g t) x := by
  rw [materialDerivative, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Space.grad_apply]
  exact mul_comm _ _

variable {fluid}

/-- The product rule for the material derivative. -/
lemma materialDerivative_mul (hgt : DifferentiableAt ℝ (fun t => g t x) t)
    (hgx : DifferentiableAt ℝ (g t) x) (hht : DifferentiableAt ℝ (fun t => h t x) t)
    (hhx : DifferentiableAt ℝ (h t) x) :
    materialDerivative 3 fluid (fun t x => g t x * h t x) t x =
      g t x * materialDerivative 3 fluid h t x + h t x * materialDerivative 3 fluid g t x := by
  have h1 : ∂ₜ (fun t => g t x * h t x) t =
      g t x * ∂ₜ (fun t => h t x) t + h t x * ∂ₜ (fun t => g t x) t := by
    simp only [Time.deriv_eq]
    rw [fderiv_fun_mul hgt hht]
    rfl
  have h2 (j : Fin 3) : ∂[j] (fun x => g t x * h t x) x =
      g t x * ∂[j] (h t) x + h t x * ∂[j] (g t) x := by
    simp only [Space.deriv_eq]
    rw [fderiv_fun_mul hgx hhx]
    rfl
  simp only [materialDerivative_apply, h1, h2, Fin.sum_univ_three]
  ring

/-- The chain rule for the material derivative. -/
lemma materialDerivative_comp {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' (g t x))
    (hgt : DifferentiableAt ℝ (fun t => g t x) t) (hgx : DifferentiableAt ℝ (g t) x) :
    materialDerivative 3 fluid (fun t x => φ (g t x)) t x =
      φ' * materialDerivative 3 fluid g t x := by
  have h1 : ∂ₜ (fun t => φ (g t x)) t = φ' * ∂ₜ (fun t => g t x) t := by
    simp only [Time.deriv_eq]
    exact congrArg (fun A => A 1)
      (hφ.comp_hasFDerivAt (f := fun t => g t x) t hgt.hasFDerivAt).fderiv
  have h2 (j : Fin 3) : ∂[j] (fun x => φ (g t x)) x = φ' * ∂[j] (g t) x := by
    simp only [Space.deriv_eq]
    exact congrArg (fun A => A (basis j)) (hφ.comp_hasFDerivAt x hgx.hasFDerivAt).fderiv
  simp only [materialDerivative_apply, h1, h2, Fin.sum_univ_three]
  ring


/-!

## B. The material acceleration

-/

/-- The component `i` of the material acceleration `∂u/∂t + (u ⬝ ∇) u` is the material derivative
`D_t u_i` of the component `u_i` of the velocity, where the velocity is differentiable. -/
lemma materialAcceleration_apply (hu : Differentiable ℝ ↿fluid.velocity) (t : Time) (x : Space)
    (i : Fin 3) :
    materialAcceleration 3 fluid t x i =
      materialDerivative 3 fluid (fun t x => fluid.velocity t x i) t x := by
  simp only [materialAcceleration, convectiveTerm, materialDerivative_apply, PiLp.add_apply,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Time.deriv_euclid (differentiable_fixedPosition hu x)]
  simp only [Space.deriv_euclid (differentiable_fixedTime hu t)]

/-- The material acceleration of a fluid at rest vanishes. -/
@[simp]
lemma materialAcceleration_rest (ρ : Time → Space → ℝ) (t : Time) (x : Space) :
    materialAcceleration 3 ⟨ρ, fun _ _ => 0⟩ t x = 0 := by
  simp [materialAcceleration, convectiveTerm, Time.deriv_eq]

end FluidFlow

end FluidDynamics
