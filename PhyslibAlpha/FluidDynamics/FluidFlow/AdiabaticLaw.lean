/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.FluidDynamics.FluidFlow.MaterialDerivative
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Physlib.FluidDynamics.FluidFlow.Continuity
public import Physlib.FluidDynamics.FluidFlow.Kinematics
/-!

# The equation of continuity and the adiabatic law

Continuity in convective form, the balance of a quantity carried by the fluid and the adiabatic law.

## i. Overview

The rate of change of a quantity `g` seen by an observer who moves with a fluid of velocity `u`
is the material derivative `D_t g = ∂g/∂t + u ⬝ ∇ g`. Its rules are in the module
`MaterialDerivative` of this directory. For a fluid that satisfies the equation of continuity
`∂ρ/∂t + ∇ ⬝ (ρ u) = 0`, the material derivative of the density is `-ρ ∇ ⬝ u`, and the
conservative form `∂(ρ w)/∂t + ∇ ⬝ (ρ w u)` of the balance of a quantity with the amount `w` per
unit mass is `ρ D_t w`.

The moment equations of a fluid are closed by an assumption on the pressure `p`. In the
adiabatic law the quantity `p / ρ^γ` is constant in the moving fluid, where `γ` is the adiabatic
exponent. Together with the equation of continuity this is the pressure equation
`D_t p + γ p ∇ ⬝ u = 0`.

All statements are pointwise and assume the differentiability that they need at the point.

## ii. Key results

- `FluidDynamics.FluidFlow.materialDerivative_rho` : The equation of continuity in convective form.
- `FluidDynamics.FluidFlow.deriv_rho_mul_add_sum_deriv` : The balance of a quantity carried by the
  fluid.
- `FluidDynamics.FluidFlow.adiabatic_iff_pressure_equation` : The adiabatic law as an equation for
  the pressure.

## iii. Table of contents

- A. The equation of continuity
- B. The adiabatic law

## iv. References

* J. P. Goedbloed, R. Keppens and S. Poedts, Magnetohydrodynamics of Laboratory and Astrophysical
  Plasmas, Cambridge University Press, 2019, Section 4.1.1: the equation of continuity and the
  pressure equation, equations (4.5) and (4.6) on page 106, and the constancy of `p ρ^(-γ)` in
  the moving fluid, equations (4.17) and (4.18) on page 108.
  [ref: goedbloed_keppens_poedts_2019]
-/

@[expose] public section

namespace FluidDynamics

namespace FluidFlow

open Time Space InnerProductSpace

variable {fluid : FluidFlow 3} {t : Time} {x : Space}

/-!

## A. The equation of continuity

-/

/-- The divergence `∇ ⬝ (n u) = n ∇ ⬝ u + u ⬝ ∇ n` of the product of a scalar field `n` and the
velocity. -/
lemma div_smul_velocity {n : Time → Space → ℝ} (hn : DifferentiableAt ℝ (n t) x)
    (hu : DifferentiableAt ℝ (fluid.velocity t) x) :
    (∇ ⬝ fun x => n t x • fluid.velocity t x) x =
      n t x * (∇ ⬝ fluid.velocity t) x + ∑ j, fluid.velocity t x j * ∂[j] (n t) x := by
  have h (j : Fin 3) : ∂[j] (fun x => (n t x • fluid.velocity t x) j) x =
      n t x * ∂[j] (fun x => fluid.velocity t x j) x + fluid.velocity t x j * ∂[j] (n t) x := by
    have huj : DifferentiableAt ℝ (fun x => fluid.velocity t x j) x := by fun_prop
    simp only [PiLp.smul_apply, smul_eq_mul, Space.deriv_eq]
    rw [fderiv_fun_mul hn huj]
    rfl
  simp only [Space.div, h, Finset.sum_add_distrib, Finset.mul_sum]

/-- The equation of continuity in convective form: where `∂ρ/∂t + ∇ ⬝ (ρ u)` vanishes, the
material derivative of the density is `-ρ ∇ ⬝ u`. -/
lemma materialDerivative_rho (hρ : DifferentiableAt ℝ (fluid.rho t) x)
    (hu : DifferentiableAt ℝ (fluid.velocity t) x) (hc : continuityResidual 3 fluid t x = 0) :
    materialDerivative 3 fluid fluid.rho t x = -(fluid.rho t x * (∇ ⬝ fluid.velocity t) x) := by
  rw [continuityResidual, div_smul_velocity hρ hu] at hc
  rw [materialDerivative_apply]
  linarith

/-- The balance of a quantity with the amount `w` per unit mass. Where the fluid satisfies the
equation of continuity, `∂(ρ w)/∂t + ∇ ⬝ (ρ w u)` is `ρ` times the material derivative of `w`. -/
lemma deriv_rho_mul_add_sum_deriv {w : Time → Space → ℝ}
    (hρt : DifferentiableAt ℝ (fun t => fluid.rho t x) t)
    (hρ : DifferentiableAt ℝ (fluid.rho t) x) (hwt : DifferentiableAt ℝ (fun t => w t x) t)
    (hw : DifferentiableAt ℝ (w t) x) (hu : DifferentiableAt ℝ (fluid.velocity t) x)
    (hc : continuityResidual 3 fluid t x = 0) :
    ∂ₜ (fun t => fluid.rho t x * w t x) t +
        ∑ j, ∂[j] (fun x => fluid.rho t x * w t x * fluid.velocity t x j) x =
      fluid.rho t x * materialDerivative 3 fluid w t x := by
  have h1 : ∂ₜ (fun t => fluid.rho t x * w t x) t =
      fluid.rho t x * ∂ₜ (fun t => w t x) t + w t x * ∂ₜ (fun t => fluid.rho t x) t := by
    simp only [Time.deriv_eq]
    rw [fderiv_fun_mul hρt hwt]
    rfl
  have h2 (j : Fin 3) : ∂[j] (fun x => fluid.rho t x * w t x * fluid.velocity t x j) x =
      fluid.rho t x * w t x * ∂[j] (fun x => fluid.velocity t x j) x +
        fluid.velocity t x j * (fluid.rho t x * ∂[j] (w t) x + w t x * ∂[j] (fluid.rho t) x) := by
    have huj : DifferentiableAt ℝ (fun x => fluid.velocity t x j) x := by fun_prop
    simp only [Space.deriv_eq]
    rw [fderiv_fun_mul (hρ.fun_mul hw) huj, fderiv_fun_mul hρ hw]
    rfl
  rw [continuityResidual, div_smul_velocity hρ hu] at hc
  simp only [Space.div, Fin.sum_univ_three] at hc
  simp only [h1, h2, materialDerivative_apply, Fin.sum_univ_three]
  linear_combination w t x * hc

/-!

## B. The adiabatic law

-/

/-- The adiabatic law as an equation for the pressure. Where the fluid satisfies the equation of
continuity, the quantity `p / ρ^γ` is constant in the moving fluid if and only if the pressure
satisfies `D_t p + γ p ∇ ⬝ u = 0`. -/
lemma adiabatic_iff_pressure_equation {p : Time → Space → ℝ} {γ : ℝ} (hρ0 : 0 < fluid.rho t x)
    (hρt : DifferentiableAt ℝ (fun t => fluid.rho t x) t)
    (hρx : DifferentiableAt ℝ (fluid.rho t) x) (hpt : DifferentiableAt ℝ (fun t => p t x) t)
    (hpx : DifferentiableAt ℝ (p t) x) (hu : DifferentiableAt ℝ (fluid.velocity t) x)
    (hc : continuityResidual 3 fluid t x = 0) :
    materialDerivative 3 fluid (fun t x => p t x * fluid.rho t x ^ (-γ)) t x = 0 ↔
      materialDerivative 3 fluid p t x + γ * p t x * (∇ ⬝ fluid.velocity t) x = 0 := by
  have hφ : HasDerivAt (fun y : ℝ => y ^ (-γ)) (-γ * fluid.rho t x ^ (-γ - 1)) (fluid.rho t x) :=
    Real.hasDerivAt_rpow_const (Or.inl hρ0.ne')
  have hpow : fluid.rho t x ^ (-γ - 1) * fluid.rho t x = fluid.rho t x ^ (-γ) := by
    rw [← Real.rpow_add_one hρ0.ne', sub_add_cancel]
  have h := materialDerivative_mul (fluid := fluid) (g := p)
    (h := fun t x => fluid.rho t x ^ (-γ)) hpt hpx
    (hφ.differentiableAt.comp (f := fun t => fluid.rho t x) t hρt)
    (hφ.differentiableAt.comp x hρx)
  have h' : materialDerivative 3 fluid (fun t x => p t x * fluid.rho t x ^ (-γ)) t x =
      fluid.rho t x ^ (-γ) *
        (materialDerivative 3 fluid p t x + γ * p t x * (∇ ⬝ fluid.velocity t) x) := by
    rw [h, materialDerivative_comp hφ hρt hρx, materialDerivative_rho hρx hu hc, ← hpow]
    ring
  rw [h', mul_eq_zero, or_iff_right (Real.rpow_pos_of_pos hρ0 _).ne']

end FluidFlow

end FluidDynamics
