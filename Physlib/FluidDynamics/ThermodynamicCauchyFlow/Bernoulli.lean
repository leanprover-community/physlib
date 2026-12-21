/-
Copyright (c) 2026 Florian Wiesner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cody Dumka, Michał Mogielnicki, Florian Wiesner
-/
module

public import Physlib.FluidDynamics.FluidFlow.Kinematics
public import Physlib.FluidDynamics.FluidFlow.Momentum
public import Physlib.FluidDynamics.ThermodynamicCauchyFlow.Basic
/-!

# Bernoulli theory for thermodynamic Cauchy flows

Bernoulli's law relates the energy carried by a flow to its mass flux.

## i. Overview

The Bernoulli function includes an external potential supplied separately from the flow.
The energy flux considered here carries kinetic energy and enthalpy. To recover this flux
from the Bernoulli function, subtract the potential at the point where the flux is evaluated.

## ii. Key results

- `bernoulliFunction` : The Bernoulli function `|u|^2 / 2 + h + Phi`.
- `LocalBernoulliLaw` : Vanishing spatial gradient of the Bernoulli function.
- `BernoulliLaw` : Spatial constancy of the Bernoulli function at each time.
- `LocalBernoulliLaw.bernoulliLaw` : The local law implies the global law for a spatially
  differentiable Bernoulli function.
- `BernoulliLaw.energyFlux_eq` : Energy flux in terms of the Bernoulli value at a reference point.
- `BernoulliLaw.energyFlux_eq_smul_momentumDensity` : With zero potential the two flux fields
  are proportional at each time.

## iii. Table of contents

- A. Bernoulli function
- B. Bernoulli-law predicates
- C. Energy flux

## iv. References

* None.
-/

@[expose] public section

open Space

namespace FluidDynamics

/-!

## A. Bernoulli function

-/

/-- The Bernoulli function `|u|^2 / 2 + h + Phi`. -/
noncomputable def bernoulliFunction
    (d : ℕ) (flow : ThermodynamicCauchyFlow d) (potential : Space d → ℝ) : ScalarField d :=
  fun t x => FluidFlow.specificKineticEnergy d flow.toFluidFlow t x + flow.enthalpy t x +
    potential x

/-!

## B. Bernoulli-law predicates

-/

/-- A local Bernoulli law: the Bernoulli function has zero spatial gradient. -/
def LocalBernoulliLaw
    (d : ℕ) (flow : ThermodynamicCauchyFlow d) (potential : Space d → ℝ) : Prop :=
  ∀ t x, (∇ (bernoulliFunction d flow potential t)) x = 0

/-- A global Bernoulli law: the Bernoulli function is spatially constant at each time. -/
def BernoulliLaw
    (d : ℕ) (flow : ThermodynamicCauchyFlow d) (potential : Space d → ℝ) : Prop :=
  ∀ t x y, bernoulliFunction d flow potential t x = bernoulliFunction d flow potential t y

variable {d : ℕ} {flow : ThermodynamicCauchyFlow d} {potential : Space d → ℝ}

/-- A spatially differentiable Bernoulli function with zero gradient is constant in space
at each time, so one reference value suffices for the whole flow. -/
lemma LocalBernoulliLaw.bernoulliLaw (h : LocalBernoulliLaw d flow potential)
    (hd : ∀ t, Differentiable ℝ (bernoulliFunction d flow potential t)) :
    BernoulliLaw d flow potential := by
  intro t
  apply is_const_of_fderiv_eq_zero (𝕜 := ℝ) (hd t)
  intro x
  ext v
  rw [← grad_inner_repr_eq, h t x]
  simp

/-!

## C. Energy flux

-/

/-- The energy flux `ρ u (½ |u|² + h)` of an ideal fluid, excluding external potential energy,
viscous work and heat conduction. -/
noncomputable def ThermodynamicCauchyFlow.energyFlux (d : ℕ) (flow : ThermodynamicCauchyFlow d) :
    VectorField d :=
  fun t x => (FluidFlow.specificKineticEnergy d flow.toFluidFlow t x + flow.enthalpy t x) •
    FluidFlow.momentumDensity d flow.toFluidFlow t x

/-- Under Bernoulli's law, the value at any reference point `y` determines the energy flux at
`x` given the local mass flux and potential. -/
lemma BernoulliLaw.energyFlux_eq (h : BernoulliLaw d flow potential) (t : Time) (x y : Space d) :
    flow.energyFlux d t x = (bernoulliFunction d flow potential t y - potential x) •
      FluidFlow.momentumDensity d flow.toFluidFlow t x := by
  rw [h t y x, bernoulliFunction, add_sub_cancel_right]
  rfl

/-- With zero external potential, Bernoulli's law gives a single factor relating energy flux
to mass flux throughout space at time `t`. The factor can be read off at any point `y`. -/
lemma BernoulliLaw.energyFlux_eq_smul_momentumDensity (h : BernoulliLaw d flow 0)
    (t : Time) (y : Space d) :
    flow.energyFlux d t =
      bernoulliFunction d flow 0 t y • FluidFlow.momentumDensity d flow.toFluidFlow t := by
  funext x
  simpa only [Pi.zero_apply, sub_zero, Pi.smul_apply] using h.energyFlux_eq t x y

end FluidDynamics
