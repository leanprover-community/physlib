/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.KineticTheory.ThermalSpeed
public import PhyslibAlpha.KineticTheory.VelocityDistribution.Gaussian
/-!

# The Maxwellian velocity distribution

The velocity distribution in thermal equilibrium and its moments.

## i. Overview

A gas of particles of mass `m` in thermal equilibrium with density `n`, mean velocity `u` and
temperature `T` has the velocity distribution `n (√π v_T)⁻³ exp (-|v - u|² / v_T²)`, with the
thermal speed `v_T = √(2 k_B T / m)`. Its moments are the parameters `n` and `u`, the isotropic
pressure tensor with scalar pressure `n k_B T`, and a vanishing heat flux.

The Maxwellian is a special case of the Gaussian velocity distribution, and its moments follow
from those of the Gaussian. Its pressure is the kinetic form of the ideal gas law, which Physlib
derives from the microcanonical ensemble as `IdealGas.ideal_gas_law` in
`Physlib.StatisticalMechanics.MicroCanonicalEnsemble.IdealGas`.

The definition makes sense for every temperature, but the lemmas assume a positive temperature: at
zero temperature the distribution does not exist as a function. The mass `m` is a real number,
and the lemmas assume `0 < m`.

## ii. Key results

- `KineticTheory.velocityVariance` : The variance `k_B T / m` of one velocity component.
- `KineticTheory.VelocityDistribution.maxwellian` : The Maxwellian velocity distribution.
- `KineticTheory.VelocityDistribution.density_maxwellian`,
  `KineticTheory.VelocityDistribution.meanVelocity_maxwellian` : The density and the mean
  velocity.
- `KineticTheory.VelocityDistribution.pressure_maxwellian` : The ideal gas law
  `p = n k_B T`.
- `KineticTheory.VelocityDistribution.heatFlux_maxwellian` : The heat flux vanishes.
- `KineticTheory.VelocityDistribution.kineticEnergyDensity_maxwellian` : The kinetic energy
  density `n (m |u|² / 2 + 3 k_B T / 2)`.

## iii. Table of contents

- A. The velocity variance
- B. The Maxwellian
  - B.1. Positivity and integrability
- C. The moments of the Maxwellian

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, section 2.1,
  equation (2.1.1) on page 4 for the Maxwellian, and section 5.1, equations (5.1.13) to (5.1.15)
  on pages 150 and 151 for the drifting Maxwellian and its pressure tensor.
  [ref: gurnett_bhattacharjee_2017]
* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023,
  [page 36](https://www.nrl.navy.mil/Portals/38/PDF%20Files/NRL_Plasma_Formulary_2023.pdf#page=37),
  which is page 37 of the PDF, section B-G-K Collision Operator, for the drifting Maxwellians
  `F_α`. [ref: beresnyak_2023]
-/

@[expose] public section

namespace KineticTheory

open ProbabilityTheory
open scoped NNReal

variable (m : ℝ) (hm : 0 < m) (kB : BoltzmannConstant) (T : Temperature)

/-!

## A. The velocity variance

-/

/-- The variance `k_B T / m` of one velocity component in a gas of particles of mass `m` at
temperature `T`. It is the square of `rmsVelocityComponent`, and it is the variance with which
the Maxwellian is a Gaussian velocity distribution, hence a nonnegative real number. -/
noncomputable def velocityVariance : ℝ≥0 := Real.toNNReal (kB * T / m)

section Positive

variable {m}
include hm

/-- The velocity variance as a real number is `k_B T / m`. -/
lemma coe_velocityVariance : (velocityVariance m kB T : ℝ) = kB * T / m :=
  Real.coe_toNNReal _ (div_nonneg (mul_nonneg kB.val_nonneg T.val.2) hm.le)

/-- Twice the velocity variance is the squared thermal speed. -/
lemma two_mul_velocityVariance :
    2 * (velocityVariance m kB T : ℝ) = thermalSpeed m kB T ^ 2 := by
  rw [coe_velocityVariance hm, thermalSpeed_sq hm]
  ring

/-- The product of the mass and the velocity variance is `k_B T`. -/
lemma mass_mul_velocityVariance : m * (velocityVariance m kB T : ℝ) = kB * T := by
  rw [coe_velocityVariance hm, mul_div_cancel₀ _ hm.ne']

variable {T} in
/-- The velocity variance at positive temperature is not zero. -/
lemma velocityVariance_ne_zero (hT : 0 < (T : ℝ)) : velocityVariance m kB T ≠ 0 := by
  rw [← NNReal.coe_ne_zero, coe_velocityVariance hm]
  exact (div_pos (mul_pos kB.val_pos hT) hm).ne'

end Positive

namespace VelocityDistribution

/-!

## B. The Maxwellian

-/

/-- The Maxwellian velocity distribution `n (√π v_T)⁻³ exp (-|v - u|² / v_T²)` of a gas of
particles of mass `m` with number density `n`, mean velocity `u` and temperature `T`, where
`v_T = √(2 k_B T / m)` is the thermal speed. -/
noncomputable def maxwellian (n : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : VelocityDistribution :=
  fun v => n / (√Real.pi * thermalSpeed m kB T) ^ 3 *
    Real.exp (-(‖v - u‖ ^ 2 / thermalSpeed m kB T ^ 2))

/-- The value of the Maxwellian at the velocity `v`, `n (√π v_T)⁻³ exp (-|v - u|² / v_T²)`, in terms
of the thermal speed `v_T`. -/
lemma maxwellian_apply (n : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    maxwellian m kB T n u v = n / (√Real.pi * thermalSpeed m kB T) ^ 3 *
      Real.exp (-(‖v - u‖ ^ 2 / thermalSpeed m kB T ^ 2)) := rfl

variable {m} in
include hm in
/-- The Maxwellian is the Gaussian velocity distribution with equal variances `k_B T / m`. -/
lemma maxwellian_eq_gaussianDistribution (n : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    maxwellian m kB T n u = gaussianDistribution n u fun _ => velocityVariance m kB T := by
  funext v
  have hsqrt : √(2 * Real.pi * (velocityVariance m kB T : ℝ)) =
      √Real.pi * thermalSpeed m kB T := by
    rw [mul_right_comm, two_mul_velocityVariance hm, mul_comm, Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_sq (thermalSpeed_nonneg m kB T)]
  simp only [maxwellian_apply, gaussianDistribution, gaussianPDFReal, hsqrt,
    two_mul_velocityVariance hm,
    Fin.prod_univ_three, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, PiLp.sub_apply]
  rw [add_div, add_div, neg_add, neg_add, Real.exp_add, Real.exp_add, neg_div, neg_div, neg_div]
  ring

section Moments

variable {m} {T} {n : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
include hm

/-!

### B.1. Positivity and integrability

-/

/-- The Maxwellian of positive density is positive at every velocity. -/
lemma maxwellian_pos (hT : 0 < (T : ℝ)) (hn : 0 < n) (v : EuclideanSpace ℝ (Fin 3)) :
    0 < maxwellian m kB T n u v := by
  have h := thermalSpeed_pos hm kB T hT
  rw [maxwellian_apply]
  positivity

/-- The Maxwellian is integrable over velocity space. -/
lemma integrable_maxwellian (hT : 0 < (T : ℝ)) :
    MeasureTheory.Integrable (maxwellian m kB T n u) := by
  rw [maxwellian_eq_gaussianDistribution hm]
  exact integrable_gaussianDistribution fun _ => velocityVariance_ne_zero hm kB hT

/-- The kinetic energy of a Maxwellian is finite. -/
lemma integrable_norm_sq_mul_maxwellian (hT : 0 < (T : ℝ)) :
    MeasureTheory.Integrable fun v => ‖v‖ ^ 2 * maxwellian m kB T n u v := by
  rw [maxwellian_eq_gaussianDistribution hm]
  exact integrable_norm_sq_mul_gaussianDistribution fun _ => velocityVariance_ne_zero hm kB hT

/-!

## C. The moments of the Maxwellian

-/

/-- The number density of a Maxwellian is the parameter `n`. -/
lemma density_maxwellian (hT : 0 < (T : ℝ)) : density (maxwellian m kB T n u) = n := by
  rw [maxwellian_eq_gaussianDistribution hm,
    density_gaussianDistribution fun _ => velocityVariance_ne_zero hm kB hT]

/-- The mean velocity of a Maxwellian is the parameter `u`. -/
lemma meanVelocity_maxwellian (hT : 0 < (T : ℝ)) (hn : n ≠ 0) :
    meanVelocity (maxwellian m kB T n u) = u := by
  rw [maxwellian_eq_gaussianDistribution hm,
    meanVelocity_gaussianDistribution (fun _ => velocityVariance_ne_zero hm kB hT) hn]

/-- The pressure tensor of a Maxwellian is isotropic, `n k_B T` times the identity matrix. -/
lemma pressureTensor_maxwellian (hT : 0 < (T : ℝ)) (hn : n ≠ 0) :
    pressureTensor (maxwellian m kB T n u) m = (n * (kB * T)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [maxwellian_eq_gaussianDistribution hm,
    pressureTensor_gaussianDistribution m (fun _ => velocityVariance_ne_zero hm kB hT) hn,
    Matrix.smul_one_eq_diagonal]
  congr 1
  funext i
  rw [mul_right_comm, mass_mul_velocityVariance hm, mul_comm]

/-- The ideal gas law `p = n k_B T` for a Maxwellian. It is the kinetic form of
`IdealGas.ideal_gas_law` of Physlib. -/
lemma pressure_maxwellian (hT : 0 < (T : ℝ)) (hn : n ≠ 0) :
    pressure (maxwellian m kB T n u) m = n * (kB * T) := by
  rw [pressure, pressureTensor_maxwellian hm kB hT hn, Matrix.trace_smul, Matrix.trace_one]
  simp

/-- The heat flux of a Maxwellian vanishes. -/
lemma heatFlux_maxwellian (hT : 0 < (T : ℝ)) (hn : n ≠ 0) :
    heatFlux (maxwellian m kB T n u) m = 0 := by
  rw [maxwellian_eq_gaussianDistribution hm,
    heatFlux_gaussianDistribution m (fun _ => velocityVariance_ne_zero hm kB hT) hn]

/-- The kinetic energy density of a Maxwellian is `n` times the sum of the energy `m |u|² / 2` of
the mean motion and the thermal energy `3 k_B T / 2`. -/
lemma kineticEnergyDensity_maxwellian (hT : 0 < (T : ℝ)) (hn : n ≠ 0) :
    kineticEnergyDensity (maxwellian m kB T n u) m =
      n * (1 / 2 * m * ‖u‖ ^ 2 + 3 / 2 * (kB * T)) := by
  rw [kineticEnergyDensity_eq m (integrable_maxwellian hm kB hT)
      (integrable_norm_sq_mul_maxwellian hm kB hT) (by rwa [density_maxwellian hm kB hT]),
    density_maxwellian hm kB hT, meanVelocity_maxwellian hm kB hT hn,
    pressure_maxwellian hm kB hT hn]
  ring

end Moments

end VelocityDistribution

end KineticTheory
