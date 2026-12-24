/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.Basic
public import PhyslibAlpha.KineticTheory.Maxwellian.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
/-!

# The canonical ensemble of the velocity of one particle

The Maxwellian is the canonical distribution of the velocity of one particle.

## i. Overview

Consider the velocity `v` of one particle of mass `m` as a classical system in its own right, with
the kinetic energy `m |v - u|² / 2` in the frame that moves with the velocity `u`. In thermal
equilibrium at the temperature `T` the velocity has the canonical distribution, with the
probability density `exp (-m |v - u|² / (2 k_B T)) / Z` with respect to the volume in velocity
space. The partition function is the Gaussian integral `Z = (2 π k_B T / m)^(3/2)`.

The Maxwellian with density `n` is `n` times this probability density. This identifies the
Maxwellian of kinetic theory with the canonical ensemble of Physlib's statistical mechanics.

The ensemble has three degrees of freedom and the default unit of phase space. Only the
mathematical probability density, which does not depend on that unit, enters here. The lemmas
assume `0 < m`.

## ii. Key results

- `KineticTheory.velocityEnsemble` : The canonical ensemble of the velocity of one particle.
- `KineticTheory.mathematicalPartitionFunction_velocityEnsemble` : The partition function
  `(2 π k_B T / m)^(3/2)`.
- `KineticTheory.maxwellian_eq_mul_probability` : The Maxwellian is `n` times the canonical
  probability density.

## iii. Table of contents

- A. The canonical ensemble of the velocity
- B. The partition function
- C. The Maxwellian

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, section 2.1,
  equation (2.1.1) on page 4 for the Maxwellian velocity distribution and equation (2.1.2) on
  page 5 for its normalization. [ref: gurnett_bhattacharjee_2017]
* L. D. Landau and E. M. Lifshitz, Statistical Physics, Part 1, third edition, section 29, The
  Maxwellian distribution, pages 82 to 86, for its derivation from the Gibbs distribution.
  [ref: landau_statphys1]
-/

@[expose] public section

namespace KineticTheory

open MeasureTheory Real VelocityDistribution

variable (m : ℝ) (hm : 0 < m) (kB : BoltzmannConstant) (T : Temperature)

/-!

## A. The canonical ensemble of the velocity

-/

/-- The canonical ensemble of the velocity `v` of one particle of mass `m`, with the energy
`m |v - u|² / 2` in the frame that moves with the velocity `u`. The measure is the volume in
velocity space, and there are three degrees of freedom. Its Gibbs factor is the Maxwellian, so
this ensemble links the kinetic theory of gases to Physlib's canonical ensemble. -/
noncomputable def velocityEnsemble (u : EuclideanSpace ℝ (Fin 3)) :
    CanonicalEnsemble (EuclideanSpace ℝ (Fin 3)) where
  energy v := m / 2 * ‖v - u‖ ^ 2
  dof := 3
  energy_measurable := by fun_prop

/-- The energy of a velocity in the ensemble is `m |v - u|² / 2`. -/
@[simp]
lemma velocityEnsemble_energy (u v : EuclideanSpace ℝ (Fin 3)) :
    (velocityEnsemble m u).energy v = m / 2 * ‖v - u‖ ^ 2 := rfl

/-- The measure of the ensemble is the volume in velocity space. -/
@[simp]
lemma velocityEnsemble_μ (u : EuclideanSpace ℝ (Fin 3)) : (velocityEnsemble m u).μ = volume := rfl

/-!

## B. The partition function

-/

variable {m} {T}
include hm

/-- The coefficient `β m / 2` in the Boltzmann factor is `1 / v_T²`, where `v_T` is the thermal
speed. -/
lemma β_mul_mass_div_two (hT : 0 < (T : ℝ)) :
    (T.β kB : ℝ) * (m / 2) = 1 / thermalSpeed m kB T ^ 2 := by
  have hk := kB.val_pos
  rw [Temperature.β_toReal, thermalSpeed_sq hm]
  field_simp

/-- The Boltzmann factor of the velocity ensemble is `exp (-|v - u|² / v_T²)`. -/
lemma exp_neg_β_mul_energy_velocityEnsemble (hT : 0 < (T : ℝ)) (u v : EuclideanSpace ℝ (Fin 3)) :
    exp (-(T.β kB : ℝ) * (velocityEnsemble m u).energy v) =
      exp (-(1 / thermalSpeed m kB T ^ 2) * ‖v - u‖ ^ 2) := by
  rw [velocityEnsemble_energy, neg_mul, ← mul_assoc, β_mul_mass_div_two hm kB hT, neg_mul]

/-- The partition function of the velocity ensemble is `(2 π k_B T / m)^(3/2)`, written as
`(√π v_T)³` with the thermal speed `v_T = √(2 k_B T / m)`. -/
lemma mathematicalPartitionFunction_velocityEnsemble (hT : 0 < (T : ℝ))
    (u : EuclideanSpace ℝ (Fin 3)) :
    (velocityEnsemble m u).mathematicalPartitionFunction kB T =
      (√π * thermalSpeed m kB T) ^ 3 := by
  have hv := thermalSpeed_pos hm kB T hT
  have hb : 0 < 1 / thermalSpeed m kB T ^ 2 := by positivity
  have hπ : π / (1 / thermalSpeed m kB T ^ 2) = (√π * thermalSpeed m kB T) ^ 2 := by
    rw [div_div_eq_mul_div, div_one, mul_pow, Real.sq_sqrt pi_pos.le]
  have hpow :
      ((√π * thermalSpeed m kB T) ^ 2) ^ ((3 : ℝ) / 2) = (√π * thermalSpeed m kB T) ^ 3 := by
    rw [← Real.rpow_natCast (√π * thermalSpeed m kB T) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [CanonicalEnsemble.mathematicalPartitionFunction_eq_integral, velocityEnsemble_μ]
  simp_rw [exp_neg_β_mul_energy_velocityEnsemble hm kB hT u]
  rw [integral_sub_right_eq_self (fun v => exp (-(1 / thermalSpeed m kB T ^ 2) * ‖v‖ ^ 2)) u,
    GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin, hπ]
  simpa using hpow

/-!

## C. The Maxwellian

-/

/-- The Maxwellian with density `n` and mean velocity `u` is `n` times the probability density of
the canonical ensemble of the velocity in the frame that moves with `u`. -/
lemma maxwellian_eq_mul_probability (hT : 0 < (T : ℝ)) (n : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    maxwellian m kB T n u v = n * (velocityEnsemble m u).probability kB T v := by
  rw [CanonicalEnsemble.probability, mathematicalPartitionFunction_velocityEnsemble hm kB hT,
    exp_neg_β_mul_energy_velocityEnsemble hm kB hT, maxwellian_apply]
  rw [neg_mul, one_div, inv_mul_eq_div]
  ring

end KineticTheory
