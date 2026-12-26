/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.KineticTheory.Maxwellian.Basic
/-!

# The bi-Maxwellian velocity distribution

A Maxwellian with different temperatures along and across a magnetic field.

## i. Overview

In a strong magnetic field collisions may be too rare to equalize the temperatures along and
across the field. The bi-Maxwellian describes such a state of a gas of particles of mass `m`, with
a temperature `Tperp` across the field and a temperature `Tpar` along it. The magnetic field is
here along the third coordinate axis. The bi-Maxwellian is the Gaussian velocity distribution with
variances `k_B Tperp / m`, `k_B Tperp / m` and `k_B Tpar / m`, and it is the Maxwellian when the two
temperatures are equal. Its pressure tensor is diagonal, with the pressure `n k_B Tperp` across
the field and `n k_B Tpar` along it.

The lemmas assume positive temperatures and `0 < m`.

## ii. Key results

All names are in the namespace `KineticTheory.VelocityDistribution`.

- `biMaxwellian` : The bi-Maxwellian velocity distribution.
- `biMaxwellian_self` : The bi-Maxwellian with equal temperatures is the Maxwellian.
- `pressureTensor_biMaxwellian` : The pressure tensor of the bi-Maxwellian.
- `pressure_biMaxwellian` : The scalar pressure, formed with the mean temperature.

## iii. Table of contents

- A. The definition
- B. The moments

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, section 5.1,
  equation (5.1.16) on page 151 for the bi-Maxwellian. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

namespace KineticTheory

namespace VelocityDistribution

variable (m : ℝ) (hm : 0 < m) (kB : BoltzmannConstant)

/-!

## A. The definition

-/

/-- The bi-Maxwellian velocity distribution of a gas of particles of mass `m` in a magnetic field
along the third coordinate axis, with number density `n`, mean velocity `u`, temperature `Tperp`
across the field and temperature `Tpar` along the field. -/
noncomputable def biMaxwellian (Tperp Tpar : Temperature) (n : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : VelocityDistribution :=
  gaussianDistribution n u
    ![velocityVariance m kB Tperp, velocityVariance m kB Tperp, velocityVariance m kB Tpar]

variable {m} in
include hm in
/-- The bi-Maxwellian with equal temperatures is the Maxwellian. -/
lemma biMaxwellian_self (T : Temperature) (n : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    biMaxwellian m kB T T n u = maxwellian m kB T n u := by
  rw [maxwellian_eq_gaussianDistribution hm, biMaxwellian]
  congr 1
  funext i
  fin_cases i <;> rfl

/-!

## B. The moments

-/

variable {m} {Tperp Tpar : Temperature} {n : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
include hm

/-- The velocity variances `k_B Tperp / m`, `k_B Tperp / m` and `k_B Tpar / m` of a bi-Maxwellian
at positive temperatures are not zero. -/
lemma velocityVariance_biMaxwellian_ne_zero (hperp : 0 < (Tperp : ℝ)) (hpar : 0 < (Tpar : ℝ))
    (i : Fin 3) :
    ![velocityVariance m kB Tperp, velocityVariance m kB Tperp, velocityVariance m kB Tpar] i
      ≠ 0 := by
  fin_cases i
  · exact velocityVariance_ne_zero hm kB hperp
  · exact velocityVariance_ne_zero hm kB hperp
  · exact velocityVariance_ne_zero hm kB hpar

/-- The pressure tensor of a bi-Maxwellian with number density `n` is diagonal, with the pressure
`n k_B Tperp` across the magnetic field and the pressure `n k_B Tpar` along it. -/
lemma pressureTensor_biMaxwellian (hperp : 0 < (Tperp : ℝ)) (hpar : 0 < (Tpar : ℝ))
    (hn : n ≠ 0) :
    pressureTensor (biMaxwellian m kB Tperp Tpar n u) m =
      Matrix.diagonal ![n * (kB * Tperp), n * (kB * Tperp), n * (kB * Tpar)] := by
  rw [biMaxwellian, pressureTensor_gaussianDistribution m
    (velocityVariance_biMaxwellian_ne_zero hm kB hperp hpar) hn]
  congr 1
  funext i
  rw [mul_right_comm]
  fin_cases i <;>
  simp [mass_mul_velocityVariance hm, mul_comm]

/-- The scalar pressure of a bi-Maxwellian is formed with the mean temperature
`(2 Tperp + Tpar) / 3`. -/
lemma pressure_biMaxwellian (hperp : 0 < (Tperp : ℝ)) (hpar : 0 < (Tpar : ℝ)) (hn : n ≠ 0) :
    pressure (biMaxwellian m kB Tperp Tpar n u) m =
      n * (kB * ((2 * Tperp + Tpar) / 3)) := by
  rw [pressure, pressureTensor_biMaxwellian hm kB hperp hpar hn, Matrix.trace_fin_three]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end VelocityDistribution

end KineticTheory
