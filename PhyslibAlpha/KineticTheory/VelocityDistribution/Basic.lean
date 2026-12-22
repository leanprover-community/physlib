/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Tactic.Lemma
/-!

# Velocity distributions

A distribution function in velocity space, its density and its mean velocity.

## i. Overview

In kinetic theory a gas of particles is described by a distribution function. At a fixed time and
position this is a function `f` of the velocity, and `f v` is the number of particles per unit
volume of position space and per unit volume of velocity space. The simplest fluid quantities are
its first moments: the number density `n = ∫ f dv` and the mean velocity `u = (∫ v f dv) / n`.

A velocity distribution is modelled as a real function on three-dimensional velocity space
`EuclideanSpace ℝ (Fin 3)`, integrated against Lebesgue measure. This is the form in which the
distributions of physics, such as the Maxwellian, are written down, and it lets the moments be
ordinary Bochner integrals. A distribution is a number of particles per unit volume; the particle
mass enters only the moments that carry momentum or energy, and it is passed to those moments
separately.

The moments of a distribution supply the density, velocity and stress of the fluid description,
as in `Physlib.FluidDynamics`. The dimension is fixed at three; a version for velocity space of
any dimension, matching the fluid layer, is left for later.

This module also proves that the moments up to second order exist when the density and the
kinetic energy are finite.

## ii. Key results

All names are in the namespace `KineticTheory`.

- `VelocityDistribution` : The type of distribution functions in velocity space.
- `VelocityDistribution.density`, `VelocityDistribution.meanVelocity` : The number density and
  the mean velocity.
- `VelocityDistribution.integral_apply_mul` : The particle flux `∫ v f dv` is `n u`.
- `VelocityDistribution.integral_sub_meanVelocity_mul` : The first moments relative to the mean
  velocity vanish.
- `VelocityDistribution.integrable_sub_mul_sub_mul` : The second moments relative to any
  velocity exist if the density and the kinetic energy are finite.

## iii. Table of contents

- A. Velocity distributions and their first moments
- B. Integrability
- C. The particle flux

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, section 5.1,
  equations (5.1.4) and (5.1.5) on page 149 for the density and the average velocity.
  [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

namespace KineticTheory

open MeasureTheory

/-!

## A. Velocity distributions and their first moments

-/

/-- A distribution function in velocity space at a fixed time and position. Its value `f v` is the
number of particles per unit volume of position space and per unit volume of velocity space at
the velocity `v`. -/
abbrev VelocityDistribution := EuclideanSpace ℝ (Fin 3) → ℝ

namespace VelocityDistribution

variable (f : VelocityDistribution)

/-- The number density `n = ∫ f dv` of a velocity distribution `f`: the number of particles per
unit volume of position space. -/
noncomputable def density : ℝ := ∫ v, f v

/-- The mean velocity `u = (∫ v f dv) / n` of a velocity distribution `f` with number density `n`,
defined by components. It is zero if the density vanishes. -/
noncomputable def meanVelocity : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => (∫ v, v i * f v) / density f

/-- The integral of a velocity distribution over velocity space is its number density. -/
lemma integral_eq_density : ∫ v, f v = density f := rfl

/-- The components of the mean velocity `u_i = (∫ v_i f dv) / n`. -/
lemma meanVelocity_apply (i : Fin 3) :
    meanVelocity f i = (∫ v, v i * f v) / density f := rfl

/-!

## B. Integrability

-/

variable {f}

/-- The second moments `∫ v_i v_j f dv` exist if the density and the kinetic energy are
finite. -/
lemma integrable_apply_mul_apply_mul (h0 : Integrable f)
    (h2 : Integrable fun v => ‖v‖ ^ 2 * f v) (i j : Fin 3) :
    Integrable fun v => v i * v j * f v := by
  have hm : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin 3) => v i * v j) :=
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v i * v j).aestronglyMeasurable
  refine h2.mono (hm.mul h0.aestronglyMeasurable) (Filter.Eventually.of_forall fun v => ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_norm, sq]
  gcongr
  · exact PiLp.norm_apply_le v i
  · exact PiLp.norm_apply_le v j

/-- The first moments `∫ v_i f dv` exist if the density and the kinetic energy are finite. -/
lemma integrable_apply_mul (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v)
    (i : Fin 3) : Integrable fun v => v i * f v := by
  have hm : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin 3) => v i) :=
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v i).aestronglyMeasurable
  refine (h0.norm.add h2.norm).mono' (hm.mul h0.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v => ?_)
  have hv : ‖v i‖ ≤ 1 + ‖v‖ ^ 2 := by
    nlinarith [PiLp.norm_apply_le v i, sq_nonneg (‖v‖ - 1), norm_nonneg v]
  calc ‖v i * f v‖ = ‖v i‖ * ‖f v‖ := norm_mul _ _
    _ ≤ (1 + ‖v‖ ^ 2) * ‖f v‖ := by gcongr
    _ = ‖f v‖ + ‖‖v‖ ^ 2 * f v‖ := by rw [norm_mul, norm_pow, norm_norm]; ring

/-- The first moments `∫ (v_j - c) f dv` relative to a velocity component `c` exist if the
density and the kinetic energy are finite. -/
lemma integrable_sub_apply_mul (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v)
    (c : ℝ) (j : Fin 3) : Integrable fun v => (v j - c) * f v := by
  simp only [sub_mul]
  exact (integrable_apply_mul h0 h2 j).sub (h0.const_mul c)

/-- The second moments `∫ (v_i - u_i) (v_j - u_j) f dv` relative to a velocity `u` exist if the
density and the kinetic energy are finite. -/
lemma integrable_sub_mul_sub_mul (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v)
    (u : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    Integrable fun v => (v i - u i) * (v j - u j) * f v := by
  have h := ((integrable_apply_mul_apply_mul h0 h2 i j).sub
    ((integrable_apply_mul h0 h2 i).const_mul (u j))).sub
      ((integrable_apply_mul h0 h2 j).const_mul (u i)) |>.add (h0.const_mul (u i * u j))
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- The second moment `∫ |v - u|² f dv` relative to a velocity `u` exists if the density and the
kinetic energy are finite. -/
lemma integrable_norm_sub_sq_mul (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v)
    (u : EuclideanSpace ℝ (Fin 3)) : Integrable fun v => ‖v - u‖ ^ 2 * f v := by
  have h := ((integrable_sub_mul_sub_mul h0 h2 u 0 0).add
    (integrable_sub_mul_sub_mul h0 h2 u 1 1)).add (integrable_sub_mul_sub_mul h0 h2 u 2 2)
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only [Pi.add_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, PiLp.sub_apply]
  ring

/-!

## C. The particle flux

-/

/-- The particle flux `∫ v_i f dv` is the product `n u_i` of the number density and the mean
velocity, if the density is nonzero. -/
lemma integral_apply_mul (hn : density f ≠ 0) (i : Fin 3) :
    ∫ v, v i * f v = density f * meanVelocity f i := by
  rw [meanVelocity_apply, mul_div_cancel₀ _ hn]

/-- The first moments `∫ (v_j - u_j) f dv` relative to the mean velocity `u` vanish, if the
density is nonzero and the density and the kinetic energy are finite. -/
lemma integral_sub_meanVelocity_mul (h0 : Integrable f)
    (h2 : Integrable fun v => ‖v‖ ^ 2 * f v) (hn : density f ≠ 0) (j : Fin 3) :
    ∫ v, (v j - meanVelocity f j) * f v = 0 := by
  simp only [sub_mul]
  rw [integral_sub (integrable_apply_mul h0 h2 j) (h0.const_mul _), integral_const_mul,
    integral_apply_mul hn, integral_eq_density f]
  ring

/-- A nonnegative distribution with vanishing number density vanishes at almost every
velocity. -/
lemma ae_eq_zero_of_density_eq_zero (hf : ∀ v, 0 ≤ f v) (h0 : Integrable f)
    (hn : density f = 0) : f =ᵐ[volume] 0 :=
  (integral_eq_zero_iff_of_nonneg hf h0).mp hn

end VelocityDistribution

end KineticTheory
