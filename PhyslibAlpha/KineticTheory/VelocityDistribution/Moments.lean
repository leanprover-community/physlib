/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import PhyslibAlpha.KineticTheory.VelocityDistribution.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
/-!

# Velocity moments of a distribution function

The momentum flux, pressure tensor, heat flux and energy flux of a velocity distribution.

## i. Overview

A gas of particles of mass `m` is described at a fixed time and position by a velocity
distribution `f`, with number density `n` and mean velocity `u`. The fluid quantities that carry
momentum or energy are the second and third moments of `f`. The pressure tensor and the heat flux
are formed with the velocity `v - u` relative to the mean. The momentum flux, the kinetic energy
density and the energy flux are formed with the velocity `v` itself, and each of them separates
into a part carried by the mean flow and a part due to the pressure and the heat flux.

The particle mass `m` is a real number, passed to each moment that carries momentum or energy.
The definitions make sense for every `m`; positive semidefiniteness of the pressure tensor needs
`0 ≤ m`.

These moments are the stress and energy of the fluid description, as in `Physlib.FluidDynamics`:
the stress tensor of the fluid is minus the pressure tensor.

## ii. Key results

All names are in the namespace `KineticTheory`.

- `VelocityDistribution.pressureTensor`, `VelocityDistribution.pressure`,
  `VelocityDistribution.heatFlux` : The moments relative to the mean velocity.
- `VelocityDistribution.momentumFlux_eq` : The momentum flux is the sum of `m n u u` and the
  pressure tensor.
- `VelocityDistribution.kineticEnergyDensity_eq` : The kinetic energy density is the sum of
  `m n |u|² / 2` and `3 p / 2`.
- `VelocityDistribution.pressureTensor_posSemidef` : The pressure tensor of a nonnegative
  distribution is positive semidefinite for `0 ≤ m`.
- `VelocityDistribution.heatFlux_eq_zero_of_symmetric` : The heat flux vanishes for a distribution
  that is symmetric about its mean velocity.
- `VelocityDistribution.energyFlux_eq` : The energy flux is the sum of the energy carried by the
  mean flow, the work done by the pressure and the heat flux.

## iii. Table of contents

- A. The moments
- B. The momentum flux and the energy density
- C. The pressure tensor
- D. Symmetric distributions
- E. The energy flux

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, section 5.1,
  equations (5.1.6) and (5.1.7) on page 149 for the kinetic energy density and the pressure
  tensor, and section 5.4, equation (5.4.11) on page 159 for the decomposition of the momentum
  flux and equation (5.4.31) on page 162 for the energy flux. [ref: gurnett_bhattacharjee_2017]
-/

@[expose] public section

namespace KineticTheory

open MeasureTheory

namespace VelocityDistribution

variable (f : VelocityDistribution) (m : ℝ)

/-!

## A. The moments

-/

/-- The momentum flux `m ∫ v v f dv` of a velocity distribution `f` of particles of mass `m`. -/
noncomputable def momentumFlux : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => m * ∫ v, v i * v j * f v

/-- The pressure tensor `m ∫ (v - u) (v - u) f dv` of a velocity distribution `f` of particles of
mass `m`, where `u` is the mean velocity. -/
noncomputable def pressureTensor : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => m * ∫ v, (v i - meanVelocity f i) * (v j - meanVelocity f j) * f v

/-- The scalar pressure `p`, one third of the trace of the pressure tensor. -/
noncomputable def pressure : ℝ := (pressureTensor f m).trace / 3

/-- The heat flux `(m / 2) ∫ |v - u|² (v - u) f dv` of a velocity distribution `f` of particles of
mass `m`, where `u` is the mean velocity, defined by components. -/
noncomputable def heatFlux : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i =>
    m / 2 * ∫ v, ‖v - meanVelocity f‖ ^ 2 * (v i - meanVelocity f i) * f v

/-- The density of kinetic energy `∫ (m |v|² / 2) f dv` of a velocity distribution `f` of
particles of mass `m`. -/
noncomputable def kineticEnergyDensity : ℝ := ∫ v, 1 / 2 * m * ‖v‖ ^ 2 * f v

/-- The flux of kinetic energy `∫ (m |v|² / 2) v f dv` of a velocity distribution `f` of particles
of mass `m`, defined by components. -/
noncomputable def energyFlux : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => ∫ v, 1 / 2 * m * ‖v‖ ^ 2 * v i * f v

/-- The components `m ∫ v_i v_j f dv` of the momentum flux. -/
lemma momentumFlux_apply (i j : Fin 3) :
    momentumFlux f m i j = m * ∫ v, v i * v j * f v := rfl

/-- The components `m ∫ (v_i - u_i) (v_j - u_j) f dv` of the pressure tensor, where `u` is the
mean velocity. -/
lemma pressureTensor_apply (i j : Fin 3) : pressureTensor f m i j =
    m * ∫ v, (v i - meanVelocity f i) * (v j - meanVelocity f j) * f v := rfl

/-- The components `(m / 2) ∫ |v - u|² (v_i - u_i) f dv` of the heat flux, where `u` is the mean
velocity. -/
lemma heatFlux_apply (i : Fin 3) : heatFlux f m i =
    m / 2 * ∫ v, ‖v - meanVelocity f‖ ^ 2 * (v i - meanVelocity f i) * f v := rfl

/-- The components `∫ (m |v|² / 2) v_i f dv` of the energy flux. -/
lemma energyFlux_apply (i : Fin 3) :
    energyFlux f m i = ∫ v, 1 / 2 * m * ‖v‖ ^ 2 * v i * f v := rfl

/-- The pressure tensor is symmetric. -/
lemma pressureTensor_transpose : (pressureTensor f m).transpose = pressureTensor f m := by
  ext i j
  simp only [Matrix.transpose_apply, pressureTensor_apply]
  congr 2
  funext v
  ring

/-!

## B. The momentum flux and the energy density

-/

variable {f}

/-- The momentum flux is the sum of the flux `m n u u` carried by the mean flow and the pressure
tensor, where `m` is the particle mass, `n` the number density and `u` the mean velocity. -/
lemma momentumFlux_eq (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v)
    (hn : density f ≠ 0) (i j : Fin 3) :
    momentumFlux f m i j =
      m * density f * meanVelocity f i * meanVelocity f j + pressureTensor f m i j := by
  set u := meanVelocity f with hu
  have hij := integrable_apply_mul_apply_mul h0 h2 i j
  have hi := (integrable_apply_mul h0 h2 i).const_mul (u j)
  have hj := (integrable_apply_mul h0 h2 j).const_mul (u i)
  have hsplit : ∫ v, (v i - u i) * (v j - u j) * f v =
      (∫ v, v i * v j * f v) - u j * (∫ v, v i * f v) - u i * (∫ v, v j * f v) +
        u i * u j * ∫ v, f v := by
    have h1 : Integrable fun v => v i * v j * f v - u j * (v i * f v) := hij.sub hi
    have h3 : Integrable fun v => v i * v j * f v - u j * (v i * f v) - u i * (v j * f v) :=
      h1.sub hj
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_sub hij hi,
      ← integral_sub h1 hj, ← integral_add h3 (h0.const_mul _)]
    congr 1
    funext v
    ring
  rw [pressureTensor_apply, ← hu, hsplit, integral_apply_mul hn, integral_apply_mul hn, ← hu,
    integral_eq_density f, momentumFlux_apply]
  ring

/-- The kinetic energy density is half the trace of the momentum flux. -/
lemma kineticEnergyDensity_eq_trace (h0 : Integrable f)
    (h2 : Integrable fun v => ‖v‖ ^ 2 * f v) :
    kineticEnergyDensity f m = (momentumFlux f m).trace / 2 := by
  have h (i : Fin 3) := integrable_apply_mul_apply_mul h0 h2 i i
  have h01 : Integrable fun v => v 0 * v 0 * f v + v 1 * v 1 * f v := (h 0).add (h 1)
  simp only [kineticEnergyDensity, Matrix.trace_fin_three, momentumFlux_apply]
  rw [← mul_add, ← mul_add, ← integral_add (h 0) (h 1), ← integral_add h01 (h 2),
    mul_div_right_comm, ← integral_const_mul]
  congr 1
  funext v
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  ring

/-- The kinetic energy density is the sum of the energy `m n |u|² / 2` of the mean flow and the
internal energy `3 p / 2`, where `m` is the particle mass, `n` the number density, `u` the mean
velocity and `p` the scalar pressure. -/
lemma kineticEnergyDensity_eq (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v)
    (hn : density f ≠ 0) :
    kineticEnergyDensity f m =
      density f * (1 / 2 * m * ‖meanVelocity f‖ ^ 2) + 3 / 2 * pressure f m := by
  rw [kineticEnergyDensity_eq_trace m h0 h2, pressure,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Matrix.trace_fin_three, Matrix.trace_fin_three, momentumFlux_eq m h0 h2 hn,
    momentumFlux_eq m h0 h2 hn, momentumFlux_eq m h0 h2 hn]
  ring

/-!

## C. The pressure tensor

-/

/-- The quadratic form `a ⬝ P a` of the pressure tensor `P` is `m ∫ (a ⬝ (v - u))² f dv`, where `m`
is the particle mass and `u` the mean velocity. -/
lemma dotProduct_pressureTensor_mulVec (h0 : Integrable f)
    (h2 : Integrable fun v => ‖v‖ ^ 2 * f v) (a : Fin 3 → ℝ) :
    a ⬝ᵥ (pressureTensor f m).mulVec a =
      m * ∫ v, (∑ i, a i * (v i - meanVelocity f i)) ^ 2 * f v := by
  set u := meanVelocity f with hu
  have hint (i j : Fin 3) := (integrable_sub_mul_sub_mul h0 h2 u i j).const_mul (a i * a j)
  have hsum (v : EuclideanSpace ℝ (Fin 3)) : (∑ i, a i * (v i - u i)) ^ 2 * f v =
      ∑ i, ∑ j, a i * a j * ((v i - u i) * (v j - u j) * f v) := by
    simp only [Fin.sum_univ_three]
    ring
  simp only [hsum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp only [integral_finsetSum _ fun j _ => hint _ j, integral_const_mul, dotProduct,
    Matrix.mulVec, pressureTensor_apply, ← hu, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The pressure tensor of a nonnegative distribution of particles of nonnegative mass is positive
semidefinite. -/
lemma pressureTensor_posSemidef (hm : 0 ≤ m) (hf : ∀ v, 0 ≤ f v) (h0 : Integrable f)
    (h2 : Integrable fun v => ‖v‖ ^ 2 * f v) : (pressureTensor f m).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun a => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact pressureTensor_transpose f m
  · rw [star_trivial, dotProduct_pressureTensor_mulVec m h0 h2]
    exact mul_nonneg hm (integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hf v))

/-- The scalar pressure is `p = (m / 3) ∫ |v - u|² f dv`, where `m` is the particle mass and `u`
the mean velocity. -/
lemma pressure_eq_integral (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v) :
    pressure f m = m / 3 * ∫ v, ‖v - meanVelocity f‖ ^ 2 * f v := by
  set u := meanVelocity f with hu
  have h (i : Fin 3) := integrable_sub_mul_sub_mul h0 h2 u i i
  have h01 : Integrable fun v => (v 0 - u 0) * (v 0 - u 0) * f v +
    (v 1 - u 1) * (v 1 - u 1) * f v := (h 0).add (h 1)
  have hs : ∫ v, ‖v - u‖ ^ 2 * f v = (∫ v, (v 0 - u 0) * (v 0 - u 0) * f v) +
      (∫ v, (v 1 - u 1) * (v 1 - u 1) * f v) + ∫ v, (v 2 - u 2) * (v 2 - u 2) * f v := by
    rw [← integral_add (h 0) (h 1), ← integral_add h01 (h 2)]
    congr 1
    funext v
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply]
    ring
  rw [pressure, Matrix.trace_fin_three, hs]
  simp only [pressureTensor_apply, ← hu]
  ring

/-!

## D. Symmetric distributions

-/

/-- The heat flux vanishes for a distribution that is symmetric about its mean velocity `u`, that
is, with `f (u - w) = f (u + w)` for every velocity `w`. -/
lemma heatFlux_eq_zero_of_symmetric
    (h : ∀ w, f (meanVelocity f - w) = f (meanVelocity f + w)) : heatFlux f m = 0 := by
  ext i
  set u := meanVelocity f with hu
  have hodd : ∫ v, ‖v - u‖ ^ 2 * (v i - u i) * f v = 0 := by
    have hshift : ∫ v, ‖v - u‖ ^ 2 * (v i - u i) * f v = ∫ w, ‖w‖ ^ 2 * w i * f (u + w) := by
      rw [← integral_add_left_eq_self _ u]
      simp
    have hneg : ∫ w, ‖w‖ ^ 2 * w i * f (u + w) = -∫ w, ‖w‖ ^ 2 * w i * f (u + w) := by
      refine (integral_neg_eq_self (fun w => ‖w‖ ^ 2 * w i * f (u + w)) volume).symm.trans ?_
      rw [← integral_neg]
      congr 1
      funext w
      rw [norm_neg, ← sub_eq_add_neg, h, PiLp.neg_apply]
      ring
    rw [hshift]
    linarith
  rw [heatFlux_apply, ← hu, hodd, mul_zero, PiLp.zero_apply]

/-!

## E. The energy flux

-/

/-- The energy `m |v|² v_i / 2` carried by a particle of mass `m` and velocity `v`, weighted by
`x = f v`, expanded in powers of the velocity `v - u` relative to a velocity `u`. -/
private lemma energyFlux_integrand_eq (u v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (x : ℝ) :
    1 / 2 * m * ‖v‖ ^ 2 * v i * x =
      m / 2 * (‖v - u‖ ^ 2 * (v i - u i) * x) + m / 2 * u i * (‖v - u‖ ^ 2 * x) +
        (∑ j, m * u j * ((v i - u i) * (v j - u j) * x)) +
        (∑ j, m * u i * u j * ((v j - u j) * x)) +
        1 / 2 * m * ‖u‖ ^ 2 * ((v i - u i) * x) + 1 / 2 * m * ‖u‖ ^ 2 * u i * x := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, PiLp.sub_apply]
  ring

/-- The energy flux is the sum of the energy `(m n |u|² / 2 + 3 p / 2) u` carried by the mean flow,
the work `P u` done by the pressure and the heat flux. Here `m` is the particle mass, `n` the
number density, `u` the mean velocity, `P` the pressure tensor and `p` the scalar pressure. -/
lemma energyFlux_eq (h0 : Integrable f) (h2 : Integrable fun v => ‖v‖ ^ 2 * f v)
    (h3 : ∀ i, Integrable fun v => ‖v - meanVelocity f‖ ^ 2 * (v i - meanVelocity f i) * f v)
    (hn : density f ≠ 0) (i : Fin 3) :
    energyFlux f m i =
      (density f * (1 / 2 * m * ‖meanVelocity f‖ ^ 2) + 3 / 2 * pressure f m) * meanVelocity f i +
        ∑ j, pressureTensor f m i j * meanVelocity f j + heatFlux f m i := by
  have hp := pressure_eq_integral m h0 h2
  set u := meanVelocity f with hu
  have h1z (j : Fin 3) : ∫ v, (v j - u j) * f v = 0 := integral_sub_meanVelocity_mul h0 h2 hn j
  have hA := (h3 i).const_mul (m / 2)
  have hB := (integrable_norm_sub_sq_mul h0 h2 u).const_mul (m / 2 * u i)
  have hCj (j : Fin 3) := (integrable_sub_mul_sub_mul h0 h2 u i j).const_mul (m * u j)
  have hDj (j : Fin 3) := (integrable_sub_apply_mul h0 h2 (u j) j).const_mul (m * u i * u j)
  have hC := integrable_finsetSum Finset.univ fun j _ => hCj j
  have hD := integrable_finsetSum Finset.univ fun j _ => hDj j
  have hE := (integrable_sub_apply_mul h0 h2 (u i) i).const_mul (1 / 2 * m * ‖u‖ ^ 2)
  have hF := h0.const_mul (1 / 2 * m * ‖u‖ ^ 2 * u i)
  simp only [energyFlux_apply, fun v => energyFlux_integrand_eq m u v i (f v)]
  rw [integral_add (by exact (((hA.add hB).add hC).add hD).add hE) hF,
    integral_add (by exact ((hA.add hB).add hC).add hD) hE,
    integral_add (by exact (hA.add hB).add hC) hD, integral_add (by exact hA.add hB) hC,
    integral_add hA hB, integral_finsetSum _ fun j _ => hCj j,
    integral_finsetSum _ fun j _ => hDj j]
  simp only [integral_const_mul, h1z, integral_eq_density f, hp, heatFlux_apply, ← hu,
    pressureTensor_apply, Fin.sum_univ_three]
  ring

end VelocityDistribution

end KineticTheory
