/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Physlib.Electromagnetism.Dynamics.Basic
public import Physlib.SpaceAndTime.Space.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.Gamma
/-!

# The screened potential of a point charge

The potential `Q exp (-k r) / (4 π ε₀ r)` of a point charge in a screening medium.

## i. Overview

In a medium that responds to a potential `φ` with the charge density `-ε₀ k² φ`, such as a plasma
in the linear Debye–Hückel approximation, the potential of a point charge `Q` at rest satisfies
`(-Δ + k²) φ = (Q / ε₀) δ`. Its solution is the screened potential
`φ(r) = Q exp (-k r) / (4 π ε₀ r)` at distance `r` from the charge, also called the Yukawa
potential. For `k = 0` it is the Coulomb potential. The wavenumber `k` is the inverse of the
screening length, which in a plasma is the Debye length.

This module defines the screened potential as a function of the distance, with its derivative, and
shows the radial form `φ'' + (2 / r) φ' = k² φ` of the equation away from the charge. The equation
with the point charge, in the sense of distributions, is in
`Electromagnetism.screenedPotentialDistribution_equation`.

## ii. Key results

- `Electromagnetism.screenedPotential` : The screened potential of a point charge.
- `Electromagnetism.screenedPotential_radial_equation` : It satisfies the screening equation away
  from the charge.
- `Electromagnetism.screenedPotential_zero_wavenumber` : Without screening it is the Coulomb
  potential.
- `Electromagnetism.tendsto_screenedPotential_atTop` : It is unbounded near a positive charge.
- `Electromagnetism.integral_screenedPotential` : Its integral over space.

## iii. Table of contents

- A. The potential and its radial equation
- B. The singularity at the charge
- C. The integral over space

## iv. References

* D. A. Gurnett and A. Bhattacharjee, Introduction to Plasma Physics, second edition, Cambridge
  University Press, 2017, Section 2.2 on page 7: the linearized equation (2.2.5), its radial form
  (2.2.6) and the Debye–Hückel potential (2.2.9). [ref: gurnett_bhattacharjee_2017]
* D. R. Nicholson, Introduction to Plasma Theory, Wiley, 1983, Section 1.2 on pages 2 and 3:
  Poisson's equation with the test charge (1.1) and the shielded potential (1.8), in Gaussian
  units. [ref: nicholson_1983]
-/

@[expose] public section

namespace Electromagnetism

open Filter MeasureTheory Topology

/-!

## A. The potential and its radial equation

-/

/-- The potential `Q exp (-k r) / (4 π ε₀ r)` at distance `r` from a point charge `Q` in a medium
with screening wavenumber `k`, such as a plasma with Debye wavenumber `k`. -/
noncomputable def screenedPotential (𝓕 : FreeSpace) (Q k r : ℝ) : ℝ :=
  Q * Real.exp (-(k * r)) / (4 * Real.pi * 𝓕.ε₀ * r)

/-- The derivative of the screened potential with respect to the distance. -/
noncomputable def screenedPotentialDeriv (𝓕 : FreeSpace) (Q k r : ℝ) : ℝ :=
  -(k + r⁻¹) * screenedPotential 𝓕 Q k r

variable {𝓕 : FreeSpace} {Q k r : ℝ}

/-- The first derivative of the screened potential. -/
lemma hasDerivAt_screenedPotential (hr : r ≠ 0) :
    HasDerivAt (screenedPotential 𝓕 Q k) (screenedPotentialDeriv 𝓕 Q k r) r := by
  have hε := 𝓕.ε₀_ne_zero
  have hπ := Real.pi_ne_zero
  have h1 : HasDerivAt (fun r => Real.exp (-(k * r))) (Real.exp (-(k * r)) * -(k * 1)) r :=
    (((hasDerivAt_id r).const_mul k).neg).exp
  have h := (h1.const_mul Q).div ((hasDerivAt_id r).const_mul (4 * Real.pi * 𝓕.ε₀))
    (mul_ne_zero (by positivity) hr)
  refine h.congr_deriv ?_
  simp only [screenedPotentialDeriv, screenedPotential, id]
  field_simp
  ring

/-- Away from the point charge the screened potential satisfies the equation
`φ'' + (2 / r) φ' = k² φ`, whose left side is the Laplacian of a function of the distance. -/
lemma screenedPotential_radial_equation (hr : r ≠ 0) :
    HasDerivAt (screenedPotentialDeriv 𝓕 Q k)
      (k ^ 2 * screenedPotential 𝓕 Q k r - 2 / r * screenedPotentialDeriv 𝓕 Q k r) r := by
  have h := (((hasDerivAt_inv hr).const_add k).neg).mul (hasDerivAt_screenedPotential (𝓕 := 𝓕)
    (Q := Q) (k := k) hr)
  refine h.congr_deriv ?_
  simp only [screenedPotentialDeriv, Pi.neg_apply]
  field_simp
  ring

/-- Without screening the screened potential is the Coulomb potential. -/
@[simp]
lemma screenedPotential_zero_wavenumber : screenedPotential 𝓕 Q 0 r =
    Q / (4 * Real.pi * 𝓕.ε₀ * r) := by simp [screenedPotential]

/-!

## B. The singularity at the charge

-/

/-- The potential of a positive charge is unbounded near the charge. In a plasma the linear
response that gives the screening fails there. -/
lemma tendsto_screenedPotential_atTop (hQ : 0 < Q) :
    Tendsto (screenedPotential 𝓕 Q k) (𝓝[>] 0) atTop := by
  have hε := 𝓕.ε₀_pos
  have hc : Tendsto (fun r => Q * Real.exp (-(k * r)) / (4 * Real.pi * 𝓕.ε₀)) (𝓝[>] 0)
      (𝓝 (Q / (4 * Real.pi * 𝓕.ε₀))) := by
    have h : Continuous fun r => Q * Real.exp (-(k * r)) / (4 * Real.pi * 𝓕.ε₀) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine (hc.pos_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero).congr fun r => ?_
  rw [screenedPotential, ← div_div (Q * Real.exp (-(k * r))) (4 * Real.pi * 𝓕.ε₀) r,
    div_eq_mul_inv _ r]

/-!

## C. The integral over space

-/

/-- The integral of the screened potential over space is the charge divided by the vacuum
permittivity and the squared screening wavenumber. -/
lemma integral_screenedPotential (hk : 0 < k) :
    ∫ x : Space, screenedPotential 𝓕 Q k ‖x‖ = Q / (𝓕.ε₀ * k ^ 2) := by
  have hε := 𝓕.ε₀_ne_zero
  have hπ := Real.pi_ne_zero
  have hint : ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(k * r)) = 1 / k ^ 2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := k) two_pos hk
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one] at h
    norm_num at h
    rw [one_div, ← h]
  have hpt (r : ℝ) (hr : r ∈ Set.Ioi (0 : ℝ)) : r ^ 2 • screenedPotential 𝓕 Q k r =
      Q / (4 * Real.pi * 𝓕.ε₀) * (r * Real.exp (-(k * r))) := by
    have hr0 : r ≠ 0 := (Set.mem_Ioi.mp hr).ne'
    rw [screenedPotential, smul_eq_mul]
    field_simp
  rw [integral_fun_norm_addHaar volume (screenedPotential 𝓕 Q k), Space.finrank_eq_dim,
    setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, hint,
    Space.volume_metricBall_three_real]
  simp only [one_div, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

end Electromagnetism
