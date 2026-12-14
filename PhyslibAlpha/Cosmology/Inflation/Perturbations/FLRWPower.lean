/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Cosmology.Inflation.Perturbations.CurvaturePower
public import PhyslibAlpha.Cosmology.Inflation.Perturbations.FLRW

/-!
# Canonical curvature power at a reference time

Evaluate the leading single-field spectrum using the kinetic coefficient of a flat FLRW model.

## i. Overview

Freeze H and the kinetic coefficient at cosmic time t. Use the resulting
inverse-time pump and unit sound speed in the conformal-time mode equation.
The incoming conditions fix the normalization of the solution.

## ii. Key results

- `canonicalAmplitude` uses the reduced Planck mass in units with ℏ = c = 1.
- `canonicalScalar_power` gives H²/(8π²ε Mₚ²) at the reference time.

## iii. Table of contents

- A. Frozen background coefficients

## iv. References

- Yi Wang, [Inflation, Cosmic Perturbations and Non-Gaussianities](https://arxiv.org/pdf/1303.1523v4#page=25),
  section II.E, Eqs. (84)–(89). [ref: wang2013]
-/

open Complex Filter Set QFT.Quadratic QFT.Quadratic.OneMode
open Cosmology.Inflation Cosmology.Inflation.Perturbations
open scoped Topology ComplexConjugate
@[expose] public noncomputable section
namespace Cosmology.FLRW

open FriedmannEquation

/-!
## A. Frozen background coefficients
-/

variable (U : FLRW) (M : ReducedPlanckMass) (t : Time)

local notation "H₀" => hubbleConstant U.a t

/-- Mode scale for the canonical scalar at the reference time. -/
def canonicalAmplitude : ℝ :=
  Curvature.amplitude H₀ (U.hubbleSlowRoll t) ((M : ℝ) ^ 2) 1

/-- The pump uses the kinetic coefficient after eliminating the lapse and shift.
The reference time can be chosen separately for each wavenumber. -/
lemma canonicalScalar_power (flat : U.geometry = .Flat) (ht : t ∈ U.I)
    (hh : 0 < H₀) (he : 0 < U.hubbleSlowRoll t) {k : ℝ} (hk : 0 < k)
    {z : ℝ → ℝ} {q v : ℝ → ℂ}
    (hz : ∀ τ : ℝ, τ < 0 → z τ ^ 2 =
      2 * (U.canonicalScalar flat M).kinetic t.val / (H₀ ^ 2 * τ ^ 2))
    (eq : ∀ τ : ℝ, τ < 0 → Euler (Curvature.reduced z (fun _ => 1) k) (lift q) (lift v) τ)
    (pos : Tendsto (Massive.rotate k q) atBot (𝓝 (Massive.scale (U.canonicalAmplitude M t) k : ℂ)))
    (vel : Tendsto (Massive.rotate k v) atBot
      (𝓝 (-(Complex.I * k) * Massive.scale (U.canonicalAmplitude M t) k))) :
    Tendsto (fun τ => (k^3/(2*Real.pi^2) : ℝ) * (q τ * conj (q τ))) (𝓝[<] (0:ℝ))
      (𝓝 ((H₀ ^ 2 / (8 * Real.pi ^ 2 * U.hubbleSlowRoll t * (M : ℝ) ^ 2) : ℝ) : ℂ)) := by
  have hK := (U.canonicalScalar_coefficients flat M ht hh.ne').1
  have h := Curvature.vacuum_power hh he M.sq_pos zero_lt_one hk (z := z) (q := q) (v := v)
  simp only [one_pow, mul_one, one_mul] at h
  simp only [hK, ← mul_assoc] at hz
  exact h hz eq pos vel

end Cosmology.FLRW
