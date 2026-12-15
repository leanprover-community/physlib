/-
Copyright (c) 2026 Elijah Cavan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elijah Cavan
-/
module

public import Physlib.Cosmology.FLRW.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-!

# The flat ΛCDM solution

## i. Overview

A spatially flat universe filled with dust (pressureless matter, `ρ ∝ a⁻³`) and a positive
cosmological constant `Λ` has the exact scale factor
`a(t) = A sinh^(2/3)((3/2) √(Λ/3) c t)`. At early times `sinh x ≈ x` and it reduces to the
Einstein-de Sitter solution `a ∝ t^(2/3)`; at late times `sinh x ≈ eˣ / 2` and it approaches the
de Sitter solution `a ∝ exp(√(Λ/3) c t)`. Its Hubble parameter is
`H = √(Λ/3) c coth((3/2) √(Λ/3) c t)`, which decreases to the de Sitter value `√(Λ/3) c`.

The amplitude `A` fixes the dust density: the first-order Friedmann equation holds with
`ρ a³ = Λ c² A³ / (8 π G)`. The Big Bang is at the origin `t.val = 0` of the time chart, and every
statement assumes `0 < t.val`.

## ii. Key results

- `lambdaCDMScaleFactor`: the scale factor `a(t) = A sinh^(2/3)((3/2) √(Λ/3) c t)`.
- `hubbleConstant_lambdaCDMScaleFactor`: `H = √(Λ/3) c coth((3/2) √(Λ/3) c t)`.
- `lambdaCDMScaleFactor_firstOrderFriedmann`: it solves the flat first-order Friedmann equation
  with the dust density `ρ = Λ c² A³ / (8 π G a³)`.

## iii. Table of contents

- A. The scale factor and its derivative
- B. The Hubble parameter
- C. The first-order Friedmann equation

## iv. References

* D. Tong, Lectures on Cosmology, §1.3.3, eq. (1.61). [ref: tong_cosmology]

-/

@[expose] public section

namespace Cosmology.FLRW.FriedmannEquation

open Real Time

/-!

## A. The scale factor and its derivative

-/

/-- The flat ΛCDM scale factor `a(t) = A sinh^(2/3)((3/2) √(Λ/3) c t)` of a spatially flat universe
  of dust and a cosmological constant `Λ`. The Big Bang is at the origin `t.val = 0` of the time
  chart; the values for `t.val ≤ 0` are junk. -/
noncomputable def lambdaCDMScaleFactor (A Λ : ℝ) (c : SpeedOfLight) : Time → ℝ :=
  fun t => A * Real.sinh (3 / 2 * (√(Λ / 3) * c) * t.val) ^ (2 / 3 : ℝ)

/-- `∂ₜ a = A √(Λ/3) c cosh θ sinh^(-1/3) θ` with `θ = (3/2) √(Λ/3) c t`, for `0 < t.val`. -/
lemma deriv_lambdaCDMScaleFactor {A Λ : ℝ} {c : SpeedOfLight} (hΛ : 0 < Λ) {t : Time}
    (ht : 0 < t.val) :
    ∂ₜ (lambdaCDMScaleFactor A Λ c) t =
      A * (√(Λ / 3) * c) * Real.cosh (3 / 2 * (√(Λ / 3) * c) * t.val) *
        Real.sinh (3 / 2 * (√(Λ / 3) * c) * t.val) ^ (-1 / 3 : ℝ) := by
  have hθ : 0 < 3 / 2 * (√(Λ / 3) * c) * t.val := by
    have := c.val_pos
    have : 0 < √(Λ / 3) := Real.sqrt_pos.mpr (by linarith)
    positivity
  apply deriv_eq_of_hasDerivAt
  have h := ((((hasDerivAt_id t.val).const_mul (3 / 2 * (√(Λ / 3) * c))).sinh).rpow_const
    (p := 2 / 3) (Or.inl (Real.sinh_pos_iff.mpr hθ).ne')).const_mul A
  refine h.congr_deriv ?_
  simp only [id_eq, mul_one]
  norm_num
  ring

/-!

## B. The Hubble parameter

-/

/-- The Hubble parameter of the flat ΛCDM solution is `H = √(Λ/3) c coth θ` with
  `θ = (3/2) √(Λ/3) c t`, for `0 < t.val`. -/
lemma hubbleConstant_lambdaCDMScaleFactor {A Λ : ℝ} {c : SpeedOfLight} (hA : A ≠ 0)
    (hΛ : 0 < Λ) {t : Time} (ht : 0 < t.val) :
    hubbleConstant (lambdaCDMScaleFactor A Λ c) t =
      √(Λ / 3) * c * Real.cosh (3 / 2 * (√(Λ / 3) * c) * t.val) /
        Real.sinh (3 / 2 * (√(Λ / 3) * c) * t.val) := by
  have hθ : 0 < 3 / 2 * (√(Λ / 3) * c) * t.val := by
    have := c.val_pos
    have : 0 < √(Λ / 3) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hs := Real.sinh_pos_iff.mpr hθ
  unfold hubbleConstant
  rw [deriv_lambdaCDMScaleFactor hΛ ht, lambdaCDMScaleFactor,
    show (2 / 3 : ℝ) = -1 / 3 + 1 by norm_num, Real.rpow_add hs, Real.rpow_one]
  have hx : Real.sinh (3 / 2 * (√(Λ / 3) * c) * t.val) ^ (-1 / 3 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hs _).ne'
  generalize Real.sinh (3 / 2 * (√(Λ / 3) * c) * t.val) ^ (-1 / 3 : ℝ) = x at hx ⊢
  generalize Real.sinh (3 / 2 * (√(Λ / 3) * c) * t.val) = y at hs ⊢
  field_simp

/-!

## C. The first-order Friedmann equation

-/

/-- The flat ΛCDM solution solves the first-order Friedmann equation with `k = 0`, a cosmological
  constant `Λ > 0` and the dust density `ρ = Λ c² A³ / (8 π G a³)`, for `0 < t.val`. -/
lemma lambdaCDMScaleFactor_firstOrderFriedmann {A Λ G : ℝ} {c : SpeedOfLight} (hA : A ≠ 0)
    (hΛ : 0 < Λ) (hG : 0 < G) {t : Time} (ht : 0 < t.val) :
    FirstOrderFriedmann (lambdaCDMScaleFactor A Λ c)
      (fun s => Λ * (c : ℝ) ^ 2 * A ^ 3 / (8 * π * G * lambdaCDMScaleFactor A Λ c s ^ 3))
      0 Λ G c t := by
  have hθ : 0 < 3 / 2 * (√(Λ / 3) * c) * t.val := by
    have := c.val_pos
    have : 0 < √(Λ / 3) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hs := Real.sinh_pos_iff.mpr hθ
  have hH := hubbleConstant_lambdaCDMScaleFactor (c := c) hA hΛ ht
  unfold hubbleConstant at hH
  unfold FirstOrderFriedmann
  rw [hH]
  have ha3 : lambdaCDMScaleFactor A Λ c t ^ 3 =
      A ^ 3 * Real.sinh (3 / 2 * (√(Λ / 3) * c) * t.val) ^ 2 := by
    rw [lambdaCDMScaleFactor, mul_pow, ← Real.rpow_mul_natCast hs.le]
    norm_num
  beta_reduce
  rw [ha3]
  have hω : √(Λ / 3) ^ 2 = Λ / 3 := Real.sq_sqrt (by linarith)
  generalize 3 / 2 * (√(Λ / 3) * c) * t.val = θ at hs ⊢
  rw [div_pow, mul_pow, mul_pow, hω, Real.cosh_sq θ]
  have hπ := Real.pi_pos
  field_simp
  ring

end Cosmology.FLRW.FriedmannEquation
