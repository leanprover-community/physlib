/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PhyslibAlpha.Relativity.Modified.ChameleonScreening.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!

# Thin-shell chameleon screening

Thin-shell screening parameter, screened fifth-force ratio, and exterior scalar profile.

## i. Overview

When only a thin surface layer of a spherical body sources its scalar field, the exterior fifth
force is suppressed relative to Newtonian gravity. The thin-shell parameter measures the surface
field variation against the body's Newtonian surface potential, and the exterior profile
`φ(r) = φ∞ - Q / r` fixes the resulting scalar force outside the body.

This module defines the thin-shell parameter, the screening factor, and the exterior scalar
profile, and proves the screened and unscreened fifth-force bounds.

## ii. Key results

- `thinShellParameter`, `screeningFactor`, `thin_shell_suppressed`, `screeningFactor_eq_one_iff` :
  thin-shell parameter and the screening factor capped at one.
- `exteriorScalarProfile`, `hasDerivAt_exteriorScalarProfile`, `exteriorScalarProfile_surface` :
  exterior scalar profile and its radial derivative.
- `fifthForceRatio`, `fifthForceRatio_eq`, `fifthForceRatio_thin_shell`, `thin_shell_weak`,
  `thick_shell_strong` : fifth-force ratio and screened versus unscreened bounds.

## iii. Table of contents

- A. Thin-shell screening factor and exterior profile

## iv. References

* Justin Khoury and Amanda Weltman, *Chameleon Fields: Awaiting Surprises for Tests of Gravity in
  Space*, *Physical Review Letters* (2004), pp. 1-4 (https://arxiv.org/pdf/astro-ph/0309300#page=1).
  [ref: KhouryWeltman2004]
* Justin Khoury and Amanda Weltman, *Chameleon Cosmology*, *Physical Review D* (2004), Sec. II-IV
  (https://arxiv.org/pdf/astro-ph/0309411#page=2). [ref: KhouryWeltman2004Cosmology]
-/

@[expose] public section

namespace GeneralRelativity.Modified

namespace ChameleonScreening

/-!

## A. Thin-shell screening factor and exterior profile

When only a thin surface layer of a body sources the scalar gradient, the exterior scalar profile
produces a suppressed fifth-force ratio.

-/

/-- Thin-shell parameter of a body, the magnitude of its surface scalar field variation divided
by twice the product of its scalar coupling, the scalar–tensor mass scale, and its Newtonian
surface potential. -/
noncomputable def thinShellParameter (deltaPhi β M Phi : ℝ) : ℝ :=
  |deltaPhi| / (2 * β * M * |Phi|)

/-- Surviving fraction of the unscreened fifth force, capped at one. -/
noncomputable def screeningFactor (Δ : ℝ) : ℝ := min Δ 1

/-- Non-negativity of the thin-shell parameter when the denominator factor is non-negative. -/
lemma thinShellParameter_nonneg {deltaPhi β M Phi : ℝ} (h : 0 ≤ 2 * β * M * |Phi|) :
    0 ≤ thinShellParameter deltaPhi β M Phi :=
  div_nonneg (abs_nonneg deltaPhi) h

/-- Thin-shell suppression: `Δ ≤ ε` implies `screeningFactor Δ ≤ ε`. -/
lemma thin_shell_suppressed {Δ ε : ℝ} (h : Δ ≤ ε) : screeningFactor Δ ≤ ε :=
  (min_le_left Δ 1).trans h

/-- The screening factor saturates at `1` exactly when the thin-shell parameter is at least `1`. -/
lemma screeningFactor_eq_one_iff (Δ : ℝ) : screeningFactor Δ = 1 ↔ 1 ≤ Δ :=
  min_eq_right_iff

/-- Exterior scalar field profile outside a spherical body with asymptotic value `φ∞`, scalar
charge `Q`, and radius `r`. -/
noncomputable def exteriorScalarProfile (φinf Q r : ℝ) : ℝ := φinf - Q / r

/-- The derivative of the exterior scalar profile at radius `r` is its scalar charge divided by
`r²`. -/
lemma hasDerivAt_exteriorScalarProfile (φinf Q r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (exteriorScalarProfile φinf Q) (Q / r ^ 2) r := by
  have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-1 / r ^ 2) r :=
    HasDerivAt.inv (hasDerivAt_id r) hr
  have hQ : HasDerivAt (fun s : ℝ => Q * s⁻¹) (Q * (-1 / r ^ 2)) r :=
    HasDerivAt.const_mul Q hinv
  have hsub : HasDerivAt (fun s : ℝ => φinf - Q * s⁻¹) (0 - Q * (-1 / r ^ 2)) r :=
    (hasDerivAt_const r φinf).sub hQ
  have hval : (0 - Q * (-1 / r ^ 2)) = Q / r ^ 2 := by
    field_simp
    ring
  rw [hval] at hsub
  have hex : exteriorScalarProfile φinf Q = fun s => φinf - Q * s⁻¹ := by
    funext s
    simp [exteriorScalarProfile, div_eq_mul_inv]
  rw [hex]
  exact hsub

/-- Ratio of the fifth force to Newtonian surface gravity at radius `r`. -/
noncomputable def fifthForceRatio (Q Phi R r : ℝ) : ℝ := (Q / r ^ 2) / (Phi * R / r ^ 2)

/-- Away from the origin, the fifth-force ratio is the scalar charge divided by the product of
the Newtonian surface potential and the body radius. -/
lemma fifthForceRatio_eq (Q Phi R r : ℝ) (hr : r ≠ 0) :
    fifthForceRatio Q Phi R r = Q / (Phi * R) := by
  simp only [fifthForceRatio]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  field_simp

/-- When the thin-shell scalar charge is `Δ` times the surface potential times radius, the
exterior fifth force is `Δ` times gravity. -/
lemma fifthForceRatio_thin_shell (Δ Phi R r : ℝ) (h : Phi * R ≠ 0) (hr : r ≠ 0) :
    fifthForceRatio (Δ * Phi * R) Phi R r = Δ := by
  have hPhi : Phi ≠ 0 := (mul_ne_zero_iff.mp h).1
  have hR : R ≠ 0 := (mul_ne_zero_iff.mp h).2
  rw [fifthForceRatio_eq _ Phi R r hr]
  field_simp

/-- At the stellar surface, the exterior profile equals the asymptotic value minus the thin-shell
parameter times the surface potential. -/
lemma exteriorScalarProfile_surface (φinf Δ Phi R : ℝ) (hR : R ≠ 0) :
    exteriorScalarProfile φinf (Δ * Phi * R) R = φinf - Δ * Phi := by
  simp only [exteriorScalarProfile]
  field_simp

/-- Thin shell implies weak fifth force: `Δ ≤ ε` caps the fifth-force ratio at `ε`. -/
lemma thin_shell_weak (Δ ε Phi R r : ℝ) (hPR : Phi * R ≠ 0) (hr : r ≠ 0)
    (h : Δ ≤ ε) : fifthForceRatio (Δ * Phi * R) Phi R r ≤ ε := by
  rw [fifthForceRatio_thin_shell Δ Phi R r hPR hr]
  exact h

/-- Thick shell implies an order-one unscreened fifth force (`1 ≤ fifthForceRatio`). -/
lemma thick_shell_strong (Δ Phi R r : ℝ) (hPR : Phi * R ≠ 0) (hr : r ≠ 0)
    (h : 1 ≤ Δ) : 1 ≤ fifthForceRatio (Δ * Phi * R) Phi R r := by
  rw [fifthForceRatio_thin_shell Δ Phi R r hPR hr]
  exact h

end ChameleonScreening

end GeneralRelativity.Modified
