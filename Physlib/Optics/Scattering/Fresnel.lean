/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!

# Fresnel scattering at a planar interface

Reflection, transmission and power balance for a single lossless dielectric interface.

## i. Overview

We consider propagating waves in two homogeneous, isotropic, nonmagnetic media.
Each polarization is treated separately. Its normalized admittance is `n * cosθ` for
TE and `n / cosθ` for TM. Both reduce to the refractive index at normal incidence.
The angle cosines are positive, excluding grazing incidence and evanescent waves.

The input amplitudes `aL, aR` and output amplitudes `bL, bR` use a basis oriented with
the direction of propagation. In a common tangential coordinate the electric field
traces are `aL - bL` on the left and `bR - aR` on the right. Thus the reflected
amplitude on the left has the opposite sign to the coefficient in a fixed basis.
The scattering matrix in this convention is `[[rL, tRL], [tLR, rR]]`.

For positive real admittances, the power carried by a mode is proportional to its
admittance times its squared amplitude modulus. The balance law allows simultaneous
illumination from both sides, with an arbitrary relative phase.

## ii. Key results

- `Optics.Scattering.modalAdmittance` : TE and TM admittances.
- `Optics.Scattering.FresnelInterface.obliqueIncidence` : Scattering of propagating modes.
- `Optics.Scattering.FresnelInterface.boundary_eq` : Continuity of the two tangential fields.
- `Optics.Scattering.FresnelInterface.power_eq` : Power conservation for complex amplitudes.
- `Optics.Scattering.FresnelInterface.reciprocity` : Weighted reciprocity of transmission.

## iii. Table of contents

- A. Polarization mode tags and modal admittances
- B. Scalar Fresnel interfaces
- C. Weighted power conservation and reciprocity

## iv. References

- M. Born and E. Wolf, *Principles of Optics*, 7th expanded ed. [ref: born_wolf_optics]

-/

@[expose] public section

namespace Optics
namespace Scattering

/-!

## A. Polarization mode tags and modal admittances

-/

/-- Polarization tag for planar dielectric interfaces (`TE` / s-polarization vs. `TM` /
p-polarization). -/
inductive ModeTag where
  /-- Transverse electric (`s`-polarized) mode. -/
  | TE
  /-- Transverse magnetic (`p`-polarized) mode. -/
  | TM
deriving DecidableEq, Repr

/-- Effective modal admittance for polarization `mode`, refractive index `n`, and
propagation-angle cosine `cosTheta`.

For `TE`, `Y = n * cosTheta`; for `TM`, `Y = n / cosTheta`. At normal incidence
(`cosTheta = 1`), both reduce to `n`. -/
def modalAdmittance {𝕜 : Type*} [Field 𝕜] (mode : ModeTag) (n cosTheta : 𝕜) : 𝕜 :=
  match mode with
  | .TE => n * cosTheta
  | .TM => n / cosTheta

@[simp]
lemma modalAdmittance_normal_TE {𝕜 : Type*} [Field 𝕜] (n : 𝕜) :
    modalAdmittance .TE n 1 = n := by
  simp [modalAdmittance]

@[simp]
lemma modalAdmittance_normal_TM {𝕜 : Type*} [Field 𝕜] (n : 𝕜) :
    modalAdmittance .TM n 1 = n := by
  simp [modalAdmittance]

lemma modalAdmittance_pos {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (mode : ModeTag) {n cosTheta : 𝕜} (hn : 0 < n) (hcos : 0 < cosTheta) :
    0 < modalAdmittance mode n cosTheta := by
  cases mode
  · exact mul_pos hn hcos
  · exact div_pos hn hcos

/-!

## B. Scalar Fresnel interfaces

-/

/-- Scalar two-port Fresnel amplitude coefficients in outgoing-by-incoming layout:
`bL = rL * aL + tRL * aR` and `bR = tLR * aL + rR * aR`. -/
structure FresnelInterface (𝕜 : Type*) where
  /-- Reflection amplitude returning to the left medium. -/
  rL : 𝕜
  /-- Reflection amplitude returning to the right medium. -/
  rR : 𝕜
  /-- Transmission from the right port to the left outgoing port. -/
  tRL : 𝕜
  /-- Transmission from the left port to the right outgoing port. -/
  tLR : 𝕜

namespace FresnelInterface

variable {𝕜 : Type*} [Field 𝕜]

/-- Left outgoing amplitude `bL = rL * aL + tRL * aR`. -/
def outLeft (F : FresnelInterface 𝕜) (aL aR : 𝕜) : 𝕜 :=
  F.rL * aL + F.tRL * aR

/-- Right outgoing amplitude `bR = tLR * aL + rR * aR`. -/
def outRight (F : FresnelInterface 𝕜) (aL aR : 𝕜) : 𝕜 :=
  F.tLR * aL + F.rR * aR

/-- Oblique Fresnel amplitudes parameterized by left and right modal admittances `YL` and
`YR` satisfying `YL + YR ≠ 0`. -/
def obliqueAdmittance (YL YR : 𝕜) (_hsum : YL + YR ≠ 0) : FresnelInterface 𝕜 where
  rL := (YR - YL) / (YL + YR)
  rR := (YL - YR) / (YL + YR)
  tLR := 2 * YL / (YL + YR)
  tRL := 2 * YR / (YL + YR)

/-- At normal incidence each admittance is the corresponding refractive index. -/
def normalIncidence (nL nR : 𝕜) (hsum : nL + nR ≠ 0) : FresnelInterface 𝕜 :=
  obliqueAdmittance nL nR hsum

/-- Certificate that angle cosines describe propagating Snell-compatible modes
(`nL² (1 - cosL²) = nR² (1 - cosR²)`). -/
structure SnellCompatible {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (nL nR cosL cosR : 𝕜) : Prop where
  /-- Left refractive index is positive. -/
  nL_pos : 0 < nL
  /-- Right refractive index is positive. -/
  nR_pos : 0 < nR
  /-- Left propagation-angle cosine is positive. -/
  cosL_pos : 0 < cosL
  /-- Right propagation-angle cosine is positive. -/
  cosR_pos : 0 < cosR
  /-- Left propagation-angle cosine is at most one. -/
  cosL_le_one : cosL ≤ 1
  /-- Right propagation-angle cosine is at most one. -/
  cosR_le_one : cosR ≤ 1
  /-- Squared tangential wavevector matching condition. -/
  transverse_sq : nL ^ 2 * (1 - cosL ^ 2) = nR ^ 2 * (1 - cosR ^ 2)

/-- Propagating-mode oblique Fresnel interface certified by a `SnellCompatible` witness. -/
def obliqueIncidence {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (mode : ModeTag) (nL nR cosL cosR : 𝕜) (h : SnellCompatible nL nR cosL cosR) :
    FresnelInterface 𝕜 :=
  obliqueAdmittance (modalAdmittance mode nL cosL) (modalAdmittance mode nR cosR)
    (ne_of_gt (add_pos (modalAdmittance_pos mode h.nL_pos h.cosL_pos)
      (modalAdmittance_pos mode h.nR_pos h.cosR_pos)))

/-- Either polarization gives the normal-incidence interface when both cosines are one. -/
lemma obliqueIncidence_normal [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (mode : ModeTag)
    (nL nR : 𝕜) (h : SnellCompatible nL nR 1 1) :
    obliqueIncidence mode nL nR 1 1 h =
      normalIncidence nL nR (ne_of_gt (add_pos h.nL_pos h.nR_pos)) := by
  cases mode <;> simp [obliqueIncidence, normalIncidence]

/-- The outgoing amplitudes satisfy continuity of the tangential electric and magnetic
fields in the propagation-oriented basis. -/
lemma boundary_eq (YL YR : 𝕜) (hsum : YL + YR ≠ 0) (aL aR : 𝕜) :
    let F := obliqueAdmittance YL YR hsum
    aL - F.outLeft aL aR = F.outRight aL aR - aR ∧
      YL * (aL + F.outLeft aL aR) = YR * (F.outRight aL aR + aR) := by
  dsimp [outLeft, outRight, obliqueAdmittance]
  constructor <;> field_simp <;> ring

/-!

## C. Weighted power conservation and reciprocity

-/

/-- The reflection coefficients obey `rL + rR = 0` for the oblique Fresnel interface. -/
lemma rL_add_rR (YL YR : 𝕜) (hsum : YL + YR ≠ 0) :
    (obliqueAdmittance YL YR hsum).rL + (obliqueAdmittance YL YR hsum).rR = 0 := by
  simp only [obliqueAdmittance]
  field_simp [hsum]
  ring

/-- Admittance-weighted algebraic power balance:
`YL * bL ^ 2 + YR * bR ^ 2 = YL * aL ^ 2 + YR * aR ^ 2`. -/
lemma power_eq_algebraic (YL YR : 𝕜) (hsum : YL + YR ≠ 0) (aL aR : 𝕜) :
    YL * (obliqueAdmittance YL YR hsum).outLeft aL aR ^ 2 +
        YR * (obliqueAdmittance YL YR hsum).outRight aL aR ^ 2 =
      YL * aL ^ 2 + YR * aR ^ 2 := by
  simp only [outLeft, outRight, obliqueAdmittance]
  field_simp [hsum]
  ring

/-- Use real Fresnel coefficients with complex input and output amplitudes. -/
def complexify (F : FresnelInterface ℝ) : FresnelInterface ℂ where
  rL := F.rL
  rR := F.rR
  tLR := F.tLR
  tRL := F.tRL

/-- The total outgoing power equals the total incident power for complex waves
incident from both sides of a lossless interface. -/
lemma power_eq {YL YR : ℝ} (hL : 0 < YL) (hR : 0 < YR) (aL aR : ℂ) :
    let F := (obliqueAdmittance YL YR (ne_of_gt (add_pos hL hR))).complexify
    YL * Complex.normSq (F.outLeft aL aR) + YR * Complex.normSq (F.outRight aL aR) =
      YL * Complex.normSq aL + YR * Complex.normSq aR := by
  have hre := power_eq_algebraic YL YR (ne_of_gt (add_pos hL hR)) aL.re aR.re
  have him := power_eq_algebraic YL YR (ne_of_gt (add_pos hL hR)) aL.im aR.im
  unfold outLeft outRight at hre him
  simp [complexify, outLeft, outRight, Complex.normSq_apply]
  linear_combination hre + him

/-- Admittance-weighted reciprocity of the forward and backward transmission
amplitudes: `YL * tRL = YR * tLR`. -/
lemma reciprocity (YL YR : 𝕜) (hsum : YL + YR ≠ 0) :
    YL * (obliqueAdmittance YL YR hsum).tRL = YR * (obliqueAdmittance YL YR hsum).tLR := by
  simp only [obliqueAdmittance]
  field_simp [hsum]

end FresnelInterface

end Scattering
end Optics
