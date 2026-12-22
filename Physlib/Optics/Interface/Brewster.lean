/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Optics.Interface.Jones
public import Physlib.Optics.Polarization.Mueller

/-!

# Polarization by Reflection at Brewster Incidence

## i. Overview

At a lossless planar interface with complementary incidence and refraction angles, the
reflected p amplitude vanishes. In the reflected (s, p) basis, the surviving s intensity
determines the entire Stokes vector. This includes partially polarized incident light.

## ii. Key results

- `Optics.Interface.SnellGeometry.reflectedStokes_of_brewster` computes all four components.
- `Optics.Interface.SnellGeometry.fullyPolarized_of_brewster_iff` distinguishes a pure
  reflected beam from a dark output for unpolarized input.

## iii. Table of contents

- A. Stokes parameters at Brewster incidence

## iv. References

- M. Born and E. Wolf, *Principles of Optics*, 7th expanded ed., §1.5. [ref: born_wolf_optics]

-/

@[expose] public section

namespace Optics.Interface.SnellGeometry

variable {I : PlanarDielectricInterface} (g : SnellGeometry I)

/-!

## A. Stokes parameters at Brewster incidence

-/

/-- Only the incident s intensity contributes. The result also covers a dark reflection. -/
lemma reflectedStokes_of_brewster (hbrew : g.θ₁ + g.θ₂ = Real.pi / 2) (s : StokesVector) :
    (g.reflectionJonesMatrix.toMueller • s).toVec =
      let a := g.reflectance .s * ((s.s0 + s.s1) / 2)
      ![a, a, 0, 0] := by
  rw [JonesMatrix.toMueller_smul]
  funext i
  fin_cases i <;>
    simp [StokesVector.toVec, JonesMatrix.actStokes, CoherencyMatrix.toStokes,
      JonesMatrix.actCoherency, reflectionJonesMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      g.reflectionCoeff_p_eq_zero_of_brewster hbrew,
      StokesVector.toCoherency, reflectance] <;> ring

/-- At Brewster incidence any reflected light of positive intensity is fully s-polarized. -/
lemma fullyPolarized_reflected_iff (hbrew : g.θ₁ + g.θ₂ = Real.pi / 2) (s : StokesVector) :
    (g.reflectionJonesMatrix.toMueller • s).IsFullyPolarized ↔
      0 < g.reflectance .s * ((s.s0 + s.s1) / 2) := by
  let r := g.reflectionJonesMatrix.toMueller • s
  have h := g.reflectedStokes_of_brewster hbrew s
  have h₀ : r.s0 = g.reflectance .s * ((s.s0 + s.s1) / 2) := congrFun h 0
  have h₁ : r.s1 = r.s0 := (congrFun h 1).trans h₀.symm
  have h₂ : r.s2 = 0 := congrFun h 2
  have h₃ : r.s3 = 0 := congrFun h 3
  rw [← h₀]
  change r.IsFullyPolarized ↔ 0 < r.s0
  exact ⟨fun hr => hr.s0_pos, fun hr => ⟨hr, by simp [h₁, h₂, h₃]⟩⟩

/-- Unpolarized incident light gives a fully polarized reflection precisely when the incident
intensity and the s reflectance are both positive. In particular, matched media give no beam. -/
lemma fullyPolarized_of_brewster_iff (hbrew : g.θ₁ + g.θ₂ = Real.pi / 2)
    (s : StokesVector) (hs : s.IsUnpolarized) :
    (g.reflectionJonesMatrix.toMueller • s).IsFullyPolarized ↔
      0 < s.s0 ∧ g.reflectionCoeff .s ≠ 0 := by
  rw [g.fullyPolarized_reflected_iff hbrew, hs.s1_eq_zero, add_zero, reflectance]
  constructor
  · intro h
    constructor
    · by_contra! hn
      exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (div_nonpos_of_nonpos_of_nonneg hn (by norm_num)))
    · intro hz
      simp [hz] at h
  · rintro ⟨hi, hr⟩
    exact mul_pos (sq_pos_iff.mpr hr) (half_pos hi)

end Optics.Interface.SnellGeometry
