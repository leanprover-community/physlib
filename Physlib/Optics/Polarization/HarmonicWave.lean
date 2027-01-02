/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Electromagnetism.Vacuum.HarmonicWave
public import Physlib.Optics.Polarization.Stokes
public import Physlib.Optics.Polarization.Jones

/-!

# Polarization of Vacuum Harmonic Waves

Bridge connecting monochromatic vacuum harmonic waves in `Physlib.Electromagnetism`
(`Electromagnetism.ElectromagneticPotential.harmonicWaveX`) to the polarization formalism
(`Optics.JonesVector` and `Optics.StokesVector`).

## i. Overview

For a two-component transverse harmonic wave travelling along the `x`-direction with real
amplitudes `E₀ : Fin 2 → ℝ` and phases `φ : Fin 2 → ℝ`, we define its complex Jones vector
`harmonicWaveXJones` and its bundled Stokes vector `harmonicWaveXStokes`. We prove that the real
part of the complex harmonic representation reproduces the physical electric field of
`harmonicWaveX`, that the Jones intensity equals `harmonicWaveXStokes.s0`, and that a common phase
shift acts as a global phase leaving the Stokes vector invariant.

## ii. Key results

- `Optics.harmonicWaveXJones` : Complex `JonesVector` associated with `harmonicWaveX` (`d = 2`).
- `Optics.harmonicWaveXJones_electricField_eq` : Real part recovers `harmonicWaveX.electricField`.
- `Optics.harmonicWaveXJones_intensity` : Intensity equals `E₀ 0 ^ 2 + E₀ 1 ^ 2`.
- `Optics.harmonicWaveXJones_phaseShift` : Common phase shift multiplies by a global phase factor.
- `Optics.harmonicWaveXStokes` : Bundled `StokesVector` of the monochromatic harmonic wave.
- `Optics.isFullyPolarized_harmonicWaveXStokes` : Nonzero harmonic waves are fully polarized.
- `Optics.harmonicWaveXStokes_circular_of_pi_div_two` : Equal amplitudes with `π / 2` phase shift
  produce circular polarization.

## iii. Table of contents

- A. Jones vector representation of `harmonicWaveX`
- B. Stokes vector of `harmonicWaveX`

## iv. References

- M. Born and E. Wolf, *Principles of Optics*, 7th expanded ed., §1.4 & §10.9.
  [ref: born_wolf_optics]
- D. H. Goldstein, *Polarized Light*, 3rd ed., Chapters 4–5. [ref: goldstein_polarized_light]

-/

@[expose] public section

namespace Optics

open Electromagnetism ElectromagneticPotential

/-!

## A. Jones vector representation of `harmonicWaveX`

-/

/-- The complex `JonesVector` representing a monochromatic two-component transverse harmonic wave
with real amplitudes `E₀` and phases `φ`. -/
noncomputable def harmonicWaveXJones (E₀ φ : Fin 2 → ℝ) : JonesVector :=
  ⟨WithLp.toLp 2 (fun i => (E₀ i : ℂ) * Complex.exp (Complex.I * φ i))⟩

@[simp]
lemma harmonicWaveXJones_val_apply (E₀ φ : Fin 2 → ℝ) (i : Fin 2) :
    (harmonicWaveXJones E₀ φ).val i = (E₀ i : ℂ) * Complex.exp (Complex.I * φ i) := rfl

/-- The real part of `harmonicWaveXJones` multiplied by the propagating carrier phase reproduces
the transverse electric field components of `harmonicWaveX`. -/
lemma harmonicWaveXJones_electricField_eq (𝓕 : FreeSpace) (k : ℝ) (hk : k ≠ 0)
    (E₀ φ : Fin 2 → ℝ) (t : Time) (x : Space 3) (i : Fin 2) :
    ((harmonicWaveXJones E₀ φ).val i *
        Complex.exp (Complex.I * ((k * 𝓕.c * t.val - k * x 0 : ℝ) : ℂ))).re =
      (harmonicWaveX 𝓕 k E₀ φ).electricField 𝓕.c t x i.succ := by
  rw [harmonicWaveX_electricField_succ 𝓕 k hk E₀ φ t x i, harmonicWaveXJones_val_apply]
  have hphase :
      Complex.I * (φ i : ℂ) + Complex.I * ((k * 𝓕.c * t.val - k * x 0 : ℝ) : ℂ) =
        ((k * 𝓕.c * t.val - k * x 0 + φ i : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [mul_assoc, ← Complex.exp_add, hphase, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]

/-- The intensity of `harmonicWaveXJones` equals `E₀ 0 ^ 2 + E₀ 1 ^ 2`. -/
lemma harmonicWaveXJones_intensity (E₀ φ : Fin 2 → ℝ) :
    (harmonicWaveXJones E₀ φ).intensity = E₀ 0 ^ 2 + E₀ 1 ^ 2 := by
  rw [JonesVector.intensity, JonesVector.norm_eq_val, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp only [harmonicWaveXJones_val_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]

/-- Shifting both component phases by a common real offset multiplies `harmonicWaveXJones` by a
global unit-norm phase factor. -/
lemma harmonicWaveXJones_phaseShift (E₀ φ : Fin 2 → ℝ) (θ : ℝ) :
    harmonicWaveXJones E₀ (fun i => φ i + θ) =
      Complex.exp (Complex.I * θ) • harmonicWaveXJones E₀ φ := by
  apply JonesVector.ext
  ext i
  simp only [harmonicWaveXJones_val_apply, JonesVector.val_smul, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

/-!

## B. Stokes vector of `harmonicWaveX`

-/

/-- Pythagorean identity equating the polarized intensity squared to `s0 ^ 2` for a
monochromatic harmonic wave. -/
lemma harmonicWaveX_stokes_identity (E₀ φ : Fin 2 → ℝ) :
    (E₀ 0 ^ 2 - E₀ 1 ^ 2) ^ 2 +
      (2 * E₀ 0 * E₀ 1 * Real.cos (φ 1 - φ 0)) ^ 2 +
      (2 * E₀ 0 * E₀ 1 * Real.sin (φ 1 - φ 0)) ^ 2 =
      (E₀ 0 ^ 2 + E₀ 1 ^ 2) ^ 2 := by
  have htrig := Real.sin_sq_add_cos_sq (φ 1 - φ 0)
  calc
    (E₀ 0 ^ 2 - E₀ 1 ^ 2) ^ 2 +
        (2 * E₀ 0 * E₀ 1 * Real.cos (φ 1 - φ 0)) ^ 2 +
        (2 * E₀ 0 * E₀ 1 * Real.sin (φ 1 - φ 0)) ^ 2
        = (E₀ 0 ^ 2 - E₀ 1 ^ 2) ^ 2 +
            (2 * E₀ 0 * E₀ 1) ^ 2 *
              (Real.sin (φ 1 - φ 0) ^ 2 + Real.cos (φ 1 - φ 0) ^ 2) := by
          ring
    _ = (E₀ 0 ^ 2 + E₀ 1 ^ 2) ^ 2 := by
          rw [htrig]
          ring

/-- The bundled `StokesVector` corresponding to a monochromatic two-component harmonic wave with
real amplitudes `E₀` and phases `φ`. -/
noncomputable def harmonicWaveXStokes (E₀ φ : Fin 2 → ℝ) : StokesVector where
  s0 := E₀ 0 ^ 2 + E₀ 1 ^ 2
  s1 := E₀ 0 ^ 2 - E₀ 1 ^ 2
  s2 := 2 * E₀ 0 * E₀ 1 * Real.cos (φ 1 - φ 0)
  s3 := 2 * E₀ 0 * E₀ 1 * Real.sin (φ 1 - φ 0)
  s0_nonneg := by positivity
  stokes_ineq := le_of_eq (harmonicWaveX_stokes_identity E₀ φ)

@[simp]
lemma harmonicWaveXStokes_s0 (E₀ φ : Fin 2 → ℝ) :
    (harmonicWaveXStokes E₀ φ).s0 = E₀ 0 ^ 2 + E₀ 1 ^ 2 := rfl

@[simp]
lemma harmonicWaveXStokes_s1 (E₀ φ : Fin 2 → ℝ) :
    (harmonicWaveXStokes E₀ φ).s1 = E₀ 0 ^ 2 - E₀ 1 ^ 2 := rfl

@[simp]
lemma harmonicWaveXStokes_s2 (E₀ φ : Fin 2 → ℝ) :
    (harmonicWaveXStokes E₀ φ).s2 = 2 * E₀ 0 * E₀ 1 * Real.cos (φ 1 - φ 0) := rfl

@[simp]
lemma harmonicWaveXStokes_s3 (E₀ φ : Fin 2 → ℝ) :
    (harmonicWaveXStokes E₀ φ).s3 = 2 * E₀ 0 * E₀ 1 * Real.sin (φ 1 - φ 0) := rfl

/-- The total intensity component `s0` equals the intensity of `harmonicWaveXJones`. -/
lemma harmonicWaveXStokes_s0_eq_intensity (E₀ φ : Fin 2 → ℝ) :
    (harmonicWaveXStokes E₀ φ).s0 = (harmonicWaveXJones E₀ φ).intensity := by
  rw [harmonicWaveXStokes_s0, harmonicWaveXJones_intensity]

/-- Shifting both component phases by a common real offset leaves `harmonicWaveXStokes`
unchanged. -/
lemma harmonicWaveXStokes_phaseShift (E₀ φ : Fin 2 → ℝ) (θ : ℝ) :
    harmonicWaveXStokes E₀ (fun i => φ i + θ) = harmonicWaveXStokes E₀ φ := by
  ext <;> simp [harmonicWaveXStokes]

/-- The Stokes parameters of a monochromatic harmonic wave satisfy the exact pure-state equality. -/
lemma harmonicWaveXStokes_stokes_eq (E₀ φ : Fin 2 → ℝ) :
    (harmonicWaveXStokes E₀ φ).s1 ^ 2 + (harmonicWaveXStokes E₀ φ).s2 ^ 2 +
      (harmonicWaveXStokes E₀ φ).s3 ^ 2 = (harmonicWaveXStokes E₀ φ).s0 ^ 2 :=
  harmonicWaveX_stokes_identity E₀ φ

/-- Any monochromatic harmonic wave with at least one nonzero transverse amplitude is fully
polarized. -/
lemma isFullyPolarized_harmonicWaveXStokes {E₀ φ : Fin 2 → ℝ}
    (h : E₀ 0 ≠ 0 ∨ E₀ 1 ≠ 0) : (harmonicWaveXStokes E₀ φ).IsFullyPolarized where
  s0_pos := by
    rw [harmonicWaveXStokes_s0]
    rcases h with h0 | h1 <;> positivity
  stokes_eq := harmonicWaveXStokes_stokes_eq E₀ φ

/-- A harmonic wave has vanishing circular component `s3` if and only if an amplitude vanishes or
the relative phase satisfies `sin (φ 1 - φ 0) = 0` (linear polarization). -/
lemma harmonicWaveXStokes_s3_eq_zero_iff (E₀ φ : Fin 2 → ℝ) :
    (harmonicWaveXStokes E₀ φ).s3 = 0 ↔
      E₀ 0 = 0 ∨ E₀ 1 = 0 ∨ Real.sin (φ 1 - φ 0) = 0 := by
  simp [harmonicWaveXStokes, mul_eq_zero, or_assoc]

/-- Equal transverse amplitudes with a phase difference of `π / 2` yield a purely circular Stokes
vector with `s3 = s0`. -/
lemma harmonicWaveXStokes_circular_of_pi_div_two {E₀ φ : Fin 2 → ℝ}
    (hamp : E₀ 1 = E₀ 0) (hφ : φ 1 - φ 0 = Real.pi / 2) :
    (harmonicWaveXStokes E₀ φ).s1 = 0 ∧
      (harmonicWaveXStokes E₀ φ).s2 = 0 ∧
      (harmonicWaveXStokes E₀ φ).s3 = (harmonicWaveXStokes E₀ φ).s0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [harmonicWaveXStokes, hamp, hφ]; ring

end Optics
