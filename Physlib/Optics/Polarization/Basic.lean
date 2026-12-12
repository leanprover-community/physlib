/-
Copyright (c) 2025 Zhi Kai Pong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhi Kai Pong, Tong Liu
-/
module

public import Physlib.Electromagnetism.Vacuum.HarmonicWave

/-!

# Polarization

Core types, physical-cone predicates, fixed algebraic conventions, and harmonic-wave bridges
for classical polarization optics.

## i. Overview

In this module we introduce the basic algebraic types for classical two-component
transverse polarization optics: Jones vectors (`JonesVec`), Jones matrices (`JonesMat`),
`2 × 2` complex coherency matrices (`CoherencyMatrix`), and four-component real Stokes
vectors (`Stokes`).

We fix the algebraic Stokes-to-coherency convention so that for a Stokes vector
`s = (s0, s1, s2, s3)`, the upper-right entry of the associated coherency matrix is
`(s.s2 - Complex.I * s.s3) / 2`, equivalently `s3 = -2 * (C 0 1).im`. Fixing this
sign early prevents downstream modules from silently mixing conventions. We also
connect `JonesVec` and `Stokes` directly to the monochromatic plane-wave solution
`Electromagnetism.ElectromagneticPotential.harmonicWaveX` in 3D space, showing that its
real transverse electric field is the real part of a complex Jones vector and that
quarter-period sampling recovers `Stokes.ofJones`.

## ii. Key results

- `Optics.JonesVec` : Two-component complex transverse electric-field amplitude.
- `Optics.JonesMat` : Deterministic `2 × 2` complex Jones optical element.
- `Optics.CoherencyMatrix` : `2 × 2` complex polarization coherency matrix.
- `Optics.Stokes` : Four real Stokes coordinates `(s0, s1, s2, s3)`.
- `Optics.Stokes.Physical` : Closed Stokes-cone admissibility predicate.
- `Optics.Stokes.FullyPolarized` : Nonzero boundary of the physical Stokes cone.
- `Optics.Stokes.ofJones` : Stokes vector induced by a pure Jones vector.
- `Optics.Stokes.ofJones_physical` : Physical admissibility of `Stokes.ofJones`.
- `Optics.jonesOfHarmonicWave` : Complex Jones amplitude of `harmonicWaveX`.
- `Optics.harmonicWaveX_electricField_eq_re_jones` : Real transverse field as `Re` of Jones.
- `Optics.stokes_ofQuarterPeriodSample_harmonicWaveX` : Quarter-period Stokes recovery.

## iii. Table of contents

- A. Jones and coherency types
- B. Stokes vectors and physicality
- C. Canonical Stokes states
- D. Stokes vectors from Jones vectors and time samples
- E. Connection to `Electromagnetism.ElectromagneticPotential.harmonicWaveX`

## iv. References

- Existing real-field harmonic-wave ellipse development in
  `Physlib.Electromagnetism.Vacuum.HarmonicWave`.
- M. Born and E. Wolf, *Principles of Optics*, 7th expanded ed., §10.9. [ref: born_wolf_optics]
- D. H. Goldstein, *Polarized Light*, 3rd ed., Chapters 5 and 10. [ref: goldstein_polarized_light]

-/

@[expose] public section

namespace Optics

/-!

## A. Jones and coherency types

-/

/-- A Jones vector is a two-component complex transverse electric-field amplitude. -/
abbrev JonesVec : Type := Fin 2 → ℂ

/-- A deterministic `2 × 2` complex Jones matrix representing a nondepolarizing optical element. -/
abbrev JonesMat : Type := Matrix (Fin 2) (Fin 2) ℂ

/-- A `2 × 2` complex coherency matrix describing the second-order polarization state. -/
abbrev CoherencyMatrix : Type := Matrix (Fin 2) (Fin 2) ℂ

/-!

## B. Stokes vectors and physicality

-/

/-- Four real Stokes coordinates `(s0, s1, s2, s3)`.

In the accompanying coherency convention, `s3 = -2 * (C 0 1).im`. -/
@[ext]
structure Stokes where
  /-- Total intensity `S₀`. -/
  s0 : ℝ
  /-- Horizontal/vertical linear polarization difference `S₁`. -/
  s1 : ℝ
  /-- `+45° / -45°` diagonal linear polarization difference `S₂`. -/
  s2 : ℝ
  /-- Circular polarization component `S₃`. -/
  s3 : ℝ

namespace Stokes

/-- The closed Stokes cone of physically admissible classical polarization states. -/
def Physical (s : Stokes) : Prop :=
  0 ≤ s.s0 ∧ s.s1 ^ 2 + s.s2 ^ 2 + s.s3 ^ 2 ≤ s.s0 ^ 2

/-- A nonzero Stokes state on the boundary of the physical Stokes cone. -/
def FullyPolarized (s : Stokes) : Prop :=
  0 < s.s0 ∧ s.s1 ^ 2 + s.s2 ^ 2 + s.s3 ^ 2 = s.s0 ^ 2

/-- Every fully polarized state is physically admissible. -/
lemma FullyPolarized.physical {s : Stokes} (h : s.FullyPolarized) : s.Physical :=
  ⟨h.1.le, h.2.le⟩

/-!

## C. Canonical Stokes states

-/

/-- Unit-intensity horizontal linear polarization `(1, 1, 0, 0)`. -/
def horizontal : Stokes := ⟨1, 1, 0, 0⟩

/-- Unit-intensity vertical linear polarization `(1, -1, 0, 0)`. -/
def vertical : Stokes := ⟨1, -1, 0, 0⟩

/-- Unit-intensity `+45°` diagonal linear polarization `(1, 0, 1, 0)`. -/
def diagonal : Stokes := ⟨1, 0, 1, 0⟩

/-- Unit-intensity `-45°` anti-diagonal linear polarization `(1, 0, -1, 0)`. -/
def antiDiagonal : Stokes := ⟨1, 0, -1, 0⟩

/-- Unit-intensity circular state with `s3 = +1` in the fixed algebraic convention.

Laboratory right/left handedness depends additionally on propagation, viewing, and
time-harmonic conventions. -/
def rightCircular : Stokes := ⟨1, 0, 0, 1⟩

/-- Unit-intensity circular state with `s3 = -1` in the fixed algebraic convention.

Laboratory right/left handedness depends additionally on propagation, viewing, and
time-harmonic conventions. -/
def leftCircular : Stokes := ⟨1, 0, 0, -1⟩

/-- Unit-intensity completely unpolarized state `(1, 0, 0, 0)`. -/
def unpolarized : Stokes := ⟨1, 0, 0, 0⟩

/-- The zero-intensity dark state `(0, 0, 0, 0)`. -/
def dark : Stokes := ⟨0, 0, 0, 0⟩

/-!

## D. Stokes vectors from Jones vectors and time samples

-/

/-- The Stokes vector associated with a pure Jones vector `J` under the convention
`s3 = -2 * (J 0 * star (J 1)).im`. -/
noncomputable def ofJones (J : JonesVec) : Stokes where
  s0 := Complex.normSq (J 0) + Complex.normSq (J 1)
  s1 := Complex.normSq (J 0) - Complex.normSq (J 1)
  s2 := 2 * (J 0 * star (J 1)).re
  s3 := -2 * (J 0 * star (J 1)).im

/-- For any Jones vector, the Stokes vector satisfies `s1 ^ 2 + s2 ^ 2 + s3 ^ 2 = s0 ^ 2`. -/
lemma ofJones_norm_sq (J : JonesVec) :
    (ofJones J).s1 ^ 2 + (ofJones J).s2 ^ 2 + (ofJones J).s3 ^ 2 = (ofJones J).s0 ^ 2 := by
  simp only [ofJones]
  have hnorm :
      (J 0 * star (J 1)).re ^ 2 + (J 0 * star (J 1)).im ^ 2 =
        Complex.normSq (J 0) * Complex.normSq (J 1) := by
    simp only [sq, ← Complex.normSq_apply, Complex.normSq_mul, Complex.star_def,
      Complex.normSq_conj]
  calc
    (Complex.normSq (J 0) - Complex.normSq (J 1)) ^ 2 +
        (2 * (J 0 * star (J 1)).re) ^ 2 + (-2 * (J 0 * star (J 1)).im) ^ 2
        = (Complex.normSq (J 0) - Complex.normSq (J 1)) ^ 2 +
            4 * ((J 0 * star (J 1)).re ^ 2 + (J 0 * star (J 1)).im ^ 2) := by ring
    _ = (Complex.normSq (J 0) - Complex.normSq (J 1)) ^ 2 +
            4 * (Complex.normSq (J 0) * Complex.normSq (J 1)) := by rw [hnorm]
    _ = (Complex.normSq (J 0) + Complex.normSq (J 1)) ^ 2 := by ring

/-- Every Stokes vector induced by a Jones vector lies in the physical Stokes cone. -/
lemma ofJones_physical (J : JonesVec) : (ofJones J).Physical :=
  ⟨add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _), (ofJones_norm_sq J).le⟩

/-- Every nonzero Jones vector induces a fully polarized Stokes vector. -/
lemma ofJones_fullyPolarized {J : JonesVec} (hJ : J ≠ 0) : (ofJones J).FullyPolarized := by
  refine ⟨?_, ofJones_norm_sq J⟩
  rcases lt_or_ge 0 (ofJones J).s0 with hs0 | hle
  · exact hs0
  · exfalso
    simp only [ofJones] at hle
    have h0 : Complex.normSq (J 0) = 0 := by
      linarith [Complex.normSq_nonneg (J 0), Complex.normSq_nonneg (J 1), hle]
    have h1 : Complex.normSq (J 1) = 0 := by
      linarith [Complex.normSq_nonneg (J 0), Complex.normSq_nonneg (J 1), hle]
    apply hJ
    ext i
    rcases i with ⟨_ | _ | _, hi⟩
    · exact Complex.normSq_eq_zero.mp h0
    · exact Complex.normSq_eq_zero.mp h1
    · omega

/-- Reconstruct a Stokes vector from an in-phase transverse field sample `e` and a
quarter-period-shifted sample `q` (`cos ↦ -sin`). -/
noncomputable def ofQuarterPeriodSample (e q : Fin 2 → ℝ) : Stokes where
  s0 := e 0 ^ 2 + q 0 ^ 2 + (e 1 ^ 2 + q 1 ^ 2)
  s1 := e 0 ^ 2 + q 0 ^ 2 - (e 1 ^ 2 + q 1 ^ 2)
  s2 := 2 * (e 0 * e 1 + q 0 * q 1)
  s3 := 2 * (q 0 * e 1 - e 0 * q 1)

end Stokes

/-!

## E. Connection to `Electromagnetism.ElectromagneticPotential.harmonicWaveX`

-/

/-- Complex Jones vector representing the transverse amplitudes and phases of a
monochromatic wave `harmonicWaveX` travelling in the `x`-direction in 3D space. -/
noncomputable def jonesOfHarmonicWave (E₀ φ : Fin 2 → ℝ) : JonesVec :=
  fun i => (E₀ i : ℂ) * Complex.exp ((φ i : ℂ) * Complex.I)

/-- The transverse real electric field of a 3D `harmonicWaveX` equals the real part of its
complex Jones amplitude modulated by the propagating phase factor. -/
lemma harmonicWaveX_electricField_eq_re_jones (𝓕 : Electromagnetism.FreeSpace)
    (k : ℝ) (hk : k ≠ 0) (E₀ φ : Fin 2 → ℝ) (t : Time) (x : Space 3) (i : Fin 2) :
    (Electromagnetism.ElectromagneticPotential.harmonicWaveX 𝓕 k E₀ φ).electricField
        𝓕.c t x i.succ =
      (Complex.exp (((k * 𝓕.c * t.val - k * x 0 : ℝ) : ℂ) * Complex.I) *
        jonesOfHarmonicWave E₀ φ i).re := by
  rw [Electromagnetism.ElectromagneticPotential.harmonicWaveX_electricField_succ 𝓕 k hk E₀ φ t x i]
  rw [jonesOfHarmonicWave]
  have hexp :
      Complex.exp (((k * 𝓕.c * t.val - k * x 0 : ℝ) : ℂ) * Complex.I) *
          ((E₀ i : ℂ) * Complex.exp ((φ i : ℂ) * Complex.I)) =
        (E₀ i : ℂ) * Complex.exp (((k * 𝓕.c * t.val - k * x 0 + φ i : ℝ) : ℂ) * Complex.I) := by
    calc
      Complex.exp (((k * 𝓕.c * t.val - k * x 0 : ℝ) : ℂ) * Complex.I) *
          ((E₀ i : ℂ) * Complex.exp ((φ i : ℂ) * Complex.I))
          = (E₀ i : ℂ) *
              (Complex.exp (((k * 𝓕.c * t.val - k * x 0 : ℝ) : ℂ) * Complex.I) *
                Complex.exp ((φ i : ℂ) * Complex.I)) := by ring
      _ = (E₀ i : ℂ) *
            Complex.exp (((k * 𝓕.c * t.val - k * x 0 : ℝ) : ℂ) * Complex.I +
              (φ i : ℂ) * Complex.I) := by rw [Complex.exp_add]
      _ = (E₀ i : ℂ) *
            Complex.exp (((k * 𝓕.c * t.val - k * x 0 + φ i : ℝ) : ℂ) * Complex.I) := by
          congr 2
          push_cast
          ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Sampling the transverse electric field of a 3D `harmonicWaveX` at `t` and a
quarter-period shift `(π / (2 k c)) +ᵥ t` recovers `Stokes.ofJones (jonesOfHarmonicWave E₀ φ)`. -/
lemma stokes_ofQuarterPeriodSample_harmonicWaveX (𝓕 : Electromagnetism.FreeSpace)
    (k : ℝ) (hk : k ≠ 0) (E₀ φ : Fin 2 → ℝ) (t : Time) (x : Space 3) :
    Stokes.ofQuarterPeriodSample
      (fun i : Fin 2 =>
        (Electromagnetism.ElectromagneticPotential.harmonicWaveX 𝓕 k E₀ φ).electricField
          𝓕.c t x i.succ)
      (fun i : Fin 2 =>
        (Electromagnetism.ElectromagneticPotential.harmonicWaveX 𝓕 k E₀ φ).electricField
          𝓕.c ((Real.pi / (2 * k * 𝓕.c)) +ᵥ t) x i.succ) =
      Stokes.ofJones (jonesOfHarmonicWave E₀ φ) := by
  let τ : ℝ := k * 𝓕.c * t.val - k * x 0
  have hc : (𝓕.c : ℝ) ≠ 0 := 𝓕.c.pos.ne'
  have he (i : Fin 2) :
      (Electromagnetism.ElectromagneticPotential.harmonicWaveX 𝓕 k E₀ φ).electricField
          𝓕.c t x i.succ = E₀ i * Real.cos (τ + φ i) :=
    Electromagnetism.ElectromagneticPotential.harmonicWaveX_electricField_succ 𝓕 k hk E₀ φ t x i
  have hq (i : Fin 2) :
      (Electromagnetism.ElectromagneticPotential.harmonicWaveX 𝓕 k E₀ φ).electricField
          𝓕.c ((Real.pi / (2 * k * 𝓕.c)) +ᵥ t) x i.succ =
        -E₀ i * Real.sin (τ + φ i) := by
    rw [Electromagnetism.ElectromagneticPotential.harmonicWaveX_electricField_succ 𝓕 k hk]
    have hphase :
        k * 𝓕.c * (((Real.pi / (2 * k * 𝓕.c)) +ᵥ t).val) - k * x 0 + φ i =
          (τ + φ i) + Real.pi / 2 := by
      rw [Time.vadd_val]
      dsimp only [τ]
      field_simp [hk, hc]
      ring
    rw [hphase, Real.cos_add_pi_div_two]
    ring
  have hre_prod :
      (jonesOfHarmonicWave E₀ φ 0 * star (jonesOfHarmonicWave E₀ φ 1)).re =
        E₀ 0 * E₀ 1 * (Real.cos (φ 0) * Real.cos (φ 1) + Real.sin (φ 0) * Real.sin (φ 1)) := by
    simp only [jonesOfHarmonicWave, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.star_def, map_mul, map_add, Complex.conj_ofReal,
      Complex.conj_I, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, Complex.add_im, Complex.I_re, Complex.I_im, Complex.neg_re,
      Complex.neg_im]
    ring
  have him_prod :
      (jonesOfHarmonicWave E₀ φ 0 * star (jonesOfHarmonicWave E₀ φ 1)).im =
        E₀ 0 * E₀ 1 * (Real.sin (φ 0) * Real.cos (φ 1) - Real.cos (φ 0) * Real.sin (φ 1)) := by
    simp only [jonesOfHarmonicWave, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.star_def, map_mul, map_add, Complex.conj_ofReal,
      Complex.conj_I, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, Complex.add_im, Complex.I_re, Complex.I_im, Complex.neg_re,
      Complex.neg_im]
    ring
  have hnorm0 : Complex.normSq (jonesOfHarmonicWave E₀ φ 0) = E₀ 0 ^ 2 := by
    rw [jonesOfHarmonicWave, Complex.normSq_mul, Complex.normSq_ofReal, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_add_mul_I,
      Real.cos_sq_add_sin_sq, mul_one, sq]
  have hnorm1 : Complex.normSq (jonesOfHarmonicWave E₀ φ 1) = E₀ 1 ^ 2 := by
    rw [jonesOfHarmonicWave, Complex.normSq_mul, Complex.normSq_ofReal, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_add_mul_I,
      Real.cos_sq_add_sin_sq, mul_one, sq]
  have hcos_diff :
      Real.cos (τ + φ 0) * Real.cos (τ + φ 1) + Real.sin (τ + φ 0) * Real.sin (τ + φ 1) =
        Real.cos (φ 0) * Real.cos (φ 1) + Real.sin (φ 0) * Real.sin (φ 1) := by
    rw [← Real.cos_sub, ← Real.cos_sub]
    congr 1
    ring
  have hsin_diff :
      Real.cos (τ + φ 0) * Real.sin (τ + φ 1) - Real.sin (τ + φ 0) * Real.cos (τ + φ 1) =
        Real.cos (φ 0) * Real.sin (φ 1) - Real.sin (φ 0) * Real.cos (φ 1) := by
    rw [mul_comm (Real.cos (τ + φ 0)) (Real.sin (τ + φ 1)),
      mul_comm (Real.sin (τ + φ 0)) (Real.cos (τ + φ 1)), ← Real.sin_sub]
    rw [mul_comm (Real.cos (φ 0)) (Real.sin (φ 1)),
      mul_comm (Real.sin (φ 0)) (Real.cos (φ 1)), ← Real.sin_sub]
    congr 1
    ring
  ext <;> simp only [Stokes.ofQuarterPeriodSample, Stokes.ofJones, he, hq, hre_prod, him_prod,
    hnorm0, hnorm1]
  · calc
      (E₀ 0 * Real.cos (τ + φ 0)) ^ 2 + (-E₀ 0 * Real.sin (τ + φ 0)) ^ 2 +
          ((E₀ 1 * Real.cos (τ + φ 1)) ^ 2 + (-E₀ 1 * Real.sin (τ + φ 1)) ^ 2)
          = E₀ 0 ^ 2 * (Real.cos (τ + φ 0) ^ 2 + Real.sin (τ + φ 0) ^ 2) +
              E₀ 1 ^ 2 * (Real.cos (τ + φ 1) ^ 2 + Real.sin (τ + φ 1) ^ 2) := by ring
      _ = E₀ 0 ^ 2 + E₀ 1 ^ 2 := by
          rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq]; ring
  · calc
      (E₀ 0 * Real.cos (τ + φ 0)) ^ 2 + (-E₀ 0 * Real.sin (τ + φ 0)) ^ 2 -
          ((E₀ 1 * Real.cos (τ + φ 1)) ^ 2 + (-E₀ 1 * Real.sin (τ + φ 1)) ^ 2)
          = E₀ 0 ^ 2 * (Real.cos (τ + φ 0) ^ 2 + Real.sin (τ + φ 0) ^ 2) -
              E₀ 1 ^ 2 * (Real.cos (τ + φ 1) ^ 2 + Real.sin (τ + φ 1) ^ 2) := by ring
      _ = E₀ 0 ^ 2 - E₀ 1 ^ 2 := by
          rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq]; ring
  · calc
      2 * (E₀ 0 * Real.cos (τ + φ 0) * (E₀ 1 * Real.cos (τ + φ 1)) +
          -E₀ 0 * Real.sin (τ + φ 0) * (-E₀ 1 * Real.sin (τ + φ 1)))
          = 2 * (E₀ 0 * E₀ 1) * (Real.cos (τ + φ 0) * Real.cos (τ + φ 1) +
              Real.sin (τ + φ 0) * Real.sin (τ + φ 1)) := by ring
      _ = 2 * (E₀ 0 * E₀ 1 *
            (Real.cos (φ 0) * Real.cos (φ 1) + Real.sin (φ 0) * Real.sin (φ 1))) := by
          rw [hcos_diff]; ring
  · calc
      2 * (-E₀ 0 * Real.sin (τ + φ 0) * (E₀ 1 * Real.cos (τ + φ 1)) -
          E₀ 0 * Real.cos (τ + φ 0) * (-E₀ 1 * Real.sin (τ + φ 1)))
          = 2 * (E₀ 0 * E₀ 1) * (Real.cos (τ + φ 0) * Real.sin (τ + φ 1) -
              Real.sin (τ + φ 0) * Real.cos (τ + φ 1)) := by ring
      _ = -2 * (E₀ 0 * E₀ 1 *
            (Real.sin (φ 0) * Real.cos (φ 1) - Real.cos (φ 0) * Real.sin (φ 1))) := by
          rw [hsin_diff]; ring

end Optics
