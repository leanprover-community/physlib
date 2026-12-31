/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Optics.Polarization.Mueller

/-!

# Reconstructing a Mueller matrix from ideal analyzer intensities

Four physical probes and six analyzer settings determine a Mueller matrix.

## i. Overview

The six measurements use horizontal, vertical, diagonal, anti-diagonal, right and left
circular analyzers, in that order. Each setting receives an identical input. In this
frame the right-circular state has positive third polarization coordinate.

Four unit-intensity probes span the Stokes coordinate space. The reconstruction is
defined for arbitrary real data, so consistency can be tested before assuming that
an observation describes a physical Stokes state or a cone-preserving Mueller map.

## ii. Key results

- `Optics.Polarimetry.analyzer_intensity` derives the six intensity formulas.
- `Optics.Polarimetry.rebuild_scan` reconstructs an arbitrary Mueller matrix.
- `Optics.Polarimetry.scan_eq_iff` checks all observations, including the redundant ones.

## iii. Table of contents

- A. Analyzer intensities
- B. Decoding and pair sums
- C. Four-probe reconstruction

## iv. References

The coordinate and sign conventions follow `Physlib.Optics.Polarization.Mueller`.

-/

@[expose] public section

open scoped Matrix

noncomputable section

namespace Optics
namespace Polarimetry

/-!

## A. Analyzer intensities

-/

/-- Ideal analyzer intensities in the Physlib Stokes convention. -/
def readings (s : StokesVector) : Fin 6 → ℝ :=
  ![(s.s0 + s.s1) / 2, (s.s0 - s.s1) / 2, (s.s0 + s.s2) / 2,
    (s.s0 - s.s2) / 2, (s.s0 + s.s3) / 2, (s.s0 - s.s3) / 2]

/-- Six Jones projectors. Their order fixes the signs of the reconstructed coordinates. -/
def analyzer : Fin 6 → JonesMatrix :=
  ![⟨!![1, 0; 0, 0]⟩, ⟨!![0, 0; 0, 1]⟩,
    ⟨!![1/2, 1/2; 1/2, 1/2]⟩, ⟨!![1/2, -1/2; -1/2, 1/2]⟩,
    ⟨!![1/2, -Complex.I/2; Complex.I/2, 1/2]⟩,
    ⟨!![1/2, Complex.I/2; -Complex.I/2, 1/2]⟩]

/-- All six formulas follow from propagation of a general coherency matrix. -/
lemma analyzer_intensity (s : StokesVector) (i : Fin 6) :
    ((analyzer i).toMueller • s).s0 = readings s i := by
  rw [JonesMatrix.toMueller_smul]
  fin_cases i <;> norm_num [analyzer, readings, JonesMatrix.actStokes, map_ofNat,
    JonesMatrix.actCoherencyMatrix, CoherencyMatrix.toStokes, StokesVector.toCoherencyMatrix,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

lemma readings_nonneg (s : StokesVector) (i : Fin 6) : 0 ≤ readings s i := by
  rw [← analyzer_intensity]
  exact StokesVector.s0_nonneg _

/-!

## B. Decoding and pair sums

-/

/-- H + V supplies intensity and pair differences give the polarization coordinates. -/
def decode (r : Fin 6 → ℝ) : Fin 4 → ℝ :=
  ![r 0 + r 1, r 0 - r 1, r 2 - r 3, r 4 - r 5]

/-- The ideal analyzer readings recover the original Stokes coordinates. -/
lemma decode_readings (s : StokesVector) : decode (readings s) = s.toVec := by
  funext i
  fin_cases i <;> simp [decode, readings] <;> ring

/-- The two redundant pair sums must agree with the horizontal and vertical sum. -/
def Balanced (r : Fin 6 → ℝ) : Prop :=
  r 2 + r 3 = r 0 + r 1 ∧ r 4 + r 5 = r 0 + r 1

lemma balanced_readings (s : StokesVector) : Balanced (readings s) := by
  constructor <;> simp [readings] <;> ring

lemma readings_eq {r : Fin 6 → ℝ} (s : StokesVector) (hb : Balanced r)
    (hd : decode r = s.toVec) : readings s = r := by
  obtain ⟨h₂, h₃⟩ := hb
  have h₀ := congrFun hd 0
  have h₁ := congrFun hd 1
  have h₂' := congrFun hd 2
  have h₃' := congrFun hd 3
  simp [decode] at h₀ h₁ h₂' h₃'
  funext i
  fin_cases i <;> simp [readings] <;> linarith

/-!

## C. Four-probe reconstruction

-/

/-- Four physical inputs spanning the ambient coordinate space. -/
def probe : Fin 4 → StokesVector :=
  ![StokesVector.unpolarized, StokesVector.horizontal, StokesVector.diagonal,
    StokesVector.rightCircular]

/-- A row records all six analyzer settings for one probe. -/
abbrev Data := Fin 4 → Fin 6 → ℝ

/-- Six analyzer readings for each of the four incident states. -/
def scan (M : MuellerMatrix) : Data := fun k => readings (M • probe k)

/-- Subtract the unpolarized response from each polarized response to recover columns. -/
def rebuild (d : Data) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if j = 0 then decode (d 0) i else decode (d j) i - decode (d 0) i

/-- Four physical probes determine all sixteen entries of the Mueller matrix. -/
lemma rebuild_scan (M : MuellerMatrix) : rebuild (scan M) = M.mat := by
  ext i j
  simp only [rebuild, Matrix.of_apply, scan, decode_readings, MuellerMatrix.toVec_smul]
  fin_cases j <;> simp [probe, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    StokesVector.unpolarized, StokesVector.horizontal, StokesVector.diagonal,
    StokesVector.rightCircular]

/-- No two distinct Mueller matrices have the same scan. -/
lemma scan_injective : Function.Injective scan := by
  intro M N h
  apply MuellerMatrix.ext
  rw [← rebuild_scan M, ← rebuild_scan N, h]

lemma rebuild_probe (d : Data) (k : Fin 4) :
    rebuild d *ᵥ (probe k).toVec = decode (d k) := by
  funext i
  fin_cases k <;> simp [probe, Matrix.mulVec, dotProduct, Fin.sum_univ_four, rebuild,
    StokesVector.unpolarized, StokesVector.horizontal, StokesVector.diagonal,
    StokesVector.rightCircular]

/-- Exact compatibility includes both redundant channels of each probe. -/
lemma scan_eq_iff (M : MuellerMatrix) (d : Data) :
    scan M = d ↔ (∀ k, Balanced (d k)) ∧ rebuild d = M.mat := by
  constructor
  · rintro rfl
    exact ⟨fun _ => balanced_readings _, rebuild_scan M⟩
  · rintro ⟨hb, hm⟩
    funext k
    apply readings_eq _ (hb k)
    rw [MuellerMatrix.toVec_smul, ← hm, rebuild_probe]

end Polarimetry
end Optics

end
