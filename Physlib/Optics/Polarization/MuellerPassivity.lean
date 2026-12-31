/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Optics.Polarization.Mueller
public import Mathlib.Analysis.Matrix.Order

/-!

# Mueller passivity on the full Stokes cone

The first Mueller row determines the intensity bound for every physical Stokes input.

## i. Overview

Passivity compares incident and outgoing intensities in a common normalization.
A Gram factorization writes a partially polarized input as an incoherent sum of
two Jones fields. The intensity bound on the entire cone can also be checked
directly from the first row of the Mueller matrix. Neither characterization assumes
a Jones realization of the optical system.

## ii. Key results

- `Optics.MuellerMatrix.isPassive_iff_fields` reduces the test to Jones inputs.
- `Optics.MuellerMatrix.gain_bound_iff` characterizes every uniform intensity bound.
- `Optics.MuellerMatrix.isPassive_iff_peakGain` is the first-row passivity test.

## iii. Table of contents

- A. Physical inputs and passivity
- B. The first row of the Mueller matrix

## iv. References

The coordinate and sign conventions follow `Physlib.Optics.Polarization.Mueller`.

-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

noncomputable section

namespace Optics
namespace MuellerMatrix

/-!

## A. Physical inputs and passivity

-/

/-- Columns of a square root supply two fields, either of which may vanish. -/
lemma two_fields (s : StokesVector) :
    ∃ u v : JonesVector, s = u.toStokes + v.toStokes := by
  obtain ⟨B, hB⟩ :=
    CStarAlgebra.nonneg_iff_eq_mul_star_self.mp s.toCoherencyMatrix.posSemidef.nonneg
  let v : Fin 2 → JonesVector := fun k => ⟨WithLp.toLp 2 (fun i => B i k)⟩
  have hc : s.toCoherencyMatrix = (v 0).toCoherencyMatrix + (v 1).toCoherencyMatrix := by
    apply CoherencyMatrix.ext
    rw [hB, CoherencyMatrix.mat_add]
    ext i j
    simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_two,
      Matrix.vecMulVec_apply, v]
  refine ⟨v 0, v 1, ?_⟩
  have hs := congrArg CoherencyMatrix.toStokes hc
  rw [CoherencyMatrix.toStokes_toCoherencyMatrix, CoherencyMatrix.toStokes_add] at hs
  exact hs

/-- No amplification on the entire physical cone. -/
def IsPassive (M : MuellerMatrix) : Prop := ∀ s : StokesVector, (M • s).s0 ≤ s.s0

lemma isPassive_iff_fields (M : MuellerMatrix) :
    IsPassive M ↔ ∀ v : JonesVector, (M • v.toStokes).s0 ≤ v.toStokes.s0 := by
  refine ⟨fun h v => h v.toStokes, fun h s => ?_⟩
  obtain ⟨u, v, rfl⟩ := two_fields s
  rw [MuellerMatrix.smul_add, StokesVector.add_s0, StokesVector.add_s0]
  exact add_le_add (h u) (h v)

/-!

## B. The first row of the Mueller matrix

-/

/-- Largest transmitted intensity at unit incident intensity. -/
def peakGain (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  A 0 0 + Real.sqrt (A 0 1 ^ 2 + A 0 2 ^ 2 + A 0 3 ^ 2)

private lemma first_row (M : MuellerMatrix) (s : StokesVector) :
    (M • s).s0 = M.mat 0 0 * s.s0 + M.mat 0 1 * s.s1 +
      M.mat 0 2 * s.s2 + M.mat 0 3 * s.s3 := by
  change (M.mat *ᵥ s.toVec) 0 = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- For a zero polarization row use an unpolarized input, otherwise align with the row. -/
lemma gain_bound_iff (M : MuellerMatrix) (g : ℝ) :
    (∀ s : StokesVector, (M • s).s0 ≤ g * s.s0) ↔ peakGain M.mat ≤ g := by
  let r := Real.sqrt (M.mat 0 1 ^ 2 + M.mat 0 2 ^ 2 + M.mat 0 3 ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hsq : r ^ 2 = M.mat 0 1 ^ 2 + M.mat 0 2 ^ 2 + M.mat 0 3 ^ 2 :=
    Real.sq_sqrt (by positivity)
  let u : StokesVector := ⟨r, M.mat 0 1, M.mat 0 2, M.mat 0 3, hr, hsq.ge⟩
  change _ ↔ M.mat 0 0 + r ≤ g
  constructor
  · intro h
    rcases hr.eq_or_lt with h0 | hp
    · have h' := h StokesVector.unpolarized
      rw [first_row] at h'
      simpa [← h0, StokesVector.unpolarized] using h'
    · have h' := h u
      rw [first_row] at h'
      dsimp only [u] at h'
      apply le_of_mul_le_mul_right _ hp
      nlinarith only [h', hsq]
  · intro h s
    have hd := u.dot_le_mul_s0 s
    dsimp only [u] at hd
    rw [first_row]
    linarith only [hd, mul_le_mul_of_nonneg_right h s.s0_nonneg]

/-- The largest intensity gain is at most one exactly for passive systems. -/
lemma isPassive_iff_peakGain (M : MuellerMatrix) : IsPassive M ↔ peakGain M.mat ≤ 1 := by
  simpa [IsPassive] using gain_bound_iff M 1

end MuellerMatrix
end Optics

end
