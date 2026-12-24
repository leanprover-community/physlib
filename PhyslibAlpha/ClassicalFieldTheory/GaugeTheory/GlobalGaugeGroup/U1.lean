/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import PhyslibAlpha.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.LieAlgebra.Basic
public import PhyslibAlpha.Mathematics.ForMathlib.DataStructures.Matrix.Scalar
public import Physlib.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.U1
public import Physlib.Mathematics.ForMathlib.DataStructures.Matrix.LieTrace
/-!
# The phases and the Lie algebra of U(1)

The elements of the global gauge group `U(1)` as phases, and its imaginary generators.

## i. Overview

An invertible `1 × 1` complex matrix lies in the global gauge group `U(1)` exactly when its
entry has modulus one.

Its generators are the anti-hermitian `1 × 1` matrices, the imaginary numbers `i θ`, whose
exponentials `e^{i t θ}` are phases. The hermitian generator of physics is the real charge
`θ`.

## ii. Key results

- `GlobalGaugeGroup.mem_U1_iff` : an invertible `1 × 1` matrix lies in `U(1)` exactly when
  its entry has modulus one.
- `GlobalGaugeGroup.mem_lieAlgebra_U1` : anti-hermitian `1 × 1` matrices are generators of
  `U(1)`.
- `GlobalGaugeGroup.exists_eq_I_smul_scalar_of_mem_lieAlgebra_U1` : generators of `U(1)` are
  imaginary scalars.

## iii. Table of contents

- A. Elements as phases
- B. The Lie algebra of U(1)

## iv. References

* None.

-/

@[expose] public section

open Matrix

namespace GlobalGaugeGroup

/-!

## A. Elements as phases

-/

/-- An invertible `1 × 1` matrix lies in `U(1)` exactly when its entry is a phase, of
  modulus one. -/
lemma mem_U1_iff {g : GeneralLinearGroup (Fin 1) ℂ} :
    g ∈ U1.toSubgroup ↔ ‖(g : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖ = 1 := by
  rw [mem_U1_iff_mem_unitaryGroup, mem_unitaryGroup_iff']
  have h : star (g : Matrix (Fin 1) (Fin 1) ℂ) * g = 1 ↔
      starRingEnd ℂ ((g : Matrix (Fin 1) (Fin 1) ℂ) 0 0) * (g : Matrix (Fin 1) (Fin 1) ℂ) 0 0
        = 1 := by
    refine ⟨fun h => by simpa [Matrix.mul_apply] using congrFun (congrFun h 0) 0,
      fun h => Matrix.ext fun i j => ?_⟩
    fin_cases i
    fin_cases j
    simpa [Matrix.mul_apply] using h
  rw [h, Complex.conj_mul']
  norm_cast
  exact pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero

/-!

## B. The Lie algebra of U(1)

-/

/-- An anti-hermitian `1 × 1` matrix is a generator of `U(1)`. Its exponential is unitary,
  with conjugate transpose the exponential of `−X`. -/
lemma mem_lieAlgebra_U1 {X : Matrix (Fin 1) (Fin 1) ℂ} (hX : star X = -X) :
    X ∈ U1.lieAlgebra := by
  intro t
  have hY : star (t • X) = -(t • X) := by rw [star_smul, hX, star_trivial, smul_neg]
  have hu : NormedSpace.exp (t • X) * star (NormedSpace.exp (t • X)) = 1 := by
    rw [star_eq_conjTranspose, ← Matrix.exp_conjTranspose, ← star_eq_conjTranspose, hY,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • X)).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  exact ⟨⟨(isUnit_exp (t • X)).unit, mem_U1_iff_mem_unitaryGroup.2
    (mem_unitaryGroup_iff.2 hu)⟩, rfl⟩

/-- A generator of `U(1)` is an imaginary scalar `i a` with `a` real. The entry of `exp (X)` is
  `exp (x)` and has modulus one, so `x` has vanishing real part. -/
lemma exists_eq_I_smul_scalar_of_mem_lieAlgebra_U1 {X : Matrix (Fin 1) (Fin 1) ℂ}
    (hX : X ∈ U1.lieAlgebra) : ∃ a : ℝ, X = Complex.I • scalar (Fin 1) (a : ℂ) := by
  obtain ⟨g, hg⟩ := hX 1
  have hn := mem_U1_iff.mp g.2
  have hdet : (NormedSpace.exp ((1 : ℝ) • X)).det = NormedSpace.exp X.trace := by
    rw [Matrix.det_exp, trace_smul]; simp
  have hdet' : (g.1 : Matrix (Fin 1) (Fin 1) ℂ).det = (g.1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by
    simp
  have hre : (X 0 0).re = 0 := by
    rw [← hdet', show (g.1 : Matrix (Fin 1) (Fin 1) ℂ) = _ from hg, hdet,
      ← Complex.exp_eq_exp_ℂ] at hn
    simpa [Complex.norm_exp, Matrix.trace] using hn
  refine ⟨(X 0 0).im, ?_⟩
  rw [eq_scalar_fin_one X]
  ext i j
  fin_cases i; fin_cases j
  simp [Complex.ext_iff, hre]

end GlobalGaugeGroup
