/-
Copyright (c) 2026 Chengyuan AI Lab. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Qianli Ma
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Physlib.Mathematics.ForMathlib.OneParameterSubgroups.Unitary
public import Physlib.Mathematics.Projection.Compress

/-!
# Effective quantum Zeno dynamics
Effective dynamics on the range of a fixed orthogonal projection.

## i. Overview

For a fixed orthogonal projection `P` and a self-adjoint Hamiltonian `H`, the effective
Hamiltonian is `Projection.compress P H`. Its exponential evolution on the measured subspace
extends to the ambient space by acting as zero on the orthogonal complement.

## ii. Key results

- `effectiveEvolution_add` gives the composition law for the projected evolution.
- `effectiveEvolution_eq_unitaryGroup` relates the evolution to unitary one-parameter groups.
- `effectiveEvolution_star_mul` gives unitarity on the measured subspace.
- `hasDerivAt_effectiveEvolution_schrodinger` gives the compressed Schrödinger equation.

## iii. Table of contents

- A. Projected exponential evolution
- B. Adjoint and differential equation
- C. Relation to unitary one-parameter groups

## iv. References

* Burgarth et al., *Quantum Zeno Dynamics from General Quantum Operations*,
  Quantum 4, 289 (2020). Section 2(i) and Corollary 2 give background on Zeno dynamics
  under frequent projective measurements. [ref: Burgarth2020quantumzenodynamics]
-/

@[expose] public section

noncomputable section
namespace QuantumZenoDynamics

open Projection

/-!
## A. Projected exponential evolution
-/

section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The compressed evolution acts on the measured subspace and vanishes on its complement. -/
def effectiveEvolution (P a : A) (t : ℝ) : A := NormedSpace.exp ((t : ℂ) • compress P a) * P

/-- An idempotent commutes with the exponential of a compression by that idempotent. -/
lemma commute_exp_compress {P : A} (hP : IsIdempotentElem P) (a : A) (t : ℝ) :
    Commute P (NormedSpace.exp ((t : ℂ) • compress P a)) := by
  have h : Commute P (compress P a) := (hP.mul_compress a).trans (hP.compress_mul a).symm
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  exact (h.smul_right (t : ℂ)).exp_right

lemma effectiveEvolution_projection_left {P : A} (hP : IsIdempotentElem P) (a : A) (t : ℝ) :
    P * effectiveEvolution P a t = effectiveEvolution P a t := by
  simp only [effectiveEvolution]
  rw [← mul_assoc, (commute_exp_compress hP a t).eq, mul_assoc, hP.eq]

@[simp] lemma effectiveEvolution_zero (P a : A) : effectiveEvolution P a 0 = P := by
  simp [effectiveEvolution]

/-- Negating the generator reverses time. -/
@[simp] lemma effectiveEvolution_neg (P a : A) (t : ℝ) :
    effectiveEvolution P (-a) t = effectiveEvolution P a (-t) := by
  simp [effectiveEvolution, compress_apply, neg_smul]

variable [CompleteSpace A]

lemma effectiveEvolution_add {P : A} (hP : IsIdempotentElem P) (a : A) (s t : ℝ) :
    effectiveEvolution P a (s + t) = effectiveEvolution P a s * effectiveEvolution P a t := by
  have hc : Commute ((s : ℂ) • compress P a) ((t : ℂ) • compress P a) :=
    ((Commute.refl (compress P a)).smul_left _).smul_right _
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [effectiveEvolution, effectiveEvolution, Complex.ofReal_add, add_smul,
    NormedSpace.exp_add_of_commute hc, mul_assoc, mul_assoc,
    effectiveEvolution_projection_left hP a t]
  simp only [effectiveEvolution]

end

/-!
## B. Adjoint and differential equation
-/

section

variable {A : Type*} [CStarAlgebra A]

/-- Taking the adjoint replaces the generator by its adjoint. -/
@[simp] lemma star_effectiveEvolution {P : A} (hP : IsStarProjection P) (a : A) (t : ℝ) :
    star (effectiveEvolution P a t) = effectiveEvolution P (star a) t := by
  simp only [effectiveEvolution, star_mul, hP.isSelfAdjoint.star_eq, NormedSpace.star_exp,
    star_smul, hP.isSelfAdjoint.star_compress]
  simpa using (commute_exp_compress hP.isIdempotentElem (star a) t).eq

lemma hasDerivAt_effectiveEvolution (P a : A) (t : ℝ) :
    HasDerivAt (effectiveEvolution P a) (compress P a * effectiveEvolution P a t) t := by
  let rightMul := (ContinuousLinearMap.mul ℂ A).flip P
  have h := ((rightMul.restrictScalars ℝ).hasFDerivAt).comp t
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (compress P a) t).hasFDerivAt
  simpa [effectiveEvolution, rightMul, Function.comp_def, mul_assoc] using! h.hasDerivAt

/-- The projected Schrödinger equation, with real scale `r` on the Hamiltonian. -/
lemma hasDerivAt_effectiveEvolution_schrodinger (P H : A) (r t : ℝ) :
    HasDerivAt (effectiveEvolution P ((-(r : ℂ) * Complex.I) • H))
      ((-(r : ℂ) * Complex.I) •
        (compress P H * effectiveEvolution P ((-(r : ℂ) * Complex.I) • H) t)) t := by
  simpa only [compress_apply, mul_smul_comm, smul_mul_assoc] using
    hasDerivAt_effectiveEvolution P ((-(r : ℂ) * Complex.I) • H) t

lemma star_effectiveEvolution_of_skewAdjoint {P : A} (hP : IsStarProjection P) (a : A)
    (ha : star a = -a) (t : ℝ) :
    star (effectiveEvolution P a t) = effectiveEvolution P a (-t) := by
  simp [hP, ha]

lemma effectiveEvolution_star_mul {P : A} (hP : IsStarProjection P) (a : A)
    (ha : star a = -a) (t : ℝ) :
    star (effectiveEvolution P a t) * effectiveEvolution P a t = P := by
  rw [star_effectiveEvolution_of_skewAdjoint hP a ha, ← effectiveEvolution_add hP.isIdempotentElem]
  simp

lemma effectiveEvolution_mul_star {P : A} (hP : IsStarProjection P) (a : A)
    (ha : star a = -a) (t : ℝ) :
    effectiveEvolution P a t * star (effectiveEvolution P a t) = P := by
  rw [star_effectiveEvolution_of_skewAdjoint hP a ha, ← effectiveEvolution_add hP.isIdempotentElem]
  simp

end

/-!
## C. Relation to unitary one-parameter groups
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Real multiples of a compressed self-adjoint Hamiltonian are self-adjoint. -/
lemma scaledCompression_selfAdjoint {P H : E →L[ℂ] E}
    (hP : IsStarProjection P) (hH : IsSelfAdjoint H) (r : ℝ) :
    IsSelfAdjoint ((r : ℂ) • compress P H) := by
  have hc := hP.isSelfAdjoint.isSelfAdjoint_compress hH
  show star ((r : ℂ) • compress P H) = (r : ℂ) • compress P H
  simp [star_smul, hc.star_eq]

/-- The projected evolution is the unitary group of the compressed Hamiltonian, composed
with the projection onto the measured subspace. This applies to bounded operators on a
complete Hilbert space. -/
lemma effectiveEvolution_eq_unitaryGroup {P H : E →L[ℂ] E}
    (hP : IsStarProjection P) (hH : IsSelfAdjoint H) (r t : ℝ) :
    effectiveEvolution P ((-(r : ℂ) * Complex.I) • H) t =
      UnitaryOneParameterGroup.ofSelfAdjoint
        (scaledCompression_selfAdjoint hP hH r) t * P := by
  rw [UnitaryOneParameterGroup.ofSelfAdjoint_apply]
  apply congrArg (fun a => NormedSpace.exp a * P)
  simp only [compress_apply, mul_smul_comm,
    smul_mul_assoc, smul_smul]
  congr 1
  ring

end QuantumZenoDynamics
