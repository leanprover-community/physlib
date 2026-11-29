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

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The compressed evolution acts on the measured subspace and vanishes on its complement. -/
def effectiveEvolution (P a : A) (t : ℝ) : A := NormedSpace.exp ((t : ℂ) • compress P a) * P

/-- The Schrödinger generator of a Hamiltonian `H` with reduced Planck constant `hbar`. -/
def schrodingerGenerator (H : A) (hbar : ℝ) : A := (-Complex.I / (hbar : ℂ)) • H

omit [CompleteSpace A] in
private lemma commute_exp_compress (P a : A) (hP : IsIdempotentElem P) (t : ℝ) :
    Commute P (NormedSpace.exp ((t : ℂ) • compress P a)) := by
  have h : Commute P (compress P a) := (hP.mul_compress a).trans (hP.compress_mul a).symm
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  exact (h.smul_right (t : ℂ)).exp_right

omit [CompleteSpace A] in
lemma effectiveEvolution_projection_left (P a : A) (hP : IsIdempotentElem P) (t : ℝ) :
    P * effectiveEvolution P a t = effectiveEvolution P a t := by
  simp only [effectiveEvolution]
  rw [← mul_assoc, (commute_exp_compress P a hP t).eq, mul_assoc, hP.eq]

omit [CompleteSpace A] in
@[simp] lemma effectiveEvolution_zero (P a : A) : effectiveEvolution P a 0 = P := by
  simp [effectiveEvolution]

lemma effectiveEvolution_add (P a : A) (hP : IsIdempotentElem P) (s t : ℝ) :
    effectiveEvolution P a (s + t) = effectiveEvolution P a s * effectiveEvolution P a t := by
  rw [effectiveEvolution, effectiveEvolution]

  have hc : Commute ((s : ℂ) • compress P a) ((t : ℂ) • compress P a) :=
    ((Commute.refl (compress P a)).smul_left _).smul_right _
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [Complex.ofReal_add, add_smul, NormedSpace.exp_add_of_commute hc,
    mul_assoc, mul_assoc, effectiveEvolution_projection_left P a hP t]
  rfl

end

/-!
## B. Adjoint and differential equation
-/

section

variable {A : Type*} [CStarAlgebra A]

lemma compress_star_eq_neg (P a : A) (hP : IsSelfAdjoint P) (ha : star a = -a) :
    star (compress P a) = -compress P a := by
  rw [hP.star_compress, ha]
  simp only [compress_apply, mul_neg, neg_mul]

lemma schrodingerGenerator_star (H : A) (hH : IsSelfAdjoint H) (hbar : ℝ) :
    star (schrodingerGenerator H hbar) = -schrodingerGenerator H hbar := by
  simp [schrodingerGenerator, star_smul, hH.star_eq, neg_smul, neg_div]

private lemma star_exp_smul (a : A) (ha : star a = -a) (t : ℝ) :
    star (NormedSpace.exp ((t : ℂ) • a)) = NormedSpace.exp (((-t : ℝ) : ℂ) • a) := by
  simp [NormedSpace.star_exp, star_smul, ha, smul_neg, neg_smul]

lemma compress_schrodingerGenerator (P H : A) (hbar : ℝ) :
    compress P (schrodingerGenerator H hbar) = schrodingerGenerator (compress P H) hbar := by
  simp [compress_apply, schrodingerGenerator]

private lemma hasDerivAt_exp_complex_smul (a : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • a))
      (a * NormedSpace.exp ((t : ℂ) • a)) t := by
  exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) a t

lemma hasDerivAt_effectiveEvolution (P a : A) (t : ℝ) :
    HasDerivAt (effectiveEvolution P a) (compress P a * effectiveEvolution P a t) t := by
  let rightMul := (ContinuousLinearMap.mul ℂ A).flip P
  have h := ((rightMul.restrictScalars ℝ).hasFDerivAt).comp t
    (hasDerivAt_exp_complex_smul (compress P a) t).hasFDerivAt
  simpa [effectiveEvolution, rightMul, Function.comp_def, mul_assoc] using! h.hasDerivAt

/-- The projected evolution satisfies the Schrödinger equation for the compressed Hamiltonian. -/
lemma hasDerivAt_effectiveEvolution_schrodinger (P H : A) (hbar : ℝ) (t : ℝ) :
    HasDerivAt (effectiveEvolution P (schrodingerGenerator H hbar))
      ((-Complex.I / (hbar : ℂ)) •
        (compress P H * effectiveEvolution P (schrodingerGenerator H hbar) t)) t := by
  have h := hasDerivAt_effectiveEvolution P (schrodingerGenerator H hbar) t
  rw [compress_schrodingerGenerator] at h
  simpa only [schrodingerGenerator, smul_mul_assoc] using h

lemma star_effectiveEvolution (P a : A) (hP : IsStarProjection P)
    (ha : star a = -a) (t : ℝ) :
    star (effectiveEvolution P a t) = effectiveEvolution P a (-t) := by
  simp only [effectiveEvolution]
  rw [star_mul, hP.isSelfAdjoint.star_eq,
    star_exp_smul _ (compress_star_eq_neg P a hP.isSelfAdjoint ha) t]
  exact (commute_exp_compress P a hP.isIdempotentElem (-t)).eq

lemma effectiveEvolution_star_mul (P a : A) (hP : IsStarProjection P)
    (ha : star a = -a) (t : ℝ) :
    star (effectiveEvolution P a t) * effectiveEvolution P a t = P := by
  rw [star_effectiveEvolution P a hP ha t, ← effectiveEvolution_add P a hP.isIdempotentElem]
  simp

lemma effectiveEvolution_mul_star (P a : A) (hP : IsStarProjection P)
    (ha : star a = -a) (t : ℝ) :
    effectiveEvolution P a t * star (effectiveEvolution P a t) = P := by
  rw [star_effectiveEvolution P a hP ha t, ← effectiveEvolution_add P a hP.isIdempotentElem]
  simp

end

/-!
## C. Relation to unitary one-parameter groups
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Rescaling the compressed self-adjoint Hamiltonian by the reciprocal Planck constant
preserves self-adjointness. -/
lemma scaledCompression_selfAdjoint {P H : E →L[ℂ] E}
    (hP : IsStarProjection P) (hH : IsSelfAdjoint H) (hbar : ℝ) :
    IsSelfAdjoint ((hbar : ℂ)⁻¹ • compress P H) := by
  have hc := hP.isSelfAdjoint.isSelfAdjoint_compress hH
  show star ((hbar : ℂ)⁻¹ • compress P H) = (hbar : ℂ)⁻¹ • compress P H
  simp [star_smul, hc.star_eq]

/-- The projected evolution is the unitary group of the compressed Hamiltonian, composed
with the projection onto the measured subspace. This applies to bounded operators on a
complete Hilbert space. -/
lemma effectiveEvolution_eq_unitaryGroup (P H : E →L[ℂ] E)
    (hP : IsStarProjection P) (hH : IsSelfAdjoint H) (hbar t : ℝ) :
    effectiveEvolution P (schrodingerGenerator H hbar) t =
      UnitaryOneParameterGroup.ofSelfAdjoint
        (scaledCompression_selfAdjoint hP hH hbar) t * P := by
  rw [UnitaryOneParameterGroup.ofSelfAdjoint_apply]
  apply congrArg (fun a => NormedSpace.exp a * P)
  simp only [schrodingerGenerator, compress_apply, mul_smul_comm,
    smul_mul_assoc, smul_smul]
  congr 1
  ring

end QuantumZenoDynamics
