/-
Copyright (c) 2026 Marcello Sega. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Sega
-/
module

public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Symplecticity of the Hamiltonian variational equation

Symplecticity of solutions of a linear matrix differential equation.

## i. Overview

The variational equation associated with Hamilton's equations has
the form $\dot{M}(t) = J S(t) M(t)$, where $J$ is the canonical
symplectic matrix and $S(t)$ is a symmetric matrix.

The symmetry of $S(t)$ implies that $M(t)^\mathsf{T} J M(t)$
is constant in time. If $M(t_0) = I$, then $M(t)$ is symplectic.

This is the matrix argument underlying the proof of Poincaré's
theorem in Hairer, Lubich and Wanner [ref: hairer_geometric].

## ii. Key results

* `symplectic_of_hasDerivAt_mul`: symplecticity of a matrix curve with an
  infinitesimally symplectic generator and identity initial condition.
* `symplectic_of_hamiltonian_variational_equation`: symplecticity
  of the solution of the Hamiltonian variational equation with
  identity initial condition.

## iii. Table of contents

- A. Symplecticity of matrix curves

## iv. References

* Mathlib: `Mathlib.LinearAlgebra.SymplecticGroup`,
  `Mathlib.Analysis.Matrix.Normed`.
* E. Hairer, C. Lubich and G. Wanner, Geometric Numerical Integration:
  Structure-Preserving Algorithms for Ordinary Differential Equations,
  2nd ed., Springer (2006), Chapter VI, Section 2, Theorem 2.4. [ref: hairer_geometric]
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace ClassicalMechanics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-!
## A. Symplecticity of matrix curves
-/

/-- Transposition commutes with differentiation of a matrix curve. -/
private lemma hasDerivAt_matrix_transpose {M : ℝ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    {M' : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) :
    HasDerivAt (fun u => (M u)ᵀ) M'ᵀ t := by
  let T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ →L[ℝ] Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
    (Matrix.transposeLinearEquiv (ι ⊕ ι) (ι ⊕ ι) ℝ ℝ).toLinearMap.mkContinuous 1
      (fun X => by
        change ‖Xᵀ‖ ≤ 1 * ‖X‖
        rw [Matrix.frobenius_norm_transpose, one_mul])
  change HasDerivAt (T ∘ M) (T M') t
  exact T.hasFDerivAt.comp_hasDerivAt t hM

/-- The matrix `J * S` is infinitesimally symplectic when `S` is symmetric. -/
lemma transpose_J_mul_add_J_mul_eq_zero
    (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (hS : Sᵀ = S) :
    (J ι ℝ * S)ᵀ * J ι ℝ + J ι ℝ * (J ι ℝ * S) = 0 := by
  calc
    _ = -(S * (J ι ℝ * J ι ℝ)) + (J ι ℝ * J ι ℝ) * S := by
      rw [Matrix.transpose_mul, hS, Matrix.J_transpose]
      simp only [mul_neg, neg_mul, mul_assoc]
    _ = 0 := by simp [Matrix.J_squared]

/-- A matrix curve solving a linear equation with infinitesimally symplectic generator
and identity initial condition is symplectic throughout a connected open time domain. -/
lemma symplectic_of_hasDerivAt_mul
    {M A : ℝ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hconn : IsPreconnected s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hinit : M t₀ = 1)
    (hM : ∀ t ∈ s, HasDerivAt M (A t * M t) t)
    (hA : ∀ t ∈ s, (A t)ᵀ * J ι ℝ + J ι ℝ * A t = 0)
    {t : ℝ} (ht : t ∈ s) :
    M t ∈ Matrix.symplecticGroup ι ℝ := by
  have hz : ∀ u ∈ s, HasDerivAt (fun v => (M v)ᵀ * J ι ℝ * M v) 0 u := by
    intro u hu
    have hMu := hM u hu
    have htr := hasDerivAt_matrix_transpose hMu
    have hd := (htr.mul_const (J ι ℝ)).mul hMu
    have hzero :
        (A u * M u)ᵀ * J ι ℝ * M u + (M u)ᵀ * J ι ℝ * (A u * M u) = 0 := by
      calc
        _ = (M u)ᵀ * ((A u)ᵀ * J ι ℝ + J ι ℝ * A u) * M u := by
          simp only [Matrix.transpose_mul, mul_add, add_mul, mul_assoc]
        _ = 0 := by rw [hA u hu, mul_zero, zero_mul]
    exact hd.congr_deriv hzero
  have hconst : (M t)ᵀ * J ι ℝ * M t = (M t₀)ᵀ * J ι ℝ * M t₀ :=
    hs.is_const_of_deriv_eq_zero hconn
      (fun u hu => (hz u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hz u hu).deriv) ht ht₀
  apply SymplecticGroup.mem_iff'.2
  simpa only [hinit, Matrix.transpose_one, one_mul, mul_one] using hconst

/-- Solutions of the Hamiltonian variational equation `M' = J * S * M` with
symmetric `S` and identity initial condition are symplectic. -/
lemma symplectic_of_hamiltonian_variational_equation
    {M S : ℝ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hconn : IsPreconnected s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hinit : M t₀ = 1)
    (hM : ∀ t ∈ s, HasDerivAt M (J ι ℝ * S t * M t) t)
    (hS : ∀ t ∈ s, (S t)ᵀ = S t)
    {t : ℝ} (ht : t ∈ s) :
    M t ∈ Matrix.symplecticGroup ι ℝ :=
  symplectic_of_hasDerivAt_mul (A := fun u => J ι ℝ * S u) hs hconn ht₀ hinit hM
    (fun u hu => transpose_J_mul_add_J_mul_eq_zero (S u) (hS u hu)) ht

end ClassicalMechanics
