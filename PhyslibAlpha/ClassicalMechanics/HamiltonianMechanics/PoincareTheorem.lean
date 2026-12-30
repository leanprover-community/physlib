/-
Copyright (c) 2026 Marcello Sega. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Sega
-/
module

public import PhyslibAlpha.ClassicalMechanics.HamiltonianMechanics.HamiltonianVectorField
public import PhyslibAlpha.ClassicalMechanics.HamiltonianMechanics.FlowVariationalEquation
public import PhyslibAlpha.ClassicalMechanics.HamiltonianMechanics.SymplecticVariationalEquation

/-!
# Poincaré's theorem

## i. Overview

The spatial Jacobian of a jointly twice continuously differentiable Hamiltonian
flow satisfies the Hamiltonian variational equation. Symmetry of the Hessian
implies that the Jacobian is symplectic throughout a connected open time domain
containing the time of the identity initial map. The Hamiltonian may depend on time.

## ii. Key results

- `symplectic_spatial_jacobian_of_hamiltonian_flow` : Poincaré's theorem in
  finite-dimensional canonical coordinates.

## iii. Table of contents

- A. Symplecticity of Hamiltonian flows

## iv. References

* E. Hairer, C. Lubich and G. Wanner, Geometric Numerical Integration:
  Structure-Preserving Algorithms for Ordinary Differential Equations,
  2nd ed., Springer (2006), Chapter VI, Section 2, Theorem 2.4. [ref: hairer_geometric]
-/

@[expose] public section

open Matrix Module MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace ClassicalMechanics

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

/-!
## A. Symplecticity of Hamiltonian flows
-/

/-- Poincaré's theorem: a jointly C² Hamiltonian flow has a symplectic spatial Jacobian on a
connected open time domain containing the time of the identity initial map. -/
theorem symplectic_spatial_jacobian_of_hamiltonian_flow
    (b : Basis (ι ⊕ ι) ℝ E) {H : ℝ → E → ℝ} {F : ℝ × E → E}
    {s : Set ℝ} (hs : IsOpen s) (hconn : IsPreconnected s)
    (hH : ∀ u ∈ s, ContDiff ℝ 2 (H u)) (hF : ContDiff ℝ 2 F)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hinit : ∀ z, F (t₀, z) = z)
    (hFlow : ∀ u ∈ s, ∀ z,
      HasDerivAt (fun v => F (v, z)) (hamiltonianVectorField b (H u) (F (u, z))) u)
    {t : ℝ} (ht : t ∈ s) (z : E) :
    LinearMap.toMatrix b b (fderiv ℝ (fun w => F (t, w)) z).toLinearMap ∈
      Matrix.symplecticGroup ι ℝ := by
  let M := fun u => LinearMap.toMatrix b b (fderiv ℝ (fun w => F (u, w)) z).toLinearMap
  let S := fun u => hamiltonianHessian b (H u) (F (u, z))
  have hinitM : M t₀ = 1 := by
    have hid : (fun w => F (t₀, w)) = id := funext hinit
    change LinearMap.toMatrix b b (fderiv ℝ (fun w => F (t₀, w)) z).toLinearMap = 1
    rw [hid, fderiv_id]
    exact LinearMap.toMatrix_one b
  have hM : ∀ u ∈ s, HasDerivAt M (J ι ℝ * S u * M u) u := by
    intro u hu
    have hd := hasDerivAt_spatial_jacobian b hF u z (hFlow u hu)
      (hasFDerivAt_hamiltonianVectorField b (hH u hu) (F (u, z))).differentiableAt
    rw [toMatrix_fderiv_hamiltonianVectorField b (hH u hu)] at hd
    exact hd
  have hS : ∀ u ∈ s, (S u)ᵀ = S u :=
    fun u hu => transpose_hamiltonianHessian b (hH u hu) (F (u, z))
  exact symplectic_of_hamiltonian_variational_equation hs hconn ht₀ hinitM hM hS ht

end ClassicalMechanics
