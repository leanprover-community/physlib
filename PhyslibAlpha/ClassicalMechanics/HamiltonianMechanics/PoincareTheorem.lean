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

For a Hamiltonian system with $n$ degrees of freedom, the canonical
symplectic form

$$
\omega = \sum_{i=1}^{n} dq_i \wedge dp_i
$$

associates an oriented symplectic area with two infinitesimal phase-space
perturbations $u$ and $v$:

$$
\omega(u,v) = \sum_{i=1}^{n}
(u_{q_i}v_{p_i} - u_{p_i}v_{q_i}).
$$

Poincaré's theorem states that the symplectic form is preserved under
Hamiltonian evolution:

$$
\omega(Mu,Mv) = \omega(u,v),
$$

where $M$ is the spatial Jacobian of the Hamiltonian flow. In the
momentum-first convention $(p,q)$, this is expressed in matrix notation as

$$
M^{\mathsf T}JM = J, \qquad
J = \begin{pmatrix} 0 & -I_n \\ I_n & 0 \end{pmatrix},
$$

where $I_n$ is the $n$-dimensional identity matrix.

The proof follows the variational approach described by Hairer, Lubich
and Wanner. Differentiating Hamilton's equations with respect to the
initial state yields the variational equation

$$
\dot M = J D^2 H\, M.
$$

The symmetry of the Hamiltonian Hessian $D^2 H$ implies that

$$
\frac{d}{dt}(M^{\mathsf T}JM) = 0.
$$

Since the initial flow map is the identity, its spatial Jacobian is
the identity matrix, and the symplectic condition follows.

An alternative approach to Liouville's theorem uses the vanishing
divergence of the Hamiltonian vector field and Jacobi's formula for
the derivative of the determinant. The variational approach establishes
the stronger result of symplecticity, from which preservation of
phase-space volume follows.

For systems with multiple degrees of freedom, symplecticity imposes
constraints beyond volume preservation. This distinction is particularly
relevant to geometric numerical integration, where symplectic integrators
preserve the canonical geometric structure of Hamiltonian dynamics.

The formalisation applies to jointly twice continuously differentiable
flows of possibly time-dependent Hamiltonians in finite-dimensional
canonical coordinates.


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
