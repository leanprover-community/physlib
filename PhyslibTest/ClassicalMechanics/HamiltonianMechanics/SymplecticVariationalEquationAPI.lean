/-
Copyright (c) 2026 Marcello Sega. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Sega
-/

import PhyslibAlpha.ClassicalMechanics.HamiltonianMechanics.SymplecticVariationalEquation

/-!
# API regression tests for the symplectic variational equation

Check three results:

* A matrix of the form `J * S`, with `S` symmetric, satisfies
  the infinitesimal symplecticity condition.
* The solution of the matrix variational equation preserves
  symplecticity when its generator satisfies the infinitesimal
  symplecticity condition and its initial value is the identity.
* The same preservation property holds for a Hamiltonian
  generator of the form `J * S`, with `S` symmetric.
-/

open Matrix
open scoped Matrix.Norms.Frobenius

namespace ClassicalMechanics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

example
    (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (hS : Sᵀ = S) :
    (J ι ℝ * S)ᵀ * J ι ℝ + J ι ℝ * (J ι ℝ * S) = 0 := by
  exact transpose_J_mul_add_J_mul_eq_zero S hS

example
    {M A : ℝ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hconn : IsPreconnected s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hinit : M t₀ = 1)
    (hM : ∀ t ∈ s, HasDerivAt M (A t * M t) t)
    (hA : ∀ t ∈ s, (A t)ᵀ * J ι ℝ + J ι ℝ * A t = 0)
    {t : ℝ} (ht : t ∈ s) :
    M t ∈ Matrix.symplecticGroup ι ℝ := by
  exact symplectic_of_hasDerivAt_mul hs hconn ht₀ hinit hM hA ht

example
    {M S : ℝ → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    {s : Set ℝ} (hs : IsOpen s) (hconn : IsPreconnected s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hinit : M t₀ = 1)
    (hM : ∀ t ∈ s, HasDerivAt M (J ι ℝ * S t * M t) t)
    (hS : ∀ t ∈ s, (S t)ᵀ = S t)
    {t : ℝ} (ht : t ∈ s) :
    M t ∈ Matrix.symplecticGroup ι ℝ := by
  exact symplectic_of_hamiltonian_variational_equation
    hs hconn ht₀ hinit hM hS ht

end ClassicalMechanics
