/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte
-/
module

public import Physlib.QuantumMechanics.Hamiltonian.Basic

/-!

# Unitary equivalence of Hamiltonians

## i. Overview

Two Hilbert spaces with Hamiltonians describe the same physical system if there is a unitary
bijection between them which sends one Hamiltonian to the other under conjugation. The Hilbert
spaces need not be equal, as in the addition of spins where `ℂ² × ℂ²` and `ℂ × ℂ³`
describe the same system.

## ii. Key results

- `HamiltonianQuantumEquiv` : a unitary bijection intertwining two Hamiltonians.

## iii. Table of contents

- A. Definition
- B. Reflexivity, symmetry and transitivity

## iv. References

* None.

-/

@[expose] public section
noncomputable section

namespace QuantumMechanics

open LinearPMap

variable? {HS₁ HS₂ HS₃ : Type*} [QuantumHilbertSpace HS₁] [QuantumHilbertSpace HS₂]
    [QuantumHilbertSpace HS₃] =>
  {HS₁ HS₂ HS₃ : Type*}
  [NormedAddCommGroup HS₁] [InnerProductSpace ℂ HS₁] [CompleteSpace HS₁]
  [NormedAddCommGroup HS₂] [InnerProductSpace ℂ HS₂] [CompleteSpace HS₂]
  [NormedAddCommGroup HS₃] [InnerProductSpace ℂ HS₃] [CompleteSpace HS₃]

/-!

## A. Definition

-/

/-- A linear isometry equivalence `e : HS₁ ≃ₗᵢ[ℂ] HS₂` between Hilbert spaces with Hamiltonians
`H₁` and `H₂` satisfying `e ∘ H₁ ∘ e.symm = H₂`. -/
structure HamiltonianQuantumEquiv (H₁ : Hamiltonian HS₁) (H₂ : Hamiltonian HS₂) where
  /-- The unitary bijection between the Hilbert spaces. -/
  toLinearIsometryEquiv : HS₁ ≃ₗᵢ[ℂ] HS₂
  /-- The bijection maps the domain of the first Hamiltonian onto that of the second. -/
  map_domain : H₁.op.domain.map toLinearIsometryEquiv.toLinearMap = H₂.op.domain
  /-- The bijection intertwines the Hamiltonians. -/
  map_hamiltonian : ∀ ψ : H₁.op.domain,
    toLinearIsometryEquiv (H₁.op ψ) = H₂.op ⟨toLinearIsometryEquiv ψ, by simp [← map_domain]⟩

namespace HamiltonianQuantumEquiv

/-!

## B. Reflexivity, symmetry and transitivity

-/

variable {H₁ : Hamiltonian HS₁} {H₂ : Hamiltonian HS₂} {H₃ : Hamiltonian HS₃}

/-- The identity is a `HamiltonianQuantumEquiv`. -/
def refl (H : Hamiltonian HS₁) : HamiltonianQuantumEquiv H H where
  toLinearIsometryEquiv := LinearIsometryEquiv.refl _ _
  map_domain := by ext; simp [LinearIsometryEquiv.refl]
  map_hamiltonian := by simp

/-- The inverse of a `HamiltonianQuantumEquiv`. -/
def symm (E : HamiltonianQuantumEquiv H₁ H₂) : HamiltonianQuantumEquiv H₂ H₁ where
  toLinearIsometryEquiv := E.toLinearIsometryEquiv.symm
  map_domain := by ext; simp [← E.map_domain]
  map_hamiltonian := fun ψ₂ ↦ by
    apply E.toLinearIsometryEquiv.symm_apply_eq.mpr
    simp [E.map_hamiltonian ⟨E.toLinearIsometryEquiv.symm ψ₂, by simpa [← E.map_domain] using ψ₂.2⟩]

/-- The composition of two `HamiltonianQuantumEquiv`s. -/
def trans (E₁ : HamiltonianQuantumEquiv H₁ H₂) (E₂ : HamiltonianQuantumEquiv H₂ H₃) :
    HamiltonianQuantumEquiv H₁ H₃ where
  toLinearIsometryEquiv := E₁.toLinearIsometryEquiv.trans E₂.toLinearIsometryEquiv
  map_domain := by ext; simp [← E₁.map_domain, ← E₂.map_domain]
  map_hamiltonian := by simp_all [E₁.map_hamiltonian, E₂.map_hamiltonian]

end HamiltonianQuantumEquiv

end QuantumMechanics
