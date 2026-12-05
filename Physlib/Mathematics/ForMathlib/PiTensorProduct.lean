/-
Copyright (c) 2026 Andrea Pari. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrea Pari
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!

# Matrices of maps of tensor products

The matrix of a map of the tensor product of a family of modules, one linear map per factor.

## i. Overview

A tensor with several indices lies in the tensor product `⨂[R] i, M i` of a family of modules
`M i`. Take a tensor `T^μν` with components in the basis `e_μ ⊗ e_ν`, and linear maps `f₁` and `f₂`
with matrices `(f₁)^μ_σ` and `(f₂)^ν_τ`. The map `PiTensorProduct.map ![f₁, f₂]` applies `f₁` at
the first index and `f₂` at the second, `T^μν ↦ (f₁)^μ_σ (f₂)^ν_τ T^στ`. Its matrix has the entry
`(f₁)^μ_σ (f₂)^ν_τ` at row `(μ, ν)` and column `(σ, τ)`. Mathlib has this for two factors,
`TensorProduct.toMatrix_map`.

## ii. Key results

- `PiTensorProduct.toMatrix_map_apply` : the entries of the matrix of `PiTensorProduct.map f` in the
  product bases are products of the entries of the matrices of the `f i`.

## iii. Table of contents

- A. Matrices in the product basis

## iv. References

None.

-/

@[expose] public section

open TensorProduct PiTensorProduct

variable {ι R : Type*} {M N : ι → Type*}

/-!

## A. Matrices in the product basis

-/

variable [CommSemiring R] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] [Fintype ι] [DecidableEq ι]
  {κ κ' : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Finite (κ' i)]
  (b : Π i, Module.Basis (κ i) R (M i)) (b' : Π i, Module.Basis (κ' i) R (N i))
  (f : Π i, M i →ₗ[R] N i)

/-- The entry of the matrix of `PiTensorProduct.map f` at `(φ, ψ)` is the product of the entries
of the matrices of the `f i` at `(φ i, ψ i)`. -/
lemma PiTensorProduct.toMatrix_map_apply (φ : Π i, κ' i) (ψ : Π i, κ i) :
    LinearMap.toMatrix (Basis.piTensorProduct b) (Basis.piTensorProduct b')
      (PiTensorProduct.map f) φ ψ = ∏ i, LinearMap.toMatrix (b i) (b' i) (f i) (φ i) (ψ i) := by
  simp [LinearMap.toMatrix_apply]
