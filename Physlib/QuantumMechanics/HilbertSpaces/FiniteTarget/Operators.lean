/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte, Mehardeep Singh
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.Basic
public import Physlib.QuantumMechanics.HilbertSpaces.FiniteTarget.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!

# Matrices as operators on a finite target Hilbert space

## i. Overview

A square matrix indexed by `d` acts on `𝓗[d]` through the standard basis. `toOperator` packages
this as a star algebra equivalence between `Matrix d d ℂ` and the bounded operators `𝓑(𝓗[d])`, so
that products, adjoints and unitaries of matrices correspond to those of operators. Identities
between operators can then be proved by computing with matrices, and general results such as
`IsSelfAdjoint.map` and `Unitary.map_mem` transfer self-adjointness and unitarity.

`cstarToOperator` lifts this identification to the C⋆-algebra `CStarMatrix d d ℂ` of square
matrices with the operator norm. We also record that the canonical block matrix of standard
matrix units `(i, j) ↦ toOperator (Matrix.single i j 1)` is positive in `CStarMatrix d d 𝓑(𝓗[d])`.

## ii. Key results

- `FiniteHilbertSpace.toOperator` : square matrices as operators on `𝓗[d]`.
- `FiniteHilbertSpace.cstarToOperator` : C⋆-matrices as operators on `𝓗[d]`.
- `FiniteHilbertSpace.cstarMatrix_toOperator_single_nonneg` : positivity of the canonical block
  matrix of standard matrix units on `𝓗[d]`.

## iii. Table of contents

- A. Matrices as operators
- B. C⋆-matrices as operators

## iv. References

* None.

-/

@[expose] public section

namespace QuantumMechanics

namespace FiniteHilbertSpace

open scoped CStarAlgebra

variable {d : Type*} [Fintype d] [DecidableEq d]

/-!

## A. Matrices as operators

-/

/-- Square matrices as operators on `𝓗[d]`, via the standard basis. This is a star algebra
equivalence, so products, adjoints and unitaries correspond. -/
noncomputable def toOperator : Matrix d d ℂ ≃⋆ₐ[ℂ] 𝓑(FiniteHilbertSpace d) :=
  Matrix.toEuclideanCLM.trans (isometryEquivEuclidean (d := d)).symm.conjStarAlgEquiv

/-- The block matrix of standard matrix units `(i, j) ↦ toOperator (Matrix.single i j 1)` is a
positive element of `CStarMatrix d d 𝓑(𝓗[d])`. -/
lemma cstarMatrix_toOperator_single_nonneg :
    (0 : CStarMatrix d d 𝓑(FiniteHilbertSpace d)) ≤
      CStarMatrix.ofMatrix (Matrix.of fun i j => toOperator (Matrix.single i j 1)) := by
  by_cases hne : Nonempty d
  · obtain ⟨i₀⟩ := hne
    let V : CStarMatrix d d 𝓑(FiniteHilbertSpace d) :=
      CStarMatrix.ofMatrix (Matrix.of fun i j =>
        if i = i₀ then toOperator (Matrix.single i₀ j 1) else 0)
    have h : star V * V =
        CStarMatrix.ofMatrix (Matrix.of fun i j => toOperator (Matrix.single i j 1)) := by
      apply CStarMatrix.ext
      intro i j
      simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply,
        Matrix.of_apply, V]
      rw [Finset.sum_eq_single i₀]
      · simp only [↓reduceIte, ← map_star, ← map_mul, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one]
      · intro k _ hk
        simp [hk]
      · intro hmem
        exact absurd (Finset.mem_univ i₀) hmem
    rw [← h]
    exact star_mul_self_nonneg V
  · have : IsEmpty d := not_nonempty_iff.mp hne
    have h : CStarMatrix.ofMatrix
        (Matrix.of fun i j : d => toOperator (Matrix.single i j 1)) = 0 := by
      apply CStarMatrix.ext
      intro i
      exact isEmptyElim i
    rw [h]

/-!

## B. C⋆-matrices as operators

-/

/-- C⋆-matrices as operators on `𝓗[d]`, via the standard basis. This is a star algebra
equivalence between `CStarMatrix d d ℂ` and `𝓑(𝓗[d])`. -/
noncomputable def cstarToOperator : CStarMatrix d d ℂ ≃⋆ₐ[ℂ] 𝓑(FiniteHilbertSpace d) :=
  CStarMatrix.ofMatrixStarAlgEquiv.symm.trans (toOperator (d := d))

/-- Applying `cstarToOperator` to a matrix wrapped with `CStarMatrix.ofMatrix` agrees with
`toOperator`. -/
@[simp]
lemma cstarToOperator_ofMatrix (M : Matrix d d ℂ) :
    cstarToOperator (CStarMatrix.ofMatrix M) = toOperator M := rfl

/-- The matrix entries of an operator under `cstarToOperator.symm` agree with those under
`toOperator.symm`. -/
@[simp]
lemma cstarToOperator_symm_apply (A : 𝓑(FiniteHilbertSpace d)) (i j : d) :
    cstarToOperator.symm A i j = toOperator.symm A i j := rfl

end FiniteHilbertSpace

end QuantumMechanics
