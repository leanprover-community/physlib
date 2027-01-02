/-
Copyright (c) 2024 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nikolai Kashcheev, Joseph Tooby-Smith
-/
module

public import Physlib.Relativity.MinkowskiMatrix
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Algebra.Module.Basic
/-!
# The Lorentz algebra

The generators of boosts and rotations in one time and `d` spatial dimensions.

## i. Overview

For a curve of Lorentz transformations with `Λ(0) = 1`, write `X = Λ'(0)`.
Differentiating `Λᵀ η Λ = η` gives `Xᵀ η + η X = 0`.
The Lorentz algebra consists of all matrices satisfying this condition.
The part of `X` that mixes time and space describes infinitesimal boosts.
For each spatial axis, the entry in the time row equals the corresponding entry in the time column.
The antisymmetric spatial block describes infinitesimal rotations.

## ii. Key results

* `lorentzAlgebra` is the Lie algebra `𝔰𝔬(1,d)` with the matrix commutator.
* `lorentzAlgebra.mem_iff` characterizes generators by the Minkowski metric.
* `lorentzAlgebra.mem_iff_dual_eq_neg` gives the same condition in terms of the Minkowski dual.

## iii. Table of contents

- A. Infinitesimal Lorentz transformations
- B. Components of a generator

## iv. References

* None.
-/

@[expose] public section

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## A. Infinitesimal Lorentz transformations -/

/-- The Lorentz algebra in `d` spatial dimensions, with `d = 3` by default. -/
def lorentzAlgebra (d : ℕ := 3) : LieSubalgebra ℝ (Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) :=
  LieAlgebra.Orthogonal.so' (Fin 1) (Fin d) ℝ

namespace lorentzAlgebra

open minkowskiMatrix

/-- Addition and negation of Lorentz generators are continuous in the matrix topology. -/
instance instIsTopologicalAddGroup (d : ℕ) : IsTopologicalAddGroup (lorentzAlgebra d) :=
  inferInstanceAs (IsTopologicalAddGroup (lorentzAlgebra d).toSubmodule)

variable {d : ℕ}

/-- A matrix generates infinitesimal Lorentz transformations exactly when it is skew-adjoint
for the Minkowski product. -/
lemma mem_iff {A : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ} :
    A ∈ lorentzAlgebra d ↔ Aᵀ * η = - η * A := by
  rw [lorentzAlgebra, LieAlgebra.Orthogonal.so', mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, IsAdjointPair, mul_neg, neg_mul]
  rfl

/-- Lowering the first index of a Lorentz generator gives an antisymmetric matrix. -/
lemma transpose_eta (A : lorentzAlgebra d) : A.1ᵀ * η = - η * A.1 :=
  mem_iff.mp A.property

/-- A matrix satisfying the infinitesimal metric equation belongs to the Lorentz algebra. -/
lemma mem_of_transpose_eta_eq_eta_mul_self {A : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ}
    (h : Aᵀ * η = - η * A) : A ∈ lorentzAlgebra d :=
  mem_iff.mpr h

/-- The Minkowski dual of an infinitesimal Lorentz transformation is its negative. -/
lemma mem_iff_dual_eq_neg (A : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) :
    A ∈ lorentzAlgebra d ↔ dual A = -A := by
  rw [mem_iff, neg_mul]
  constructor
  · intro h
    rw [dual, mul_assoc, h, mul_neg, ← mul_assoc, minkowskiMatrix.sq, one_mul]
  · intro h
    have h' := congrArg (fun X => minkowskiMatrix * X) h
    simpa only [dual, mul_neg, ← mul_assoc, minkowskiMatrix.sq, one_mul] using h'

/-- The metric formula for a generator `A` is `A = -η * Aᵀ * η`. -/
lemma mem_iff' (A : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) :
    A ∈ lorentzAlgebra d ↔ A = - η * Aᵀ * η := by
  rw [mem_iff_dual_eq_neg, dual, neg_mul, neg_mul, ← neg_eq_iff_eq_neg, eq_comm]

/-! ## B. Components of a generator -/

/-- All diagonal entries of a Lorentz generator vanish. -/
lemma diag_comp (Λ : lorentzAlgebra d) (μ : Fin 1 ⊕ Fin d) : Λ.1 μ μ = 0 := by
  have h := congrArg (fun M ↦ M μ μ) $ transpose_eta Λ
  simp only [minkowskiMatrix, LieAlgebra.Orthogonal.indefiniteDiagonal, mul_diagonal,
    transpose_apply, diagonal_neg, diagonal_mul, neg_mul] at h
  rcases μ with μ | μ <;>
    simp only [Sum.elim_inl, Sum.elim_inr, mul_one, one_mul, mul_neg, neg_mul, neg_neg] at h <;>
    linarith

/-- The two mixed entries for a given boost direction are equal. -/
lemma time_comps (Λ : lorentzAlgebra d) (i : Fin d) :
    Λ.1 (Sum.inr i) (Sum.inl 0) = Λ.1 (Sum.inl 0) (Sum.inr i) := by
  simpa only [Fin.isValue, minkowskiMatrix, LieAlgebra.Orthogonal.indefiniteDiagonal, mul_diagonal,
    transpose_apply, Sum.elim_inr, mul_neg, mul_one, diagonal_neg, diagonal_mul, Sum.elim_inl,
    neg_mul, one_mul, neg_inj] using congrArg (fun M ↦ M (Sum.inl 0) (Sum.inr i)) $ transpose_eta Λ

/-- The spatial block of a Lorentz generator is antisymmetric. -/
lemma space_comps (Λ : lorentzAlgebra d) (i j : Fin d) :
    Λ.1 (Sum.inr i) (Sum.inr j) = - Λ.1 (Sum.inr j) (Sum.inr i) := by
  simpa only [minkowskiMatrix, LieAlgebra.Orthogonal.indefiniteDiagonal, diagonal_neg, diagonal_mul,
    Sum.elim_inr, neg_neg, one_mul, mul_diagonal, transpose_apply, mul_neg, mul_one] using
    (congrArg (fun M ↦ M (Sum.inr i) (Sum.inr j)) $ transpose_eta Λ).symm

end lorentzAlgebra
