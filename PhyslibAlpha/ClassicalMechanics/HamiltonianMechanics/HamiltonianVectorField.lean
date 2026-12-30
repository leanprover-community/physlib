/-
Copyright (c) 2026 Marcello Sega. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Sega
-/
module

public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Hamiltonian vector fields in canonical coordinates

## i. Overview

In a finite-dimensional real phase space with a momentum-first canonical basis,
the Hamiltonian vector field is obtained by applying the canonical map to
the differential of the Hamiltonian. Its Jacobian is the product of the
canonical symplectic matrix and the Hamiltonian Hessian.

## ii. Key results

- `hamiltonianVectorField_coordinates` : coordinate form of Hamilton's equations.
- `transpose_hamiltonianHessian` : symmetry of the Hessian.
- `toMatrix_fderiv_hamiltonianVectorField` : Jacobian of the Hamiltonian vector field.

## iii. Table of contents

- A. Hamiltonian vector fields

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
## A. Hamiltonian vector fields
-/

/-- The canonical map from covectors to vectors in a momentum-first
phase-space basis. In coordinates, it multiplies the components of the
covector by the canonical matrix `J`. -/
noncomputable def canonicalHamiltonianMap (b : Basis (ι ⊕ ι) ℝ E) :
    (E →L[ℝ] ℝ) →L[ℝ] E :=
  let evalCovector : (E →L[ℝ] ℝ) →ₗ[ℝ] ((ι ⊕ ι) → ℝ) :=
    { toFun := fun L i => L (b i)
      map_add' := by
        intro L K
        funext i
        rfl
      map_smul' := by
        intro c L
        funext i
        rfl }
  LinearMap.toContinuousLinearMap
    (b.equivFun.symm.toLinearMap.comp ((J ι ℝ).mulVecLin.comp evalCovector))

/-- Coordinate expression of the canonical map from covectors to vectors. -/
lemma canonicalHamiltonianMap_coordinates (b : Basis (ι ⊕ ι) ℝ E)
    (L : E →L[ℝ] ℝ) :
    b.equivFun (canonicalHamiltonianMap b L) = J ι ℝ *ᵥ (fun i => L (b i)) := by
  change b.equivFun (b.equivFun.symm (J ι ℝ *ᵥ (fun i => L (b i)))) = _
  exact b.equivFun.apply_symm_apply _

/-- The Hamiltonian vector field in canonical coordinates, with momentum
components first and position components second. -/
noncomputable def hamiltonianVectorField (b : Basis (ι ⊕ ι) ℝ E)
    (H : E → ℝ) (z : E) : E :=
  canonicalHamiltonianMap b (fderiv ℝ H z)

/-- Hamilton's equations in canonical coordinates: momentum components
are the negatives of the position derivatives of the Hamiltonian, and
position components are its momentum derivatives. -/
lemma hamiltonianVectorField_coordinates (b : Basis (ι ⊕ ι) ℝ E)
    (H : E → ℝ) (z : E) :
    b.equivFun (hamiltonianVectorField b H z) =
      Sum.elim (fun i => -fderiv ℝ H z (b (Sum.inr i)))
        (fun i => fderiv ℝ H z (b (Sum.inl i))) := by
  change b.equivFun (canonicalHamiltonianMap b (fderiv ℝ H z)) = _
  rw [canonicalHamiltonianMap_coordinates, Matrix.J, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, zero_add, add_zero]
  funext i
  cases i <;> rfl

/-- The Hessian matrix in the chosen basis, with the second derivative
evaluated on the column and row basis vectors. -/
noncomputable def hamiltonianHessian (b : Basis (ι ⊕ ι) ℝ E)
    (H : E → ℝ) (z : E) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.of fun i j => fderiv ℝ (fderiv ℝ H) z (b j) (b i)

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
/-- The Hessian of a twice continuously differentiable Hamiltonian is symmetric. -/
lemma transpose_hamiltonianHessian (b : Basis (ι ⊕ ι) ℝ E)
    {H : E → ℝ} (hH : ContDiff ℝ 2 H) (z : E) :
    (hamiltonianHessian b H z)ᵀ = hamiltonianHessian b H z := by
  have h := (hH.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
  ext i j
  change fderiv ℝ (fderiv ℝ H) z (b i) (b j) =
    fderiv ℝ (fderiv ℝ H) z (b j) (b i)
  exact h (b i) (b j)

/-- The derivative of the Hamiltonian vector field is the second derivative
of the Hamiltonian followed by the canonical map. -/
lemma hasFDerivAt_hamiltonianVectorField (b : Basis (ι ⊕ ι) ℝ E)
    {H : E → ℝ} (hH : ContDiff ℝ 2 H) (z : E) :
    HasFDerivAt (hamiltonianVectorField b H)
      ((canonicalHamiltonianMap b).comp (fderiv ℝ (fderiv ℝ H) z)) z := by
  have hD : Differentiable ℝ (fderiv ℝ H) :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  exact (canonicalHamiltonianMap b).hasFDerivAt.comp z (hD z).hasFDerivAt

/-- In canonical coordinates the Jacobian of the Hamiltonian vector field
is the canonical matrix multiplied by the Hessian of the Hamiltonian. -/
lemma toMatrix_fderiv_hamiltonianVectorField (b : Basis (ι ⊕ ι) ℝ E)
    {H : E → ℝ} (hH : ContDiff ℝ 2 H) (z : E) :
    LinearMap.toMatrix b b (fderiv ℝ (hamiltonianVectorField b H) z).toLinearMap =
      J ι ℝ * hamiltonianHessian b H z := by
  ext i j
  rw [LinearMap.toMatrix_apply, (hasFDerivAt_hamiltonianVectorField b hH z).fderiv]
  change b.equivFun (canonicalHamiltonianMap b (fderiv ℝ (fderiv ℝ H) z (b j))) i = _
  rw [canonicalHamiltonianMap_coordinates]; rfl

end ClassicalMechanics
