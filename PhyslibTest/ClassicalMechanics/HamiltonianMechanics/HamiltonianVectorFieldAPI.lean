/-
Copyright (c) 2026 Marcello Sega. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Sega
-/
import PhyslibAlpha.ClassicalMechanics.HamiltonianMechanics.HamiltonianVectorField

/-!
# API regression tests for Hamiltonian vector fields

Check the public interface for:

* The coordinate representation of the canonical Hamiltonian map.
* The coordinate representation of the Hamiltonian vector field.
* The symmetry of the Hamiltonian Hessian.
* The Fréchet derivative of the Hamiltonian vector field.
* The matrix representation of this derivative as the product
  of the canonical symplectic matrix and the Hamiltonian Hessian.
-/

open Matrix Module MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace ClassicalMechanics

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]


example (b : Basis (ι ⊕ ι) ℝ E)
    (L : E →L[ℝ] ℝ) :
    b.equivFun (canonicalHamiltonianMap b L) = J ι ℝ *ᵥ (fun i => L (b i)) := by
      exact canonicalHamiltonianMap_coordinates b L

example (b : Basis (ι ⊕ ι) ℝ E)
    (H : E → ℝ) (z : E) :
    b.equivFun (hamiltonianVectorField b H z) =
      Sum.elim (fun i => -fderiv ℝ H z (b (Sum.inr i)))
        (fun i => fderiv ℝ H z (b (Sum.inl i))) := by
          exact hamiltonianVectorField_coordinates b H z

example (b : Basis (ι ⊕ ι) ℝ E)
    {H : E → ℝ} (hH : ContDiff ℝ 2 H) (z : E) :
    (hamiltonianHessian b H z)ᵀ = hamiltonianHessian b H z := by
      exact transpose_hamiltonianHessian b hH z

example (b : Basis (ι ⊕ ι) ℝ E)
    {H : E → ℝ} (hH : ContDiff ℝ 2 H) (z : E) :
    HasFDerivAt (hamiltonianVectorField b H)
      ((canonicalHamiltonianMap b).comp (fderiv ℝ (fderiv ℝ H) z)) z := by
        exact hasFDerivAt_hamiltonianVectorField b hH z

example (b : Basis (ι ⊕ ι) ℝ E)
    {H : E → ℝ} (hH : ContDiff ℝ 2 H) (z : E) :
    LinearMap.toMatrix b b (fderiv ℝ (hamiltonianVectorField b H) z).toLinearMap =
      J ι ℝ * hamiltonianHessian b H z := by
        exact toMatrix_fderiv_hamiltonianVectorField b hH z

end ClassicalMechanics
