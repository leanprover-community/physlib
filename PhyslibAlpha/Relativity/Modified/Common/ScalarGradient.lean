/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.General.CoordinateMetric.Basic
public import PhyslibAlpha.SpaceAndTime.SpaceTime.Derivatives

/-!

# The scalar gradient as a Lorentz tensor

The scalar-field gradient `∂_μ f` on `SpaceTime 3` as a lower-index real Lorentz tensor, shared
by the modified-gravity theories.

## i. Overview

The partial derivatives of a scalar field on spacetime form a covariant vector. Packaging the
gradient as a lower-index real Lorentz tensor lets both the STVG and TeVeS formalizations use the
same tensor-valued gradient.

## ii. Key results

- `scalarGradientTensor` : the gradient `∂_μ f` of a scalar field as a lower-index real Lorentz
  tensor.
- `scalarGradientTensor_basis_repr_apply` : its standard-basis components are the partial
  derivatives.

## iii. Table of contents

- A. Scalar gradient tensor

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3. [ref: wald_1984_general_relativity]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace Common

open SpaceTime
open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime realLorentzTensor

/-!

## A. Scalar gradient tensor

The scalar gradient is a covariant vector field on spacetime.

-/

/-- The gradient `∂_μ f` of a scalar field as a lower-index real Lorentz tensor. -/
noncomputable def scalarGradientTensor (f : SpaceTime 3 → ℝ) (x : SpaceTime 3) : ℝT[3, .down] :=
  Tensor.ofComponents (S := realLorentzTensor 3) ![.down] fun b => SpaceTime.deriv (b 0) f x

/-- Standard-basis components of `scalarGradientTensor` are the partial derivatives. -/
@[simp] lemma scalarGradientTensor_basis_repr_apply (f : SpaceTime 3 → ℝ) (x : SpaceTime 3)
    (b : ComponentIdx (S := realLorentzTensor 3) ![.down]) :
    (Tensor.basis (S := realLorentzTensor 3) ![.down]).repr (scalarGradientTensor f x) b =
      SpaceTime.deriv (b 0) f x := by
  rw [← Tensor.componentMap_eq_repr, scalarGradientTensor, Tensor.componentMap_ofComponents]

end Common

end Modified

end GeneralRelativity
