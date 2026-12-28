/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.Modified.TeVeS.Action
public import PhyslibAlpha.Relativity.Modified.TeVeS.Disformal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# The TeVeS aether sector

The unit-timelike aether, its field strength, and its flat-frame field equation.

## i. Overview

The rest-frame aether is unit timelike, `η^{μν} U_μ U_ν = 1`, and a general unit timelike aether
has field strength `F_{μν} = ∂_μ U_ν - ∂_ν U_μ`. In the flat frame the kinetic invariant
`F^{μν}F_{μν}` enters the TeVeS action with coefficient `K`. Setting the scalar free function
`F(k) = -k/2` and using the constant rest-frame aether, whose field strength vanishes, reduces
the full action density to `tevesActionDensity`. The flat-frame aether field equation is
`∂_μ F^{μν} = 0`.

## ii. Key results

- `aetherNorm`, `IsUnitTimelikeAether`, `aetherTensor`, `aetherFieldStrength`,
  `aetherFieldStrengthTensor`, `aetherFieldStrengthSquared`, `restAetherField`,
  `restAetherField_strength`, `restAetherField_strengthSquared` : the aether normalization,
  unit-timelike constraint, covector potential, component and tensor field strength, and kinetic
  invariant, with the rest-frame aether satisfying the constraint and having vanishing field
  strength.
- `tevesFullActionDensity_quadratic_restAether` : the full action density reduces to
  `tevesActionDensity` in the rest frame.
- `aetherFieldStrength_antisymm`, `aetherFieldStrengthTensor_antisymm`,
  `aetherFieldStrength_diag` : antisymmetry and vanishing diagonal of the field strength.
- `aetherFieldResidual`, `aetherFieldResidualTensor`, `IsAetherSolution`,
  `restAetherField_isAetherSolution` : the flat-frame source-free aether field equation, solved
  by the rest-frame field.

## iii. Table of contents

- A. The aether kinetic sector
- B. Aether field equation

## iv. References

* Jacob D. Bekenstein, *Relativistic Gravitation Theory for the Modified Newtonian Dynamics
  Paradigm*, *Physical Review D* (2004), Sec. II-III
  (https://arxiv.org/pdf/astro-ph/0403694#page=2). [ref: Bekenstein2004]
* Benoit Famaey and Stacy S. McGaugh, *Modified Newtonian Dynamics (MOND): Observational
  Phenomenology and Relativistic Extensions*, *Living Reviews in Relativity* (2012), Sec. 7
  (https://arxiv.org/pdf/1112.3960#page=25). [ref: FamaeyMcGaugh2012]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace TeVeS

open CoordinateMetric
open Metrics.Conformal
open GeneralRelativity.Modified.Common
open TensorSpecies Tensor realLorentzTensor
open scoped SpaceTime realLorentzTensor

/-!
## A. The aether kinetic sector

The aether covector field, its unit-timelike constraint, its field strength, and the reduction
of the full action density in the constant rest-frame aether.
-/

/-- The Minkowski norm squared `η^{μν} U_μ U_ν` of an aether covector `U`. -/
def aetherNorm (U : Fin 1 ⊕ Fin 3 → ℝ) : ℝ :=
  ∑ μ : Fin 1 ⊕ Fin 3, minkowskiDiag μ * U μ * U μ

/-- The unit-timelike normalization `η^{μν} U_μ U_ν = 1` of an aether vector. -/
def IsUnitTimelikeAether (U : Fin 1 ⊕ Fin 3 → ℝ) : Prop :=
  aetherNorm U = 1

/-- The aether covector field `U_μ` as a lower-index real Lorentz tensor. -/
noncomputable def aetherTensor (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ) (x : SpaceTime 3) :
    ℝT[3, .down] :=
  Tensor.ofComponents (S := realLorentzTensor 3) ![.down] fun b => U x (b 0)

/-- Standard-basis components of `aetherTensor` are the aether covector components. -/
@[simp] lemma aetherTensor_basis_repr_apply (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ)
    (x : SpaceTime 3) (b : ComponentIdx (S := realLorentzTensor 3) ![.down]) :
    (Tensor.basis (S := realLorentzTensor 3) ![.down]).repr (aetherTensor U x) b =
      U x (b 0) := by
  rw [← Tensor.componentMap_eq_repr, aetherTensor, Tensor.componentMap_ofComponents]

/-- The rest-frame aether `U = ∂_t` is unit timelike. -/
lemma restAether_isUnitTimelike : IsUnitTimelikeAether restAetherComp := by
  simp only [IsUnitTimelikeAether, aetherNorm, restAetherComp, minkowskiDiag,
    Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three,
    minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i, ↓reduceIte]
  norm_num

/-- The flat-frame aether field strength `F_{μν} = ∂_μ U_ν - ∂_ν U_μ`. -/
noncomputable def aetherFieldStrength (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ)
    (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  ∂_ μ (fun y => U y ν) x - ∂_ ν (fun y => U y μ) x

/-- The flat-frame aether field strength as a covariant `(0, 2)` real Lorentz tensor. -/
noncomputable def aetherFieldStrengthTensor (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ)
    (x : SpaceTime 3) : ℝT[3, .down, .down] :=
  CoordinateMetric.covTensorOfComp (aetherFieldStrength U x)

/-- Standard-basis components of `aetherFieldStrengthTensor` are the aether field-strength
components. -/
@[simp] lemma aetherFieldStrengthTensor_basis_repr_apply
    (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ) (x : SpaceTime 3)
    (b : ComponentIdx (S := realLorentzTensor 3) ![.down, .down]) :
    (Tensor.basis (S := realLorentzTensor 3) ![.down, .down]).repr
        (aetherFieldStrengthTensor U x) b =
      aetherFieldStrength U x (b 0) (b 1) := by
  simp [aetherFieldStrengthTensor]

/-- The constant rest-frame aether field `U = ∂_t`. -/
noncomputable def restAetherField : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ :=
  fun _ => restAetherComp

/-- The constant rest-frame aether has vanishing field strength. -/
lemma restAetherField_strength (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    aetherFieldStrength restAetherField x μ ν = 0 := by
  simp [aetherFieldStrength, restAetherField, SpaceTime.deriv_eq]

/-- The aether kinetic invariant `F_{μν}F^{μν}` in a flat frame. -/
noncomputable def aetherFieldStrengthSquared (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ)
    (x : SpaceTime 3) : ℝ :=
  ∑ μ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
    minkowskiDiag μ * minkowskiDiag ν *
      aetherFieldStrength U x μ ν * aetherFieldStrength U x μ ν

/-- The constant rest-frame aether has vanishing kinetic invariant. -/
lemma restAetherField_strengthSquared (x : SpaceTime 3) :
    aetherFieldStrengthSquared restAetherField x = 0 := by
  simp [aetherFieldStrengthSquared, restAetherField_strength]

/-- In the constant rest-frame aether, with the quadratic scalar free function, the full TeVeS
action density reduces to `tevesActionDensity`. -/
lemma tevesFullActionDensity_quadratic_restAether (G : GravitationalConstant) (R V K k : ℝ)
    (x : SpaceTime 3) :
    tevesFullActionDensity G (fun k => -k / 2) R V K k
        (aetherFieldStrengthSquared restAetherField x) =
      tevesActionDensity G R k V := by
  rw [tevesFullActionDensity, restAetherField_strengthSquared,
    tevesFreeActionDensity_eq_actionDensity]
  ring

/-!
## B. Aether field equation

The flat-frame aether field strength is antisymmetric and diagonal-free. Its divergence-free
field equation `∂_μ F^{μν} = 0` is satisfied by the constant rest-frame aether.
-/

/-- Antisymmetry of the aether field strength, `F_{μν} = -F_{νμ}`. -/
lemma aetherFieldStrength_antisymm (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ)
    (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    aetherFieldStrength U x μ ν = -aetherFieldStrength U x ν μ := by
  simp only [aetherFieldStrength]
  ring

/-- The tensor-valued aether field strength is antisymmetric in its two indices,
`F_{μν} = -F_{νμ}`. -/
lemma aetherFieldStrengthTensor_antisymm (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ)
    (x : SpaceTime 3) :
    {aetherFieldStrengthTensor U x | μ ν =
      -(aetherFieldStrengthTensor U x | ν μ)}ᵀ := by
  apply (Tensor.basis _).repr.injective
  ext b
  simp only [permT_basis_repr_symm_apply, map_neg, FunLike.coe_neg, Pi.neg_apply,
    aetherFieldStrengthTensor_basis_repr_apply, realLorentzTensor.basisIdxCongr_apply]
  exact aetherFieldStrength_antisymm U x (b 0) (b 1)

/-- Diagonal aether field-strength components vanish, `F_{μμ} = 0`. -/
lemma aetherFieldStrength_diag (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ)
    (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    aetherFieldStrength U x μ μ = 0 := by
  simp [aetherFieldStrength]

/-- The flat-frame aether field equation residual `∂_μ F^{μν}`. -/
noncomputable def aetherFieldResidual (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ)
    (x : SpaceTime 3) (ν : Fin 1 ⊕ Fin 3) : ℝ :=
  ∑ μ : Fin 1 ⊕ Fin 3,
    minkowskiDiag μ * ∂_ μ (fun y => aetherFieldStrength U y μ ν) x

/-- The aether field-equation residual as a lower-index real Lorentz tensor. -/
noncomputable def aetherFieldResidualTensor (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ)
    (x : SpaceTime 3) : ℝT[3, .down] :=
  Tensor.ofComponents (S := realLorentzTensor 3) ![.down]
    fun b => aetherFieldResidual U x (b 0)

/-- Standard-basis components of `aetherFieldResidualTensor` are the residual components. -/
@[simp] lemma aetherFieldResidualTensor_basis_repr_apply
    (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ) (x : SpaceTime 3)
    (b : ComponentIdx (S := realLorentzTensor 3) ![.down]) :
    (Tensor.basis (S := realLorentzTensor 3) ![.down]).repr
        (aetherFieldResidualTensor U x) b =
      aetherFieldResidual U x (b 0) := by
  rw [← Tensor.componentMap_eq_repr, aetherFieldResidualTensor,
    Tensor.componentMap_ofComponents]

/-- A field configuration solves the flat-frame source-free aether equation at `x`. -/
def IsAetherSolution (U : SpaceTime 3 → Fin 1 ⊕ Fin 3 → ℝ) (x : SpaceTime 3) : Prop :=
  ∀ ν, aetherFieldResidual U x ν = 0

/-- The constant rest-frame aether solves the source-free aether field equation. -/
lemma restAetherField_isAetherSolution (x : SpaceTime 3) :
    IsAetherSolution restAetherField x := by
  intro ν
  simp only [aetherFieldResidual, restAetherField_strength]
  simp [SpaceTime.deriv_eq]

end TeVeS

end Modified

end GeneralRelativity
