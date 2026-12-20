/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jinzheng Li, Nathaneal Sajan, Joseph Tooby-Smith
-/
module

public import Physlib.Particles.StandardModel.GaugeGroup.Basic
public import Physlib.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.Prod
public import Physlib.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.SU
public import Physlib.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.U1
/-!
# The Standard Model gauge group as a global gauge group

The gauge group `SU(3) × SU(2) × U(1)` as block-diagonal `6 × 6` complex matrices.

## i. Overview

A gauge transformation of the Standard Model is a triple `(g₃, g₂, u)` in
`SU(3) × SU(2) × U(1)`, acting on `ℂ³ ⊕ ℂ² ⊕ ℂ` by the block-diagonal matrix `diag(g₃, g₂, u)`.
These matrices form the global gauge group, whose elements are those of `GaugeGroupI`, the gauge
group with no discrete quotient taken.

## ii. Key results

- `StandardModel.globalGaugeGroup` : the global gauge group `SU(3) × SU(2) × U(1)`.
- `StandardModel.gaugeGroupEquiv` : its elements are those of `GaugeGroupI`.
- `StandardModel.gaugeGroupEquiv_val` : an element of `GaugeGroupI` is the block-diagonal
  matrix of its three components.

## iii. Table of contents

- A. The global gauge group

## iv. References

* None.

-/

@[expose] public section

namespace StandardModel

open GlobalGaugeGroup Matrix MatrixGroups

/-!

## A. The global gauge group

-/

/-- The global gauge group of the Standard Model, `SU(3) × SU(2) × U(1)` as the
  block-diagonal matrices `diag(g₃, g₂, u)` on `ℂ³ ⊕ ℂ² ⊕ ℂ`. -/
def globalGaugeGroup : GlobalGaugeGroup (Fin 3 ⊕ (Fin 2 ⊕ Fin 1)) :=
  (GlobalGaugeGroup.SU 3).prod ((GlobalGaugeGroup.SU 2).prod GlobalGaugeGroup.U1)

/-- The gauge group `GaugeGroupI` of the Standard Model is its global gauge group, through the
  block-diagonal matrices. -/
noncomputable def gaugeGroupEquiv : GaugeGroupI ≃* globalGaugeGroup.toSubgroup :=
  (MulEquiv.prodCongr (SU.groupEquiv 3)
    ((MulEquiv.prodCongr (SU.groupEquiv 2) U1.groupEquiv).trans
      (prodGroupEquiv (SU 2) U1))).trans (prodGroupEquiv (SU 3) ((SU 2).prod U1))

TODO "Replace `StandardModel.GaugeGroupI` by `StandardModel.globalGaugeGroup` throughout
  Physlib, so that the Standard Model gauge group has a single definition."

/-- An element of `GaugeGroupI` is the block-diagonal matrix of its three components. -/
@[simp]
lemma gaugeGroupEquiv_val (g : GaugeGroupI) :
    (((gaugeGroupEquiv g : globalGaugeGroup.toSubgroup) : GL (Fin 3 ⊕ (Fin 2 ⊕ Fin 1)) ℂ) :
      Matrix (Fin 3 ⊕ (Fin 2 ⊕ Fin 1)) (Fin 3 ⊕ (Fin 2 ⊕ Fin 1)) ℂ) =
      fromBlocks (g.toSU3 : Matrix (Fin 3) (Fin 3) ℂ) 0 0
        (fromBlocks (g.toSU2 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 (scalar (Fin 1) (g.toU1 : ℂ))) :=
  rfl

/-- The inverse of an element of `GaugeGroupI` is the block-diagonal matrix of the conjugate
  transposes of its three components. -/
lemma gaugeGroupEquiv_inv_val (g : GaugeGroupI) :
    ((gaugeGroupEquiv g).1⁻¹).1 =
      fromBlocks (star (g.toSU3 : Matrix (Fin 3) (Fin 3) ℂ)) 0 0
        (fromBlocks (star (g.toSU2 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0
          (scalar (Fin 1) (star (g.toU1 : ℂ)))) :=
  rfl

end StandardModel
