/-
Copyright (c) 2026 Mirco Milletari. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mirco Milletari
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Physlib.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.U1
public import Physlib.QFT.PerturbationTheory.FieldStatistics.ExchangeSign
/-!

# Two-dimensional Euclidean Dirac spinors

Two-component chiral Dirac spinors in two-dimensional Euclidean spacetime, together with their
vector and axial U(1) representations.

## i. Overview

In four-dimensional Minkowski spacetime, `Fermion.Dirac` in `Physlib.Relativity.Fermions.Dirac`
models four-component Dirac spinors built from two Weyl components. In two-dimensional Euclidean
spacetime, a Dirac spinor has only two complex components, corresponding to positive and negative
chirality.

This module defines the spinor space `DiracTwoDimension` and its complex vector-space structure.
It constructs the chiral basis `chiralBasis` and the matrix equivalence `endomorphismEquivMatrix`
identifying linear operators on spinors with `2 × 2` complex matrices.

We also record two standard physical structures from Physlib. First, `statistic` marks the spinor
as `FieldStatistic.fermionic`, giving exchange sign `-1`. Second, using `GlobalGaugeGroup.U1`, we
construct `vectorRepresentation` and `axialRepresentation`. The vector representation multiplies
both chiral components by the same phase. The axial representation multiplies positive and
negative chiralities by opposite phases, realizing both chiral U(1) transformations and Euclidean
`Spin(2)` spinor rotations.

## ii. Key results

- `DiracTwoDimension` : two-component Euclidean Dirac spinor with positive and negative chirality
  components.
- `DiracTwoDimension.decomposeLinearEquiv`, `DiracTwoDimension.chiralBasis` : identification with
  `Fin 2 → ℂ` and its chiral basis.
- `DiracTwoDimension.endomorphismEquivMatrix` : algebra equivalence between
  `Module.End ℂ DiracTwoDimension` and `Matrix (Fin 2) (Fin 2) ℂ`.
- `DiracTwoDimension.statistic`, `DiracTwoDimension.statistic_exchangeSign` : fermionic field
  statistics via `FieldStatistic.fermionic`.
- `DiracTwoDimension.vectorRepresentation`, `DiracTwoDimension.axialRepresentation` : global
  vector and axial `GlobalGaugeGroup.U1` representations on `DiracTwoDimension`.

## iii. Table of contents

- A. The two-dimensional Euclidean Dirac spinor
- B. Vector-space structure and chiral basis
- C. Fermionic statistics
- D. Vector and axial U(1) representations

## iv. References

* M. Stone, *Gamma matrices, Majorana fermions, and discrete symmetries in Minkowski and
  Euclidean signature*, Section 2 (https://arxiv.org/pdf/2009.00518).
  [ref: stone_2020_gamma_matrices]
-/

@[expose] public section

namespace Euclidean

noncomputable section

open Complex Matrix

/-!

## A. The two-dimensional Euclidean Dirac spinor

A two-dimensional Euclidean Dirac spinor is specified in the chirality basis by its positive- and
negative-chirality complex components.

-/

/-- A two-component Dirac spinor in two-dimensional Euclidean spacetime, written in the chirality
basis. -/
@[ext]
structure DiracTwoDimension where
  /-- The positive-chirality spinor component. -/
  positiveChirality : ℂ
  /-- The negative-chirality spinor component. -/
  negativeChirality : ℂ

namespace DiracTwoDimension

/-!

## B. Vector-space structure and chiral basis

The spinor space inherits its complex vector-space structure componentwise from `Fin 2 → ℂ`.
Index `0` corresponds to `positiveChirality` and index `1` corresponds to `negativeChirality`.

-/

/-- Identification of a two-dimensional Euclidean Dirac spinor with its two chiral coordinates
in `Fin 2 → ℂ`. -/
def decomposeEquiv : DiracTwoDimension ≃ (Fin 2 → ℂ) where
  toFun ψ := ![ψ.positiveChirality, ψ.negativeChirality]
  invFun v := ⟨v 0, v 1⟩
  left_inv ψ := by
    cases ψ
    rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl

@[simp]
lemma decomposeEquiv_apply_zero (ψ : DiracTwoDimension) :
    decomposeEquiv ψ 0 = ψ.positiveChirality := rfl

@[simp]
lemma decomposeEquiv_apply_one (ψ : DiracTwoDimension) :
    decomposeEquiv ψ 1 = ψ.negativeChirality := rfl

instance : Zero DiracTwoDimension := ⟨⟨0, 0⟩⟩

instance : Add DiracTwoDimension :=
  ⟨fun ψ₁ ψ₂ => ⟨ψ₁.positiveChirality + ψ₂.positiveChirality,
    ψ₁.negativeChirality + ψ₂.negativeChirality⟩⟩

instance : Neg DiracTwoDimension :=
  ⟨fun ψ => ⟨-ψ.positiveChirality, -ψ.negativeChirality⟩⟩

instance : Sub DiracTwoDimension :=
  ⟨fun ψ₁ ψ₂ => ⟨ψ₁.positiveChirality - ψ₂.positiveChirality,
    ψ₁.negativeChirality - ψ₂.negativeChirality⟩⟩

instance : AddCommGroup DiracTwoDimension where
  add_assoc ψ₁ ψ₂ ψ₃ := by ext <;> exact add_assoc _ _ _
  zero_add ψ := by ext <;> exact zero_add _
  add_zero ψ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel ψ := by ext <;> exact neg_add_cancel _
  add_comm ψ₁ ψ₂ := by ext <;> exact add_comm _ _
  sub_eq_add_neg ψ₁ ψ₂ := by ext <;> exact sub_eq_add_neg _ _

instance : Module ℂ DiracTwoDimension where
  smul a ψ := ⟨a * ψ.positiveChirality, a * ψ.negativeChirality⟩
  one_smul ψ := by ext <;> exact one_mul _
  mul_smul a b ψ := by ext <;> exact mul_assoc _ _ _
  smul_zero a := by ext <;> exact mul_zero _
  smul_add a ψ₁ ψ₂ := by ext <;> exact mul_add _ _ _
  add_smul a b ψ := by ext <;> exact add_mul _ _ _
  zero_smul ψ := by ext <;> exact zero_mul _

@[simp]
lemma zero_positiveChirality : (0 : DiracTwoDimension).positiveChirality = 0 := rfl

@[simp]
lemma zero_negativeChirality : (0 : DiracTwoDimension).negativeChirality = 0 := rfl

@[simp]
lemma add_positiveChirality (ψ₁ ψ₂ : DiracTwoDimension) :
    (ψ₁ + ψ₂).positiveChirality = ψ₁.positiveChirality + ψ₂.positiveChirality := rfl

@[simp]
lemma add_negativeChirality (ψ₁ ψ₂ : DiracTwoDimension) :
    (ψ₁ + ψ₂).negativeChirality = ψ₁.negativeChirality + ψ₂.negativeChirality := rfl

@[simp]
lemma neg_positiveChirality (ψ : DiracTwoDimension) :
    (-ψ).positiveChirality = -ψ.positiveChirality := rfl

@[simp]
lemma neg_negativeChirality (ψ : DiracTwoDimension) :
    (-ψ).negativeChirality = -ψ.negativeChirality := rfl

@[simp]
lemma smul_positiveChirality (a : ℂ) (ψ : DiracTwoDimension) :
    (a • ψ).positiveChirality = a * ψ.positiveChirality := rfl

@[simp]
lemma smul_negativeChirality (a : ℂ) (ψ : DiracTwoDimension) :
    (a • ψ).negativeChirality = a * ψ.negativeChirality := rfl

/-- The complex linear equivalence between `DiracTwoDimension` and its chiral coordinates
`Fin 2 → ℂ`. -/
def decomposeLinearEquiv : DiracTwoDimension ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toEquiv := decomposeEquiv
  map_add' ψ₁ ψ₂ := by
    ext i
    fin_cases i <;> rfl
  map_smul' a ψ := by
    ext i
    fin_cases i <;> rfl

@[simp]
lemma decomposeLinearEquiv_apply_zero (ψ : DiracTwoDimension) :
    decomposeLinearEquiv ψ 0 = ψ.positiveChirality := rfl

@[simp]
lemma decomposeLinearEquiv_apply_one (ψ : DiracTwoDimension) :
    decomposeLinearEquiv ψ 1 = ψ.negativeChirality := rfl

@[simp]
lemma decomposeLinearEquiv_symm_positiveChirality (v : Fin 2 → ℂ) :
    (decomposeLinearEquiv.symm v).positiveChirality = v 0 := rfl

@[simp]
lemma decomposeLinearEquiv_symm_negativeChirality (v : Fin 2 → ℂ) :
    (decomposeLinearEquiv.symm v).negativeChirality = v 1 := rfl

/-- The chiral basis of `DiracTwoDimension`. Basis vector `0` is `⟨1, 0⟩` (positive chirality)
and basis vector `1` is `⟨0, 1⟩` (negative chirality). -/
def chiralBasis : Module.Basis (Fin 2) ℂ DiracTwoDimension :=
  (Pi.basisFun ℂ (Fin 2)).map decomposeLinearEquiv.symm

@[simp]
lemma chiralBasis_zero : chiralBasis 0 = ⟨1, 0⟩ := by
  ext <;> simp [chiralBasis]

@[simp]
lemma chiralBasis_one : chiralBasis 1 = ⟨0, 1⟩ := by
  ext <;> simp [chiralBasis]

@[simp]
lemma chiralBasis_repr_apply_zero (ψ : DiracTwoDimension) :
    chiralBasis.repr ψ 0 = ψ.positiveChirality := by
  simp [chiralBasis]

@[simp]
lemma chiralBasis_repr_apply_one (ψ : DiracTwoDimension) :
    chiralBasis.repr ψ 1 = ψ.negativeChirality := by
  simp [chiralBasis]

/-- The algebra equivalence identifying `ℂ`-linear endomorphisms of `DiracTwoDimension` with
`2 × 2` complex matrices in `chiralBasis`. -/
def endomorphismEquivMatrix : Module.End ℂ DiracTwoDimension ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toMatrixAlgEquiv chiralBasis

lemma endomorphismEquivMatrix_apply (f : Module.End ℂ DiracTwoDimension) :
    endomorphismEquivMatrix f = LinearMap.toMatrix chiralBasis chiralBasis f := rfl

/-- The matrix action of `endomorphismEquivMatrix f` on the chiral coordinates of `ψ` gives the
chiral coordinates of `f ψ`. -/
lemma endomorphismEquivMatrix_mulVec (f : Module.End ℂ DiracTwoDimension)
    (ψ : DiracTwoDimension) :
    endomorphismEquivMatrix f *ᵥ decomposeLinearEquiv ψ = decomposeLinearEquiv (f ψ) := by
  ext i
  exact LinearMap.toMatrix_mulVec_repr chiralBasis chiralBasis f ψ |> fun h => congrFun h i

/-!

## C. Fermionic statistics

A two-dimensional Euclidean Dirac spinor obeys fermionic exchange statistics.

-/

/-- The field statistics of a two-dimensional Euclidean Dirac spinor. -/
def statistic : FieldStatistic := FieldStatistic.fermionic

/-- Exchanging two identical Dirac spinor fields produces the fermionic exchange sign `-1`. -/
@[simp]
lemma statistic_exchangeSign : FieldStatistic.exchangeSign statistic statistic = -1 :=
  FieldStatistic.fermionic_exchangeSign_fermionic

/-!

## D. Vector and axial U(1) representations

The global gauge group `GlobalGaugeGroup.U1` acts on `DiracTwoDimension` in two canonical ways.
The vector representation multiplies both chiral components by the same phase `u`. The axial
representation multiplies `positiveChirality` by `u` and `negativeChirality` by `u⁻¹`, which
also describes two-dimensional Euclidean `Spin(2)` spinor rotations.

-/

/-- The complex phase extracted from an element `g` of `GlobalGaugeGroup.U1.toSubgroup`. -/
def u1Phase (g : GlobalGaugeGroup.U1.toSubgroup) : ℂ :=
  (GlobalGaugeGroup.U1.groupEquiv.symm g : ℂ)

@[simp]
lemma u1Phase_one : u1Phase 1 = 1 := by
  simp [u1Phase]

@[simp]
lemma u1Phase_mul (g₁ g₂ : GlobalGaugeGroup.U1.toSubgroup) :
    u1Phase (g₁ * g₂) = u1Phase g₁ * u1Phase g₂ := by
  simp [u1Phase]

@[simp]
lemma u1Phase_inv_mul (g : GlobalGaugeGroup.U1.toSubgroup) :
    u1Phase g⁻¹ * u1Phase g = 1 := by
  rw [← u1Phase_mul, inv_mul_cancel, u1Phase_one]

@[simp]
lemma u1Phase_mul_inv (g : GlobalGaugeGroup.U1.toSubgroup) :
    u1Phase g * u1Phase g⁻¹ = 1 := by
  rw [← u1Phase_mul, mul_inv_cancel, u1Phase_one]

/-- The vector U(1) representation on `DiracTwoDimension`. An element `g` of
`GlobalGaugeGroup.U1` multiplies both chiral components by `u1Phase g`. -/
def vectorRepresentation :
    Representation ℂ GlobalGaugeGroup.U1.toSubgroup DiracTwoDimension where
  toFun g := (u1Phase g) • LinearMap.id
  map_one' := by
    ext ψ <;> simp
  map_mul' g₁ g₂ := by
    ext ψ <;> simp [mul_assoc, mul_left_comm]

@[simp]
lemma vectorRepresentation_positiveChirality (g : GlobalGaugeGroup.U1.toSubgroup)
    (ψ : DiracTwoDimension) :
    (vectorRepresentation g ψ).positiveChirality = u1Phase g * ψ.positiveChirality := rfl

@[simp]
lemma vectorRepresentation_negativeChirality (g : GlobalGaugeGroup.U1.toSubgroup)
    (ψ : DiracTwoDimension) :
    (vectorRepresentation g ψ).negativeChirality = u1Phase g * ψ.negativeChirality := rfl

/-- In `chiralBasis`, `vectorRepresentation g` is the scalar matrix `u1Phase g • 1`. -/
@[simp]
lemma vectorRepresentation_toMatrix (g : GlobalGaugeGroup.U1.toSubgroup) :
    endomorphismEquivMatrix (vectorRepresentation g) =
      u1Phase g • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [endomorphismEquivMatrix_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, vectorRepresentation]

/-- The axial U(1) representation on `DiracTwoDimension`. An element `g` of
`GlobalGaugeGroup.U1` multiplies `positiveChirality` by `u1Phase g` and `negativeChirality` by
`u1Phase g⁻¹`. -/
def axialRepresentation :
    Representation ℂ GlobalGaugeGroup.U1.toSubgroup DiracTwoDimension where
  toFun g :=
    { toFun := fun ψ => ⟨u1Phase g * ψ.positiveChirality, u1Phase g⁻¹ * ψ.negativeChirality⟩
      map_add' := fun ψ₁ ψ₂ => by
        ext <;> simp [mul_add]
      map_smul' := fun a ψ => by
        ext <;> simp [mul_left_comm] }
  map_one' := by
    ext ψ <;> simp
  map_mul' g₁ g₂ := by
    ext ψ
    · simp [mul_assoc]
    · simp [_root_.mul_inv_rev, mul_assoc, mul_left_comm]

@[simp]
lemma axialRepresentation_positiveChirality (g : GlobalGaugeGroup.U1.toSubgroup)
    (ψ : DiracTwoDimension) :
    (axialRepresentation g ψ).positiveChirality = u1Phase g * ψ.positiveChirality := rfl

@[simp]
lemma axialRepresentation_negativeChirality (g : GlobalGaugeGroup.U1.toSubgroup)
    (ψ : DiracTwoDimension) :
    (axialRepresentation g ψ).negativeChirality = u1Phase g⁻¹ * ψ.negativeChirality := rfl

/-- In `chiralBasis`, `axialRepresentation g` is the diagonal matrix
`diagonal ![u1Phase g, u1Phase g⁻¹]`. -/
@[simp]
lemma axialRepresentation_toMatrix (g : GlobalGaugeGroup.U1.toSubgroup) :
    endomorphismEquivMatrix (axialRepresentation g) =
      Matrix.diagonal ![u1Phase g, u1Phase g⁻¹] := by
  rw [endomorphismEquivMatrix_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix_apply, axialRepresentation, Matrix.diagonal]

end DiracTwoDimension

end

end Euclidean
