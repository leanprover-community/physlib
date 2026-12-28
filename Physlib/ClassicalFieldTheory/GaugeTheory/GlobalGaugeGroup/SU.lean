/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jinzheng Li, Nathaneal Sajan, Joseph Tooby-Smith
-/
module

public import Physlib.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.Basic
public import Mathlib.Topology.Algebra.Star.Unitary
/-!
# The global gauge group SU(n)

The special unitary group as a closed subgroup of `GL(n, ℂ)`.

## i. Overview

As a global gauge group, `SU(n)` is the group of special unitary `n × n` matrices acting on
the `n` components of a field in the fundamental representation, and its elements are those
of Mathlib's `Matrix.specialUnitaryGroup`.

## ii. Key results

- `GlobalGaugeGroup.SU` : the global gauge group `SU(n)`.
- `GlobalGaugeGroup.mem_SU_iff` : an invertible matrix lies in `SU(n)` exactly when it is
  unitary of determinant one.
- `GlobalGaugeGroup.SU.groupEquiv` : the isomorphism with the group of special unitary
  matrices.

## iii. Table of contents

- A. The group SU(n)
- B. Elements as special unitary matrices

## iv. References

* None.

-/

@[expose] public section

open Matrix

namespace GlobalGaugeGroup

/-!

## A. The group SU(n)

-/

/-- A limit of special unitary matrices is special unitary. -/
lemma isClosed_specialUnitaryGroup (n : ℕ) :
    IsClosed (specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  rw [specialUnitaryGroup, Submonoid.coe_inf, MonoidHom.coe_mker]
  exact isClosed_unitary.inter (isClosed_singleton.preimage continuous_id.matrix_det)

/-- The global gauge group `SU(n)`, the unitary `n × n` complex matrices of determinant
  one. -/
def SU (n : ℕ) : GlobalGaugeGroup (Fin n) :=
  ofSubmonoid (specialUnitaryGroup (Fin n) ℂ) (isClosed_specialUnitaryGroup n)

/-- An invertible matrix lies in `SU(n)` exactly when it is unitary of determinant one. -/
lemma mem_SU_iff {n : ℕ} {g : GeneralLinearGroup (Fin n) ℂ} :
    g ∈ (SU n).toSubgroup ↔ (g : Matrix (Fin n) (Fin n) ℂ) ∈ specialUnitaryGroup (Fin n) ℂ :=
  mem_ofSubmonoid_iff_of_star_mem inf_le_left fun A hA =>
    (star (⟨A, hA⟩ : specialUnitaryGroup (Fin n) ℂ)).2

/-- The elements of `SU(n)` are unitary, `g† g = 1`. -/
lemma SU.star_mul_self_val {n : ℕ} {g : GeneralLinearGroup (Fin n) ℂ}
    (hg : g ∈ (SU n).toSubgroup) : star (g : Matrix (Fin n) (Fin n) ℂ) * g = 1 :=
  mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 (mem_SU_iff.1 hg)).1

/-!

## B. Elements as special unitary matrices

-/

/-- The isomorphism taking each special unitary matrix to the same matrix in `SU(n)`. -/
def SU.groupEquiv (n : ℕ) : specialUnitaryGroup (Fin n) ℂ ≃* (SU n).toSubgroup :=
  toUnits.trans (specialUnitaryGroup (Fin n) ℂ).unitsEquivUnitsType.symm

@[simp]
lemma SU.groupEquiv_val {n : ℕ} (g : specialUnitaryGroup (Fin n) ℂ) :
    (((SU.groupEquiv n g : (SU n).toSubgroup) : GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) = g := rfl

end GlobalGaugeGroup
