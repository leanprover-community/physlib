/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jinzheng Li, Nathaneal Sajan, Joseph Tooby-Smith
-/
module

public import Physlib.ClassicalFieldTheory.GaugeTheory.GlobalGaugeGroup.Basic
public import Mathlib.Topology.Algebra.Star.Unitary
/-!
# The global gauge group U(1)

The group of phases as a closed subgroup of `GL(1, ℂ)`.

## i. Overview

As a global gauge group, `U(1)` is the group of unitary `1 × 1` complex matrices acting on a
charged field by a phase, and its elements are the phases of Mathlib's `unitary ℂ` as scalar
matrices.

## ii. Key results

- `GlobalGaugeGroup.U1` : the global gauge group `U(1)`.
- `GlobalGaugeGroup.U1.groupEquiv` : the isomorphism with the group of phases.

## iii. Table of contents

- A. The group U(1)
- B. Elements as phases

## iv. References

* None.

-/

@[expose] public section

open Matrix

namespace GlobalGaugeGroup

/-!

## A. The group U(1)

-/

/-- The global gauge group `U(1)`, the unitary `1 × 1` complex matrices. -/
def U1 : GlobalGaugeGroup (Fin 1) :=
  ofSubmonoid (unitaryGroup (Fin 1) ℂ) isClosed_unitary

/-- An invertible `1 × 1` complex matrix lies in `U(1)` exactly when it is unitary. -/
lemma mem_U1_iff_mem_unitaryGroup {g : GeneralLinearGroup (Fin 1) ℂ} :
    g ∈ U1.toSubgroup ↔ (g : Matrix (Fin 1) (Fin 1) ℂ) ∈ unitaryGroup (Fin 1) ℂ :=
  mem_ofSubmonoid_iff_of_star_mem le_rfl fun _ hA => Unitary.star_mem hA

/-!

## B. Elements as phases

-/

/-- The phases are the elements of the global gauge group `U(1)`, as scalar `1 × 1`
  matrices. -/
noncomputable def U1.groupEquiv : unitary ℂ ≃* U1.toSubgroup where
  toFun u := ⟨⟨scalar (Fin 1) (u : ℂ), scalar (Fin 1) (star (u : ℂ)),
      by rw [← map_mul, Unitary.mul_star_self_of_mem u.2, map_one],
      by rw [← map_mul, Unitary.star_mul_self_of_mem u.2, map_one]⟩,
    mem_U1_iff_mem_unitaryGroup.2
      (diagonal_mem_unitary.2 (Pi.const_mem_unitary_iff.2 u.2))⟩
  invFun g := ⟨(g.1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0, by
    have hg := mem_unitaryGroup_iff.1 (mem_U1_iff_mem_unitaryGroup.1 g.2)
    have h : (g.1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 * star ((g.1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0)
        = 1 := by simpa [Matrix.mul_apply] using congrFun (congrFun hg 0) 0
    exact Unitary.mem_iff.2 ⟨(mul_comm _ _).trans h, h⟩⟩
  left_inv u := Subtype.ext (by simp)
  right_inv g := Subtype.ext (Units.ext (Matrix.ext fun i j => by
    fin_cases i; fin_cases j; simp))
  map_mul' u v := Subtype.ext (Units.ext (map_mul _ _ _))

@[simp]
lemma U1.groupEquiv_val (u : unitary ℂ) :
    (((U1.groupEquiv u : U1.toSubgroup) : GeneralLinearGroup (Fin 1) ℂ) :
      Matrix (Fin 1) (Fin 1) ℂ) = scalar (Fin 1) (u : ℂ) := rfl

end GlobalGaugeGroup
