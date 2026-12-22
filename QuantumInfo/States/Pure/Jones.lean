/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Optics.Polarization.Bargmann
public import QuantumInfo.States.Pure.BargmannInvariant

/-!

# Jones vectors and two-component kets

The Jones and ket descriptions give the same Bargmann invariant for normalized light.

## i. Overview

A two-component ket represents a polarization state of unit intensity. Projection from one
state to another pairs the target with the source. Consequently the phase acquired around
the optical cycle agrees with the ket phase evaluated in reverse order.

## ii. Key results

- `bargmannInvariant_ofKet` identifies the optical and quantum three-state invariants.
- `pancharatnamPhase_ofKet` gives the optical phase in terms of `bargmannPhaseThree`.

## iii. Table of contents

- A. From kets to Jones vectors

## iv. References

- S. Pancharatnam, *Generalized theory of interference, and its applications*,
  Proc. Indian Acad. Sci. A **44** (1956), 247–262. [ref: pancharatnam1956]

-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Braket

namespace Optics.JonesVector

/-!

## A. From kets to Jones vectors

-/

/-- Interpret a two-component ket as a unit-intensity Jones vector in the same basis. -/
def ofKet (ψ : Ket (Fin 2)) : JonesVector := ⟨(WithLp.equiv 2 _).symm ψ.vec⟩

lemma inner_ofKet (ψ φ : Ket (Fin 2)) :
    ⟪ofKet ψ, ofKet φ⟫_ℂ = 〈ψ‖φ〉 := by
  simp only [inner_eq_val, ofKet, PiLp.inner_apply, Braket.dot, Bra.eq_conj]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply']
  rfl

/-- On unit-intensity inputs the Jones invariant agrees with the quantum invariant. -/
lemma bargmannInvariant_ofKet (ψ φ χ : Ket (Fin 2)) :
    bargmannInvariant (ofKet ψ) (ofKet φ) (ofKet χ) = bargmannInvariantThree ψ φ χ := by
  simp only [bargmannInvariant, inner_ofKet, bargmannInvariantThree]

/-- The order of the projections reverses the order of the overlaps in the ket phase. -/
lemma pancharatnamPhase_ofKet (ψ φ χ : Ket (Fin 2)) (h : bargmannInvariantThree ψ φ χ ≠ 0) :
    pancharatnamPhase (ofKet ψ) (ofKet φ) (ofKet χ) =
      some (bargmannPhaseThree χ φ ψ : Real.Angle) := by
  rw [pancharatnamPhase, bargmannInvariant_ofKet, ite_eq_right h, bargmannPhaseThree_reverse]
  rfl

end Optics.JonesVector
