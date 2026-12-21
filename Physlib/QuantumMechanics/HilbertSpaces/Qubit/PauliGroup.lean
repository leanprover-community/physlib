/-
Copyright (c) 2026 Samyak Rai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samyak Rai
-/
module

public import Mathlib.Data.ZMod.Basic
public import Physlib.QuantumMechanics.HilbertSpaces.Qubit.Gates.Pauli

/-!

# Single-qubit Pauli operators

## i. Overview

The single-qubit Pauli operators are the sixteen operators `i^p X^x Z^z` on the qubit Hilbert
space `Qubit`, where `p : ZMod 4` records the phase and `x` and `z` are bits. The phase
contributes the scalar `i^p`; a `1` in `x` contributes the Pauli gate `X`, a `1` in `z`
contributes `Z`, and both set give `Y` up to phase. This is `PauliGroup.single`. Every such
operator is unitary, `PauliGroup.single_mem_unitary`.

Two single-qubit Pauli operators commute exactly when their symplectic product is zero. The
symplectic product of two labels `(x, z)` and `(x', z')` is `z x' - x z'`, independent of the
phases. It is `PauliGroup.symplecticSingle`, and the commutation criterion is
`PauliGroup.single_commute_iff`.

## ii. Key results

- `PauliGroup.single` : the single-qubit Pauli operator `i^p X^x Z^z` as a bounded operator on
  `Qubit`.
- `PauliGroup.symplecticSingle` : the symplectic product of two single-qubit Pauli labels.
- `PauliGroup.single_commute_iff` : two single-qubit Pauli operators commute if and only if
  their symplectic product is zero.
- `PauliGroup.single_mem_unitary` : every single-qubit Pauli operator is unitary.

## iii. Table of contents

- A. The single-qubit Pauli operators
- B. The symplectic product and commutation
- C. Unitarity

## iv. References

* [Pauli group, Wikipedia](https://en.wikipedia.org/wiki/Pauli_group)
* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Section 4.2.

-/

@[expose] public section

open QuantumMechanics

namespace PauliGroup

/-!

## A. The single-qubit Pauli operators

-/

/-- The single-qubit Pauli operator `i^p X^x Z^z` as a bounded operator on `Qubit`, for phase
`p` and bits `x` and `z`. As `p : ZMod 4`, `x : ZMod 2`, and `z : ZMod 2` range over their
values, these are the sixteen single-qubit Pauli operators. -/
noncomputable def single (p : ZMod 4) (x z : ZMod 2) : 𝓑(Qubit) :=
  (Complex.I ^ p.val) • (Qubit.pauli 1 ^ x.val * Qubit.pauli 3 ^ z.val)

/-!

## B. The symplectic product and commutation

-/

/-- The symplectic product of two elements `(x, z)` and `(x', z')` of `(ℤ/2ℤ)²`:
`(x, z) ⊙ (x', z') = z x' - x z'`. The bits record the presence of an `X` and a `Z` factor, as
in `PauliGroup.single`. -/
def symplecticSingle (x z x' z' : ZMod 2) : ZMod 2 :=
  z * x' - x * z'

/-- Two single-qubit Pauli operators commute if and only if their symplectic product is
zero. -/
lemma single_commute_iff (p q : ZMod 4) (x z x' z' : ZMod 2) :
    Commute (single p x z) (single q x' z') ↔ symplecticSingle x z x' z' = 0 := by
  simp only [single]
  rw [Commute.smul_left_iff₀ (pow_ne_zero p.val Complex.I_ne_zero),
    Commute.smul_right_iff₀ (pow_ne_zero q.val Complex.I_ne_zero)]
  have hbits : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hval0 : (0 : ZMod 2).val = 0 := rfl
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have pauli_isUnit : ∀ μ : Fin 4, IsUnit (Qubit.pauli μ) := fun μ =>
    ⟨⟨Qubit.pauli μ, Qubit.pauli μ, Qubit.pauli_mul_self μ, Qubit.pauli_mul_self μ⟩, rfl⟩
  have not_commute_of_neg : ∀ {A B : 𝓑(Qubit)}, A * B = -(B * A) →
      IsUnit A → IsUnit B → ¬ Commute A B := by
    intro A B h hA hB hc
    have : Nontrivial Qubit :=
      Function.Injective.nontrivial FiniteHilbertSpace.linearEquivEuclidean.symm.injective
    have hAB : A * B = -(A * B) := by
      calc
        A * B = -(B * A) := h
        _ = -(A * B) := by rw [hc.eq]
    have h2 : (2 : ℂ) • (A * B) = 0 := by
      rw [@two_smul ℂ (𝓑(Qubit)) _ _ _ (A * B)]
      nth_rewrite 1 [hAB]
      rw [neg_add_cancel]
    exact (hA.mul hB).ne_zero (smul_eq_zero.mp h2 |>.resolve_left (by norm_num))
  have hXZ : Qubit.pauli 1 * Qubit.pauli 3 =
      -(Qubit.pauli 3 * Qubit.pauli 1) := by
    rw [Qubit.pauli_three_mul_pauli_one, neg_neg]
  have hXZX : (Qubit.pauli 1 * Qubit.pauli 3) * Qubit.pauli 1 =
      -(Qubit.pauli 1 * (Qubit.pauli 1 * Qubit.pauli 3)) := by
    rw [mul_assoc, Qubit.pauli_three_mul_pauli_one, mul_neg]
  have hZXZ : Qubit.pauli 3 * (Qubit.pauli 1 * Qubit.pauli 3) =
      -((Qubit.pauli 1 * Qubit.pauli 3) * Qubit.pauli 3) := by
    rw [← mul_assoc, Qubit.pauli_three_mul_pauli_one, neg_mul, mul_assoc]
  have not_commute_one_three : ¬ Commute (Qubit.pauli 1) (Qubit.pauli 3) :=
    not_commute_of_neg hXZ (pauli_isUnit 1) (pauli_isUnit 3)
  have not_commute_one_three' : ¬ Commute (Qubit.pauli 3) (Qubit.pauli 1) :=
    fun h => not_commute_one_three h.symm
  have not_commute_mul_one :
      ¬ Commute (Qubit.pauli 1 * Qubit.pauli 3) (Qubit.pauli 1) :=
    not_commute_of_neg hXZX ((pauli_isUnit 1).mul (pauli_isUnit 3)) (pauli_isUnit 1)
  have not_commute_mul_one' :
      ¬ Commute (Qubit.pauli 1) (Qubit.pauli 1 * Qubit.pauli 3) :=
    fun h => not_commute_mul_one h.symm
  have not_commute_three_mul :
      ¬ Commute (Qubit.pauli 3) (Qubit.pauli 1 * Qubit.pauli 3) :=
    not_commute_of_neg hZXZ (pauli_isUnit 3) ((pauli_isUnit 1).mul (pauli_isUnit 3))
  have not_commute_three_mul' :
      ¬ Commute (Qubit.pauli 1 * Qubit.pauli 3) (Qubit.pauli 3) :=
    fun h => not_commute_three_mul h.symm
  rcases hbits x with rfl | rfl <;>
    rcases hbits z with rfl | rfl <;>
    rcases hbits x' with rfl | rfl <;>
    rcases hbits z' with rfl | rfl <;>
    simp [hval0, hval1, pow_zero, pow_one, one_mul, mul_one, symplecticSingle,
      not_commute_one_three, not_commute_one_three', not_commute_mul_one,
      not_commute_mul_one', not_commute_three_mul, not_commute_three_mul']

/-!

## C. Unitarity

-/

/-- Every single-qubit Pauli operator is unitary. -/
lemma single_mem_unitary (p : ZMod 4) (x z : ZMod 2) :
    single p x z ∈ unitary 𝓑(Qubit) := by
  have hM : Qubit.pauli 1 ^ x.val * Qubit.pauli 3 ^ z.val ∈ unitary 𝓑(Qubit) :=
    mul_mem (pow_mem (Qubit.pauli_mem_unitary 1) x.val)
      (pow_mem (Qubit.pauli_mem_unitary 3) z.val)
  have hc : star (Complex.I ^ p.val : ℂ) * Complex.I ^ p.val = 1 := by
    have hp : p.val < 4 := ZMod.val_lt p
    interval_cases h : p.val <;> simp [pow_zero, pow_one, Complex.I_mul_I]
  rw [single, Unitary.mem_iff]
  constructor
  · rw [star_smul, smul_mul_smul_comm, hc, one_smul]
    exact hM.1
  · rw [star_smul, smul_mul_smul_comm, mul_comm (Complex.I ^ p.val), hc, one_smul]
    exact hM.2

end PauliGroup
