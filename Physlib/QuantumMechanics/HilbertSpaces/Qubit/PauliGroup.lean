/-
Copyright (c) 2026 Samyak Rai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samyak Rai
-/
module

public import Mathlib.Data.ZMod.Basic
public import Physlib.QuantumMechanics.HilbertSpaces.Qubit.Gates.Pauli

/-!

# The single-qubit Pauli group

## i. Overview

The single-qubit Pauli group is the subgroup `PauliGroup` of `unitary 𝓑(Qubit)` consisting of
the sixteen single-qubit Pauli operators `i^p X^x Z^z`. Here `p : ZMod 4` records the phase,
contributing the scalar `i^p`, and the bits `x` and `z` are in `ZMod 2`: a `1` in `x`
contributes the Pauli gate `X`, a `1` in `z` contributes `Z`, and both set give `Y` up to
phase. The underlying operator is `PauliGroup.single`, and its unitary lift is
`PauliGroup.singleUnitary`.

Products and inverses of single-qubit Pauli operators stay in this family. The multiplication
law `PauliGroup.single_mul` acquires the phase shift `2 z x'` from moving an `X` past a `Z`.
Together with unitarity this shows that the single-qubit Pauli operators form a subgroup, with
element multiplication law `PauliGroup.singleUnitary_mul` and inverse
`PauliGroup.singleUnitary_inv`.

Two single-qubit Pauli operators commute exactly when their symplectic product is zero. The
symplectic product of two labels `(x, z)` and `(x', z')` is `z x' - x z'`, independent of the
phases. It is `PauliGroup.symplecticSingle`, and the commutation criterion is
`PauliGroup.single_commute_iff`.

## ii. Key results

- `PauliGroup` : the single-qubit Pauli group as a subgroup of `unitary 𝓑(Qubit)`.
- `PauliGroup.single` : the single-qubit Pauli operator `i^p X^x Z^z` as a bounded operator on
  `Qubit`.
- `PauliGroup.single_mem_unitary` : every single-qubit Pauli operator is unitary.
- `PauliGroup.singleUnitary` : the single-qubit Pauli operator as an element of
  `unitary 𝓑(Qubit)`.
- `PauliGroup.singleUnitary_mem` : every single-qubit Pauli operator lies in `PauliGroup`.
- `PauliGroup.mem_iff` : membership in `PauliGroup` characterized by the single-qubit Pauli
  labels.
- `PauliGroup.single_mul` : the product of two single-qubit Pauli operators is another
  single-qubit Pauli operator.
- `PauliGroup.singleUnitary_mul` and `PauliGroup.singleUnitary_inv` : multiplication and inverse
  laws for elements of the Pauli group.
- `PauliGroup.symplecticSingle` : the symplectic product of two single-qubit Pauli labels.
- `PauliGroup.single_commute_iff` : two single-qubit Pauli operators commute if and only if
  their symplectic product is zero.
- `PauliGroup.commute_iff_of_mem` : the same commutation criterion for elements of the Pauli
  group.

## iii. Table of contents

- A. The single-qubit Pauli operators
- B. Products and inverses
- C. The single-qubit Pauli group
- D. The symplectic product and commutation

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

/-!

## B. Products and inverses

-/

/-- The phase-label shift `2 (z x')` in `ZMod 4` accompanying a product of two single-qubit
Pauli labels with bits `z` and `x'`. -/
def phaseShift (a : ZMod 2) : ZMod 4 :=
  (2 * a.val : ℕ)

/-- The product of two single-qubit Pauli operators is another single-qubit Pauli operator:
`(i^p X^x Z^z)(i^q X^{x'} Z^{z'}) =
i^{p + q + 2 z x'} X^{x + x'} Z^{z + z'}`. -/
lemma single_mul (p q : ZMod 4) (x z x' z' : ZMod 2) :
    single p x z * single q x' z' =
      single (p + q + phaseShift (z * x')) (x + x') (z + z') := by
  have hI : Complex.I ^ (p + q + phaseShift (z * x')).val =
      Complex.I ^ p.val * Complex.I ^ q.val * (-1) ^ (z * x').val := by
    have hval : ((p + q + phaseShift (z * x')).val : ZMod 4) =
        ((p.val + q.val + 2 * (z * x').val : ℕ) : ZMod 4) := by
      rw [ZMod.natCast_zmod_val]
      simp only [phaseShift, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        ZMod.natCast_zmod_val]
    have hmod : (p + q + phaseShift (z * x')).val ≡
        p.val + q.val + 2 * (z * x').val [MOD 4] :=
      (ZMod.natCast_eq_natCast_iff _ _ 4).mp hval
    calc
      Complex.I ^ (p + q + phaseShift (z * x')).val
          = Complex.I ^ (p.val + q.val + 2 * (z * x').val) :=
            pow_eq_pow_of_modEq hmod Complex.I_pow_four
      _ = Complex.I ^ p.val * Complex.I ^ q.val * (-1) ^ (z * x').val := by
        rw [pow_add, pow_add, pow_mul, Complex.I_sq]
  have hword :
      Qubit.pauli 1 ^ x.val * Qubit.pauli 3 ^ z.val *
          (Qubit.pauli 1 ^ x'.val * Qubit.pauli 3 ^ z'.val) =
        ((-1) ^ (z * x').val : ℂ) •
          (Qubit.pauli 1 ^ (x + x').val * Qubit.pauli 3 ^ (z + z').val) := by
    have hbits : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have hval0 : (0 : ZMod 2).val = 0 := rfl
    have hval1 : (1 : ZMod 2).val = 1 := rfl
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    have hneg : ∀ A : 𝓑(Qubit), (-1 : ℂ) • A = -A := fun A => neg_one_smul ℂ A
    rcases hbits x with rfl | rfl <;>
      rcases hbits z with rfl | rfl <;>
      rcases hbits x' with rfl | rfl <;>
      rcases hbits z' with rfl | rfl <;>
      simp [hval0, hval1, h11, pow_zero, pow_one, Qubit.pauli_mul_self,
        Qubit.pauli_three_mul_pauli_one, mul_assoc, hneg]
    all_goals
      simp [← mul_assoc, Qubit.pauli_mul_self, Qubit.pauli_three_mul_pauli_one]
    simp [mul_assoc, Qubit.pauli_mul_self]
  simp only [single]
  rw [smul_mul_smul_comm, hword, smul_smul, ← hI]

/-- The identity operator is the single-qubit Pauli operator with trivial label. -/
lemma single_one : single 0 0 0 = 1 := by
  simp [single]

/-- The right inverse of a single-qubit Pauli operator is again a single-qubit Pauli
operator. -/
lemma single_mul_inv (p : ZMod 4) (x z : ZMod 2) :
    single p x z * single (-(p + phaseShift (z * x))) x z = 1 := by
  rw [single_mul]
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  simp [h2, single_one]

/-- The left inverse of a single-qubit Pauli operator is again a single-qubit Pauli
operator. -/
lemma single_inv_mul (p : ZMod 4) (x z : ZMod 2) :
    single (-(p + phaseShift (z * x))) x z * single p x z = 1 := by
  rw [single_mul]
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  simp [h2, single_one]

/-- A single-qubit Pauli operator as an element of `unitary 𝓑(Qubit)`. -/
noncomputable def singleUnitary (p : ZMod 4) (x z : ZMod 2) : unitary 𝓑(Qubit) :=
  ⟨single p x z, single_mem_unitary p x z⟩

@[simp]
lemma coe_singleUnitary (p : ZMod 4) (x z : ZMod 2) :
    (singleUnitary p x z : 𝓑(Qubit)) = single p x z := rfl

/-- The product law in `unitary 𝓑(Qubit)` for single-qubit Pauli operators. -/
lemma singleUnitary_mul (p q : ZMod 4) (x z x' z' : ZMod 2) :
    singleUnitary p x z * singleUnitary q x' z' =
      singleUnitary (p + q + phaseShift (z * x')) (x + x') (z + z') := by
  apply Subtype.ext
  rw [Submonoid.coe_mul]
  exact single_mul p q x z x' z'

/-- The identity of `unitary 𝓑(Qubit)` is the single-qubit Pauli operator with trivial
label. -/
lemma singleUnitary_one : singleUnitary 0 0 0 = 1 := by
  apply Subtype.ext
  exact single_one

/-- The inverse of a single-qubit Pauli operator in `unitary 𝓑(Qubit)` is again a
single-qubit Pauli operator. -/
lemma singleUnitary_inv (p : ZMod 4) (x z : ZMod 2) :
    (singleUnitary p x z)⁻¹ = singleUnitary (-(p + phaseShift (z * x))) x z := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  rw [Submonoid.coe_mul, OneMemClass.coe_one]
  exact single_mul_inv p x z

/-!

## C. The single-qubit Pauli group

-/

end PauliGroup

/-- The single-qubit Pauli group: the subgroup of `unitary 𝓑(Qubit)` consisting of the sixteen
single-qubit Pauli operators `i^p X^x Z^z`. -/
noncomputable def PauliGroup : Subgroup (unitary 𝓑(Qubit)) where
  carrier := Set.range fun k : ZMod 4 × ZMod 2 × ZMod 2 =>
    PauliGroup.singleUnitary k.1 k.2.1 k.2.2
  one_mem' := by
    refine ⟨(0, 0, 0), ?_⟩
    apply Subtype.ext
    exact PauliGroup.single_one
  mul_mem' := by
    rintro _ _ ⟨⟨p, x, z⟩, rfl⟩ ⟨⟨q, x', z'⟩, rfl⟩
    refine ⟨(p + q + PauliGroup.phaseShift (z * x'), x + x', z + z'), ?_⟩
    apply Subtype.ext
    rw [Submonoid.coe_mul]
    exact (PauliGroup.single_mul p q x z x' z').symm
  inv_mem' := by
    rintro _ ⟨⟨p, x, z⟩, rfl⟩
    refine ⟨(-(p + PauliGroup.phaseShift (z * x)), x, z), ?_⟩
    apply eq_inv_of_mul_eq_one_right
    apply Subtype.ext
    rw [Submonoid.coe_mul, OneMemClass.coe_one]
    exact PauliGroup.single_mul_inv p x z

namespace PauliGroup

/-- A unitary operator lies in `PauliGroup` if and only if its underlying operator is a
single-qubit Pauli operator `single p x z`. -/
lemma mem_iff {U : unitary 𝓑(Qubit)} :
    U ∈ PauliGroup ↔ ∃ p x z, (U : 𝓑(Qubit)) = single p x z := by
  constructor
  · rintro ⟨⟨p, x, z⟩, rfl⟩
    exact ⟨p, x, z, rfl⟩
  · rintro ⟨p, x, z, h⟩
    refine ⟨(p, x, z), ?_⟩
    apply Subtype.ext
    exact h.symm

/-- Every single-qubit Pauli operator, viewed as a unitary, lies in the Pauli group. -/
lemma singleUnitary_mem (p : ZMod 4) (x z : ZMod 2) :
    singleUnitary p x z ∈ PauliGroup :=
  mem_iff.mpr ⟨p, x, z, rfl⟩

/-!

## D. The symplectic product and commutation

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
    ⟨⟨Qubit.pauli μ, Qubit.pauli μ, Qubit.pauli_mul_self μ, Qubit.pauli_mul_self μ⟩,
      rfl⟩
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

/-- Two single-qubit Pauli elements of the Pauli group commute if and only if their
symplectic product is zero. -/
lemma singleUnitary_commute_iff (p q : ZMod 4) (x z x' z' : ZMod 2) :
    Commute (singleUnitary p x z) (singleUnitary q x' z') ↔
      symplecticSingle x z x' z' = 0 := by
  rw [← single_commute_iff p q x z x' z']
  constructor
  · intro h
    have h' : Commute (singleUnitary p x z : 𝓑(Qubit))
        (singleUnitary q x' z' : 𝓑(Qubit)) :=
      h.map (Submonoid.subtype (unitary 𝓑(Qubit)))
    simpa [coe_singleUnitary] using h'
  · intro h
    apply Subtype.ext
    change single p x z * single q x' z' = single q x' z' * single p x z
    exact h

/-- Two elements of the single-qubit Pauli group commute if and only if they have labels
whose symplectic product is zero. -/
lemma commute_iff_of_mem {U V : unitary 𝓑(Qubit)} (hU : U ∈ PauliGroup)
    (hV : V ∈ PauliGroup) :
    Commute U V ↔ ∃ p q x z x' z',
      U = singleUnitary p x z ∧ V = singleUnitary q x' z' ∧
        symplecticSingle x z x' z' = 0 := by
  constructor
  · intro h
    obtain ⟨p, x, z, hU'⟩ := mem_iff.mp hU
    obtain ⟨q, x', z', hV'⟩ := mem_iff.mp hV
    refine ⟨p, q, x, z, x', z', ?_, ?_, ?_⟩
    · exact Subtype.ext hU'
    · exact Subtype.ext hV'
    · have hcomm : Commute (U : 𝓑(Qubit)) (V : 𝓑(Qubit)) :=
        h.map (Submonoid.subtype (unitary 𝓑(Qubit)))
      rw [hU', hV'] at hcomm
      exact (single_commute_iff p q x z x' z').mp hcomm
  · rintro ⟨p, q, x, z, x', z', rfl, rfl, h⟩
    apply Subtype.ext
    change single p x z * single q x' z' = single q x' z' * single p x z
    exact (single_commute_iff p q x z x' z').mpr h

end PauliGroup
