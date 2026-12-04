/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.QuantumMarkovSemigroups.UCPExponential

import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Bounded Christensen–Evans generators

A self-adjoint Hamiltonian and a completely positive jump map generate unital completely positive
dynamics.

## i. Overview

A bounded Hamiltonian and a completely positive jump map give a generator on a unital
C⋆-algebra. The two multiplication terms enforce unitality of the evolution.

Adapted from `archive/unbounded-alpha-public/.../OperatorAlgebra/Dynamics/ChristensenEvans/P2.lean`
and `archive/unbounded-alpha-public/.../OperatorAlgebra/Dynamics/Lindblad.lean` at `6bdd7cb48`.

## ii. Key results

* `ContinuousLinearMap.christensenEvansGenerator_apply` gives the Hamiltonian and jump formula.
* `ContinuousLinearMap.ucp_semigroup_of_christensenEvans` exponentiates that formula.
* `ContinuousLinearMap.ucp_semigroup_of_christensenEvans_restriction` handles coefficients
  in a larger algebra when the generator leaves the represented algebra invariant.

## iii. Table of contents

- A. Christensen–Evans formula
- B. Semigroup generation from the formula
- C. Restriction to a faithfully represented algebra

## iv. References

E. Christensen and D. E. Evans, *Cohomology of operator algebras and quantum dynamical
semigroups*, J. London Math. Soc. (2) 20 (1979), 358–368.
-/

@[expose] public section

open NormedSpace
open scoped CStarAlgebra

namespace ContinuousLinearMap

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-! ## A. Christensen–Evans formula -/

/-- The coefficient of left multiplication in the Christensen–Evans generator. -/
noncomputable def christensenEvansCoefficient (H : selfAdjoint A) (J : A →L[ℂ] A) : A :=
  Complex.I • (H : A) - (1 / 2 : ℝ) • J 1

/-- A bounded Christensen–Evans generator with Hamiltonian `H` and jump map `J`. -/
noncomputable def christensenEvansGenerator (H : selfAdjoint A) (J : A →L[ℂ] A) : A →L[ℂ] A :=
  let K := christensenEvansCoefficient H J
  J + mul ℂ A K + (mul ℂ A).flip (star K)

omit [PartialOrder A] [StarOrderedRing A] in
lemma christensenEvansGenerator_apply_of_coefficient (H : selfAdjoint A) (J : A →L[ℂ] A) (a : A) :
    christensenEvansGenerator H J a =
      J a + christensenEvansCoefficient H J * a + a * star (christensenEvansCoefficient H J) :=
  rfl

/-- The Christensen–Evans generator is the jump term plus the Hamiltonian commutator
and the normalization anticommutator. -/
lemma christensenEvansGenerator_apply (H : selfAdjoint A) {J : A →L[ℂ] A}
    (hJ : J.IsCompletelyPositive) (a : A) :
    christensenEvansGenerator H J a =
      Complex.I • ((H : A) * a - a * (H : A)) + J a -
        (1 / 2 : ℝ) • (J 1 * a + a * J 1) := by
  have hJone : star (J 1) = J 1 := by
    simpa using (map_star hJ.toCompletelyPositiveMap (1 : A)).symm
  rw [christensenEvansGenerator_apply_of_coefficient, christensenEvansCoefficient]
  simp only [star_sub, star_smul, H.prop.star_eq, hJone, star_trivial, Complex.star_def,
    Complex.conj_I, neg_smul, mul_neg, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    smul_sub, smul_add]
  abel

/-! ## B. Semigroup generation from the formula -/

omit [PartialOrder A] [StarOrderedRing A] in
private lemma sum_sandwich_left_mul_eq_zero (n : ℕ) (a b : Fin n → A)
    (h : (∑ i, a i * b i) = 0) (K : A) :
    (∑ i, ∑ j, star (b i) * (K * (star (a i) * a j)) * b j) = 0 := by
  simp only [mul_assoc, ← Finset.mul_sum, h, mul_zero, Finset.sum_const_zero]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma sum_sandwich_right_mul_eq_zero (n : ℕ) (a b : Fin n → A)
    (h : (∑ i, a i * b i) = 0) (K : A) :
    (∑ i, ∑ j, star (b i) * (star (a i) * a j * K) * b j) = 0 := by
  have hs : (∑ i, star (b i) * star (a i)) = 0 := by
    simpa [star_sum, star_mul] using congrArg star h
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, hs, zero_mul, Finset.sum_const_zero]

/-- Adding left and right multiplier terms to a completely positive map preserves
conditional complete positivity. -/
lemma IsCompletelyPositive.isConditionallyCompletelyPositive_add_mul {J : A →L[ℂ] A}
    (hJ : J.IsCompletelyPositive) (K N : A) :
    (J + mul ℂ A K + (mul ℂ A).flip N).IsConditionallyCompletelyPositive := by
  intro n a b hab
  simp only [add_apply, mul_apply', flip_apply, add_mul, mul_add, Finset.sum_add_distrib,
    sum_sandwich_left_mul_eq_zero n a b hab K, sum_sandwich_right_mul_eq_zero n a b hab N,
    add_zero]
  exact hJ.sum_star_mul_apply_star_mul_nonneg n a b

private lemma christensenEvans_generator_conditions (H : selfAdjoint A) {J : A →L[ℂ] A}
    (hJ : J.IsCompletelyPositive) :
    let L := christensenEvansGenerator H J
    L 1 = 0 ∧ (∀ a, L (star a) = star (L a)) ∧ L.IsConditionallyCompletelyPositive := by
  let L := christensenEvansGenerator H J
  have hunit : L 1 = 0 := by
    rw [christensenEvansGenerator_apply H hJ]
    have hh : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    simp only [mul_one, one_mul, sub_self, smul_zero, zero_add, smul_add, ← add_smul, hh, one_smul]
  have hstar (a : A) : L (star a) = star (L a) := by
    have hJstar : J (star a) = star (J a) := map_star hJ.toCompletelyPositiveMap a
    simp only [L, christensenEvansGenerator_apply_of_coefficient, star_add, star_mul, star_star,
      hJstar]
    abel
  exact ⟨hunit, hstar, hJ.isConditionallyCompletelyPositive_add_mul _ _⟩

/-- A self-adjoint Hamiltonian and a completely positive jump map produce a
norm-continuous semigroup of unital completely positive maps. -/
lemma ucp_semigroup_of_christensenEvans (H : selfAdjoint A) {J : A →L[ℂ] A}
    (hJ : J.IsCompletelyPositive) :
    let L := christensenEvansGenerator H J
    Continuous (fun t : ℝ => exp (t • L)) ∧
      exp ((0 : ℝ) • L) = 1 ∧
      (∀ s t : ℝ, exp ((s + t) • L) = exp (s • L) * exp (t • L)) ∧
      (∀ t : ℝ, 0 ≤ t → exp (t • L) 1 = 1 ∧ (exp (t • L)).IsCompletelyPositive) := by
  obtain ⟨hunit, hstar, hccp⟩ := christensenEvans_generator_conditions H hJ
  exact ucp_semigroup_of_generator _ hunit hstar hccp

/-! ## C. Restriction to a faithfully represented algebra -/

/-- Christensen–Evans data may lie in a larger C⋆-algebra. If the associated bounded
generator restricts along a faithful unital representation then its restriction
generates a norm-continuous UCP semigroup on the represented algebra. -/
lemma ucp_semigroup_of_christensenEvans_restriction
    {M : Type*} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    (ι : A →⋆ₐ[ℂ] M) (hι : Function.Injective ι)
    (H : selfAdjoint M) {J : M →L[ℂ] M} (hJ : J.IsCompletelyPositive)
    (L : A →L[ℂ] A) (hrestrict : ∀ a, ι (L a) = christensenEvansGenerator H J (ι a)) :
    Continuous (fun t : ℝ => exp (t • L)) ∧
      exp ((0 : ℝ) • L) = 1 ∧
      (∀ s t : ℝ, exp ((s + t) • L) = exp (s • L) * exp (t • L)) ∧
      (∀ t : ℝ, 0 ≤ t → exp (t • L) 1 = 1 ∧ (exp (t • L)).IsCompletelyPositive) := by
  obtain ⟨hunit, hstar, hccp⟩ := christensenEvans_generator_conditions H hJ
  apply ucp_semigroup_of_generator L
  · apply hι
    simpa only [hrestrict, map_one, map_zero] using hunit
  · intro a
    apply hι
    simpa only [hrestrict, map_star] using hstar (ι a)
  · intro n a b hab
    apply (NonUnitalStarAlgHom.map_le_map_iff ι hι).mp
    have hab' : (∑ i, ι (a i) * ι (b i)) = 0 := by
      simpa only [map_sum, map_mul, map_zero] using congrArg ι hab
    simpa only [map_sum, map_mul, map_star, map_zero, hrestrict, Function.comp_apply] using
      hccp n (ι ∘ a) (ι ∘ b) hab'

end ContinuousLinearMap
