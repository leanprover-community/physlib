/-
Copyright (c) 2024 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Physlib.Relativity.LorentzAlgebra.Basic
public import Physlib.Relativity.LorentzGroup.Boosts.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Generators of the Lorentz algebra

Standard boost and rotation generators, the formal basis of `lorentzAlgebra`, its commutation
relations, and the tangent of a finite boost curve.

## i. Overview

This file defines the 6 standard generators of the Lorentz algebra `so(1,3)`:
- **Boost generators** `K₀, K₁, K₂`: Generate Lorentz transformations (velocity changes)
- **Rotation generators** `J₀, J₁, J₂`: Generate spatial rotations

These 6 generators are orthogonal under the matrix trace form `Tr(A B)` (with values `+2` on
boosts and `-2` on rotations), are linearly independent, and span `lorentzAlgebra`. They therefore
form a formal `Module.Basis (Fin 2 × Fin 3) ℝ lorentzAlgebra`, establishing that
`Module.finrank ℝ lorentzAlgebra = 6`.

- `boostGenerator i` (bundled as `boost i`): Infinitesimal boost in the `i`-th spatial direction.
  The native boost curve parametrized by rapidity has tangent `-boostGenerator i` at zero.
- `rotationGenerator i` (bundled as `rotation i`): Infinitesimal rotation about the `i`-th axis
  following the right-hand rule. Exponentiating this generator produces spatial rotations.

Each generator satisfies the Lorentz algebra condition `Aᵀ η = -η A`, where `η` is the
Minkowski metric with signature `(+,-,-,-)`. The boost generators are symmetric matrices with
non-zero entries only in the time-space block, while the rotation generators are antisymmetric
matrices acting only on spatial indices. In `lorentzAlgebra`, they satisfy the canonical `so(1,3)`
Lie bracket relations `[Jᵢ, Jᵢ₊₁] = Jᵢ₊₂`, `[Jᵢ, Kᵢ] = 0`, `[Jᵢ, Kᵢ₊₁] = Kᵢ₊₂`,
`[Jᵢ, Kᵢ₊₂] = -Kᵢ₊₁`, and `[Kᵢ, Kᵢ₊₁] = -Jᵢ₊₂` (indices modulo `3`).

## ii. Key results

- `boostGenerator_mem` and `rotationGenerator_mem`: the generators lie in the Lorentz algebra.
- `hasDerivAt_boost_tanh_zero`: the rapidity boost curve has tangent the negative boost generator.
- `basis`: the formal `Module.Basis (Fin 2 × Fin 3) ℝ lorentzAlgebra` formed by the 3 boost and
  3 rotation generators.
- `finrank_eq`: `Module.finrank ℝ lorentzAlgebra = 6`.
- `lie_rotation_rotation`, `lie_rotation_boost_self`, `lie_rotation_boost_succ`,
  `lie_rotation_boost_add_two`, `lie_boost_boost`: the `so(1,3)` commutation relations.

## iii. Table of contents

- A. Generator definitions
- B. Algebraic properties
- C. Rapidity derivatives
- D. Basis and dimension of the Lorentz algebra
  - D.1. Bundled generators and trace orthogonality
  - D.2. Linear independence, spanning, and the formal basis
- E. Lie bracket commutation relations

## iv. References

* Weinberg, The Quantum Theory of Fields, Vol 1, Section 2.7. [ref: weinberg_qft1]
* Peskin & Schroeder, An Introduction to QFT, Appendix A. [ref: peskin_schroeder_qft]
-/

@[expose] public section

open Matrix

namespace lorentzAlgebra

/-! ## A. Generator definitions -/

/-- The boost generator K_i in the Lorentz algebra so(1,3).

This matrix generates infinitesimal Lorentz boosts in the i-th spatial direction.
The matrix has non-zero entries only at positions (0, i+1) and (i+1, 0) with value 1,
where we use the index convention 0 = time, 1,2,3 = space.

## Properties
- Symmetric: K_iᵀ = K_i
- Traceless: tr(K_i) = 0
- Satisfies Lorentz algebra condition: K_iᵀ η = -η K_i

## Physical Meaning
The native boost curve `LorentzGroup.boost i (Real.tanh r)` has tangent `-K_i` at
rapidity zero, as proved by `hasDerivAt_boost_tanh_zero`.
-/
def boostGenerator (i : Fin 3) : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  fun μ ν =>
    if (μ = Sum.inl 0 ∧ ν = Sum.inr i) ∨ (μ = Sum.inr i ∧ ν = Sum.inl 0) then 1
    else 0

/-- The rotation generator J_i in the Lorentz algebra so(1,3).

This matrix generates infinitesimal rotations about the i-th axis following the right-hand rule.
The matrix acts only on spatial indices in the antisymmetric pattern characteristic of
angular momentum generators.

## Properties
- Antisymmetric: J_iᵀ = -J_i
- Traceless: tr(J_i) = 0
- Satisfies Lorentz algebra condition: J_iᵀ η = -η J_i

## Structure
- J_0 (rotation about x-axis) : Acts on (y,z) components
- J_1 (rotation about y-axis) : Acts on (z,x) components
- J_2 (rotation about z-axis) : Acts on (x,y) components

## Physical Meaning
Exponentiating θ·J_i produces a finite rotation by angle θ about axis i.
-/
def rotationGenerator (i : Fin 3) : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  fun μ ν =>
    match i with
    | 0 => if μ = Sum.inr 1 ∧ ν = Sum.inr 2 then -1
            else if μ = Sum.inr 2 ∧ ν = Sum.inr 1 then 1
            else 0
      | 1 => if μ = Sum.inr 0 ∧ ν = Sum.inr 2 then 1
            else if μ = Sum.inr 2 ∧ ν = Sum.inr 0 then -1
            else 0
      | 2 => if μ = Sum.inr 0 ∧ ν = Sum.inr 1 then -1
            else if μ = Sum.inr 1 ∧ ν = Sum.inr 0 then 1
            else 0

/-! ## B. Algebraic properties -/

/-- The boost generator K_i is in the Lorentz algebra. -/
lemma boostGenerator_mem (i : Fin 3) : boostGenerator i ∈ lorentzAlgebra := by
  rw [lorentzAlgebra.mem_iff]
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [boostGenerator, minkowskiMatrix.as_diagonal, mul_diagonal, diagonal_mul, neg_ite]

/-- The rotation generator J_i is in the Lorentz algebra. -/
lemma rotationGenerator_mem (i : Fin 3) : rotationGenerator i ∈ lorentzAlgebra := by
  rw [lorentzAlgebra.mem_iff]
  ext μ ν
  fin_cases i <;> fin_cases μ <;> fin_cases ν <;>
    simp [rotationGenerator, minkowskiMatrix.as_diagonal, mul_diagonal, diagonal_mul]

/-- The boost generators are symmetric. -/
@[simp]
lemma boostGenerator_transpose (i : Fin 3) :
    (boostGenerator i)ᵀ = boostGenerator i := by
  ext μ ν
  simp only [transpose_apply, boostGenerator, and_comm, or_comm]

/-- The boost generators are traceless. -/
@[simp]
lemma boostGenerator_trace (i : Fin 3) :
    Matrix.trace (boostGenerator i) = 0 := by
  simp [Matrix.trace, Matrix.diag, boostGenerator]

/-- The rotation generators are antisymmetric. -/
@[simp]
lemma rotationGenerator_transpose (i : Fin 3) :
    (rotationGenerator i)ᵀ = -rotationGenerator i := by
  ext μ ν
  fin_cases i <;> fin_cases μ <;> fin_cases ν <;> simp [rotationGenerator]

/-- The rotation generators are traceless. -/
@[simp]
lemma rotationGenerator_trace (i : Fin 3) :
    Matrix.trace (rotationGenerator i) = 0 := by
  have h := Matrix.trace_transpose (rotationGenerator i)
  rw [rotationGenerator_transpose, Matrix.trace_neg] at h
  exact eq_zero_of_neg_eq h

/-! ## C. Rapidity derivatives -/

/-- The tangent at zero of the finite boost curve parametrized by rapidity
is the negative of the named boost generator. -/
lemma hasDerivAt_boost_tanh_zero (i : Fin 3) :
    HasDerivAt (fun r : ℝ => (LorentzGroup.boost i (Real.tanh r) (Real.abs_tanh_lt_one r)).1)
      (-boostGenerator i) 0 := by
  have hcosh (r : ℝ) : Real.cosh r * Real.tanh r = Real.sinh r := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [ne_of_gt (Real.cosh_pos r)]
  apply hasDerivAt_pi.mpr
  intro μ
  apply hasDerivAt_pi.mpr
  intro ν
  fin_cases i <;> fin_cases μ <;> fin_cases ν <;>
    simp [LorentzGroup.boost, boostGenerator, LorentzGroup.γ_tanh, hcosh, neg_mul]
  all_goals first
    | simpa only [Real.sinh_zero] using Real.hasDerivAt_cosh 0
    | simpa only [Real.cosh_zero] using (Real.hasDerivAt_sinh 0).fun_neg
    | exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    | exact hasDerivAt_const (0 : ℝ) (1 : ℝ)

/-! ## D. Basis and dimension of the Lorentz algebra -/

/-! ### D.1. Bundled generators and trace orthogonality -/

/-- The boost generator `Kᵢ` bundled as an element of `lorentzAlgebra`. -/
def boost (i : Fin 3) : lorentzAlgebra :=
  ⟨boostGenerator i, boostGenerator_mem i⟩

/-- The underlying matrix of `boost i` is `boostGenerator i`. -/
@[simp]
lemma boost_val (i : Fin 3) : (boost i).1 = boostGenerator i := rfl

/-- The rotation generator `Jᵢ` bundled as an element of `lorentzAlgebra`. -/
def rotation (i : Fin 3) : lorentzAlgebra :=
  ⟨rotationGenerator i, rotationGenerator_mem i⟩

/-- The underlying matrix of `rotation i` is `rotationGenerator i`. -/
@[simp]
lemma rotation_val (i : Fin 3) : (rotation i).1 = rotationGenerator i := rfl

/-- The six standard generators of `lorentzAlgebra`, indexed by `Fin 2 × Fin 3`:
`(0, i)` indexes the boost generator `boost i` and `(1, i)` indexes the rotation
generator `rotation i`. -/
def generator (p : Fin 2 × Fin 3) : lorentzAlgebra :=
  match p.1 with
  | 0 => boost p.2
  | 1 => rotation p.2

/-- The `(0, i)` generator is `boost i`. -/
@[simp]
lemma generator_boost (i : Fin 3) : generator (0, i) = boost i := rfl

/-- The `(1, i)` generator is `rotation i`. -/
@[simp]
lemma generator_rotation (i : Fin 3) : generator (1, i) = rotation i := rfl

/-- Trace orthogonality of boost generators: `Tr(Kᵢ Kⱼ) = 2 δᵢⱼ`. -/
lemma trace_boostGenerator_mul_boostGenerator (i j : Fin 3) :
    Matrix.trace (boostGenerator i * boostGenerator j) = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, boostGenerator, Fin.sum_univ_three] <;>
    norm_num

/-- Trace orthogonality of rotation generators: `Tr(Jᵢ Jⱼ) = -2 δᵢⱼ`. -/
lemma trace_rotationGenerator_mul_rotationGenerator (i j : Fin 3) :
    Matrix.trace (rotationGenerator i * rotationGenerator j) = if i = j then -2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, rotationGenerator, Fin.sum_univ_three] <;>
    norm_num

/-- Boost and rotation generators are orthogonal under the matrix trace: `Tr(Kᵢ Jⱼ) = 0`. -/
lemma trace_boostGenerator_mul_rotationGenerator (i j : Fin 3) :
    Matrix.trace (boostGenerator i * rotationGenerator j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, boostGenerator, rotationGenerator,
      Fin.sum_univ_three]

/-- Rotation and boost generators are orthogonal under the matrix trace: `Tr(Jᵢ Kⱼ) = 0`. -/
lemma trace_rotationGenerator_mul_boostGenerator (i j : Fin 3) :
    Matrix.trace (rotationGenerator i * boostGenerator j) = 0 := by
  rw [Matrix.trace_mul_comm, trace_boostGenerator_mul_rotationGenerator]

/-! ### D.2. Linear independence, spanning, and the formal basis -/

/-- Every element of `lorentzAlgebra` expands explicitly in the six boost and rotation
generators, with boost coefficients `A_{0, i}` and rotation coefficients `A_{i+2, i+1}`
(spatial indices modulo `3`). -/
lemma eq_sum_generators (A : lorentzAlgebra) :
    A = ∑ i : Fin 3, A.1 (Sum.inl 0) (Sum.inr i) • boost i +
      ∑ i : Fin 3, A.1 (Sum.inr (i + 2)) (Sum.inr (i + 1)) • rotation i := by
  apply Subtype.ext
  ext μ ν
  have hdiag := diag_comp A
  have htime := time_comps A
  have h01 := space_comps A 0 1
  have h12 := space_comps A 1 2
  have h20 := space_comps A 2 0
  simp only [AddMemClass.coe_add, SetLike.val_smul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, boost_val, rotation_val,
    Fin.sum_univ_three]
  fin_cases μ <;> fin_cases ν <;>
    simp [boostGenerator, rotationGenerator, hdiag, htime, h01, h12, h20]

/-- The six standard generators of `lorentzAlgebra` are linearly independent over `ℝ`. -/
lemma linearIndependent_generator : LinearIndependent ℝ generator := by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have hmat : (∑ q : Fin 2 × Fin 3, c q • (generator q).1) = 0 := by
    simpa [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using congrArg Subtype.val hc
  rcases p with ⟨k, i⟩
  fin_cases k
  · have h := congrArg (fun M => Matrix.trace (boostGenerator i * M)) hmat
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, generator_boost, generator_rotation,
      boost_val, rotation_val, mul_add, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_zero,
      trace_boostGenerator_mul_boostGenerator, trace_boostGenerator_mul_rotationGenerator,
      smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero, add_zero] at h
    simpa using (mul_eq_zero.mp h).resolve_right two_ne_zero
  · have h := congrArg (fun M => Matrix.trace (rotationGenerator i * M)) hmat
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, generator_boost, generator_rotation,
      boost_val, rotation_val, mul_add, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_zero,
      trace_rotationGenerator_mul_boostGenerator, trace_rotationGenerator_mul_rotationGenerator,
      smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero, zero_add] at h
    simpa using (mul_eq_zero.mp h).resolve_right (by norm_num)

/-- The six standard generators span `lorentzAlgebra`. -/
lemma span_generator_eq_top : Submodule.span ℝ (Set.range generator) = ⊤ := by
  rw [eq_top_iff]
  intro A _
  rw [eq_sum_generators A]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_)
    (Submodule.sum_mem _ fun i _ => ?_)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0, i), rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1, i), rfl⟩)

/-- The formal basis of `lorentzAlgebra` over `ℝ` formed by the three boost generators
`boost i` (at index `(0, i)`) and three rotation generators `rotation i` (at index `(1, i)`). -/
noncomputable def basis : Module.Basis (Fin 2 × Fin 3) ℝ lorentzAlgebra :=
  Module.Basis.mk linearIndependent_generator span_generator_eq_top.ge

/-- Evaluating `basis` at `p` returns `generator p`. -/
@[simp]
lemma basis_apply (p : Fin 2 × Fin 3) : basis p = generator p := by
  simp [basis]

/-- The `(0, i)` basis vector is the boost generator `boost i`. -/
lemma basis_boost (i : Fin 3) : basis (0, i) = boost i := by
  simp [basis]

/-- The `(1, i)` basis vector is the rotation generator `rotation i`. -/
lemma basis_rotation (i : Fin 3) : basis (1, i) = rotation i := by
  simp [basis]

/-- The boost coordinate of `A : lorentzAlgebra` in `basis` is the matrix entry `A_{0, i}`. -/
lemma basis_repr_boost (A : lorentzAlgebra) (i : Fin 3) :
    basis.repr A (0, i) = A.1 (Sum.inl 0) (Sum.inr i) := by
  have h := congrArg (FunLike.evalLinearMap ℝ _ (0, i) ∘ₗ basis.repr.toLinearMap)
    (eq_sum_generators A)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply,
    map_add, map_sum, map_smul, smul_eq_mul, ← basis_boost, ← basis_rotation,
    Module.Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq, zero_ne_one, false_and, ↓reduceIte,
    mul_zero, Finset.sum_const_zero, add_zero, true_and, mul_ite, mul_one, Finset.sum_ite_eq,
    Finset.mem_univ] at h
  exact h

/-- The rotation coordinate of `A : lorentzAlgebra` in `basis` is the matrix entry
`A_{i+2, i+1}` (spatial indices modulo `3`). -/
lemma basis_repr_rotation (A : lorentzAlgebra) (i : Fin 3) :
    basis.repr A (1, i) = A.1 (Sum.inr (i + 2)) (Sum.inr (i + 1)) := by
  have h := congrArg (FunLike.evalLinearMap ℝ _ (1, i) ∘ₗ basis.repr.toLinearMap)
    (eq_sum_generators A)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, FunLike.evalLinearMap_apply,
    map_add, map_sum, map_smul, smul_eq_mul, ← basis_boost, ← basis_rotation,
    Module.Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq, one_ne_zero, false_and, ↓reduceIte,
    mul_zero, Finset.sum_const_zero, zero_add, true_and, mul_ite, mul_one, Finset.sum_ite_eq,
    Finset.mem_univ] at h
  exact h

/-- The Lorentz algebra `so(1,3)` has real dimension `6`. -/
lemma finrank_eq : Module.finrank ℝ lorentzAlgebra = 6 := by
  rw [Module.finrank_eq_card_basis basis]
  decide

/-! ## E. Lie bracket commutation relations -/

/-- The rotation generators satisfy the `so(3)` commutation relations
`[Jᵢ, Jᵢ₊₁] = Jᵢ₊₂` (indices modulo `3`). -/
lemma lie_rotation_rotation (i : Fin 3) :
    ⁅rotation i, rotation (i + 1)⁆ = rotation (i + 2) := by
  apply Subtype.ext
  ext μ ν
  fin_cases i <;> fin_cases μ <;> fin_cases ν <;>
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, rotationGenerator]

/-- A rotation generator commutes with the boost generator along the same axis:
`[Jᵢ, Kᵢ] = 0`. -/
lemma lie_rotation_boost_self (i : Fin 3) :
    ⁅rotation i, boost i⁆ = 0 := by
  apply Subtype.ext
  ext μ ν
  fin_cases i <;> fin_cases μ <;> fin_cases ν <;>
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, rotationGenerator,
      boostGenerator]

/-- Boost generators transform as a spatial vector under rotations:
`[Jᵢ, Kᵢ₊₁] = Kᵢ₊₂` (indices modulo `3`). -/
lemma lie_rotation_boost_succ (i : Fin 3) :
    ⁅rotation i, boost (i + 1)⁆ = boost (i + 2) := by
  apply Subtype.ext
  ext μ ν
  fin_cases i <;> fin_cases μ <;> fin_cases ν <;>
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, rotationGenerator,
      boostGenerator]

/-- Boost generators transform as a spatial vector under rotations:
`[Jᵢ, Kᵢ₊₂] = -Kᵢ₊₁` (indices modulo `3`). -/
lemma lie_rotation_boost_add_two (i : Fin 3) :
    ⁅rotation i, boost (i + 2)⁆ = -boost (i + 1) := by
  apply Subtype.ext
  ext μ ν
  fin_cases i <;> fin_cases μ <;> fin_cases ν <;>
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, rotationGenerator,
      boostGenerator]

/-- The commutator of two distinct boost generators is a negative rotation generator:
`[Kᵢ, Kᵢ₊₁] = -Jᵢ₊₂` (indices modulo `3`). -/
lemma lie_boost_boost (i : Fin 3) :
    ⁅boost i, boost (i + 1)⁆ = -rotation (i + 2) := by
  apply Subtype.ext
  ext μ ν
  fin_cases i <;> fin_cases μ <;> fin_cases ν <;>
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, rotationGenerator,
      boostGenerator]

end lorentzAlgebra
