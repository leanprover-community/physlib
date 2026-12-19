/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PhyslibAlpha.Mathematics.ForMathlib.Algebra.Lie.Classical
public import PhyslibAlpha.Mathematics.ForMathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.Analysis.Matrix.Normed

/-!
# The indefinite orthogonal group `O(p, q)`

`Matrix.indefiniteOrthogonalGroup p q R` is the group of matrices `A` indexed by `p ⊕ q` with
`Aᵀ η A = η`, where `η = LieAlgebra.Orthogonal.indefiniteDiagonal p q R` is diagonal with `p`
entries `1` and `q` entries `-1`: the isometries of the form `x₁y₁ + ⋯ + xₚyₚ − ⋯` of signature
`(p, q)`. It is a `Submonoid` of matrices, beside `Matrix.orthogonalGroup` (`q` empty) and in the
pattern of `Matrix.symplecticGroup`; the inverse is `η Aᵀ η`, so no field is needed. The group
acts on `R^{p+q}` preserving the form, so it carries the pseudospheres `{x | ⟪x, x⟫ = c}` to
themselves; `O(1, 3)` is the Lorentz group. The exponential maps Mathlib's Lie algebra
`LieAlgebra.Orthogonal.so' p q R` of `η`-skew-adjoint matrices into the group
(`Matrix.exp_mem_indefiniteOrthogonalGroup`).

## i. Overview

Over a topological ring the group is closed in `Matrix (p ⊕ q) (p ⊕ q) R` and a topological
group; over `ℝ` it is locally compact, second countable and metrizable, and its identity
component lies in the special part `SO(p, q)` (determinant `1`).

* `Matrix.indefiniteOrthogonalGroup p q R`: the group `O(p, q)` over `R`.
* `Matrix.specialIndefiniteOrthogonalGroup p q R`: its subgroup `SO(p, q)` of determinant `1`.

## ii. Key results

* `Matrix.mem_indefiniteOrthogonalGroup_iff`, `Matrix.mem_indefiniteOrthogonalGroup_iff'`
  (`A η Aᵀ = η`), `Matrix.transpose_mem_indefiniteOrthogonalGroup_iff`.
* `Matrix.IndefiniteOrthogonalGroup.coe_inv` (`A⁻¹ = η Aᵀ η` in the group) and
  `Matrix.inv_eq_of_mem_indefiniteOrthogonalGroup` (the same for the matrix inverse).
* `Matrix.det_mul_self_of_mem_indefiniteOrthogonalGroup`, and
  `Matrix.det_eq_one_or_neg_one_of_mem_indefiniteOrthogonalGroup` over a domain.
* `Matrix.mem_indefiniteOrthogonalGroup_iff_dotProduct`: `O(p, q)` is the isometry group of
  `⟪x, y⟫ = x ⬝ᵥ η y`; `Matrix.IndefiniteOrthogonalGroup.dotProduct_indefiniteDiagonal_mulVec_smul`
  for its action on `R^{p+q}`.
* `LinearMap.toMatrix_mem_indefiniteOrthogonalGroup_iff`: for a bilinear form with Gram matrix `η`
  in a basis, the linear maps preserving it are those whose matrix lies in `O(p, q)`;
  `LinearMap.toMatrix_mem_so'_iff`: the skew-adjoint ones are those whose matrix lies in `so' p q`.
* `Matrix.exp_mem_indefiniteOrthogonalGroup`: `exp X ∈ O(p, q)` for `X ∈ so' p q`.
* `Matrix.connectedComponentOfOne_le_specialIndefiniteOrthogonalGroup`: `SO₀(p, q) ≤ SO(p, q)`.
* `Matrix.exp_mem_connectedComponentOfOne`: `exp X ∈ SO₀(p, q)` for `X ∈ so' p q ℝ`.
* `Matrix.isClosed_indefiniteOrthogonalGroup`, and the instances `IsTopologicalGroup`,
  `LocallyCompactSpace`, `SecondCountableTopology` and `PseudoMetrizableSpace`.

## iii. Table of contents

- A. The indefinite orthogonal group `O(p, q)`

## iv. References

* `Mathlib.Analysis.Normed.Algebra.MatrixExponential`
* `Mathlib.LinearAlgebra.Matrix.SesquilinearForm`
* `Mathlib.Analysis.Matrix.Normed`
-/

/-!
## A. The indefinite orthogonal group `O(p, q)`
-/

@[expose] public section

open Matrix


open LieAlgebra.Orthogonal

namespace Matrix

variable (p q R : Type*) [DecidableEq p] [DecidableEq q] [Fintype p] [Fintype q] [CommRing R]

/-- The indefinite orthogonal group `O(p, q)` over `R`: the matrices `A` with `Aᵀ η A = η`,
`η = indefiniteDiagonal p q R`, i.e. the isometries of the form of signature `(p, q)`. Its group
structure inverts `A` by `η Aᵀ η`. -/
def indefiniteOrthogonalGroup : Submonoid (Matrix (p ⊕ q) (p ⊕ q) R) where
  carrier := {A | Aᵀ * indefiniteDiagonal p q R * A = indefiniteDiagonal p q R}
  mul_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq, transpose_mul] at *
    calc Bᵀ * Aᵀ * indefiniteDiagonal p q R * (A * B)
        = Bᵀ * (Aᵀ * indefiniteDiagonal p q R * A) * B := by simp only [Matrix.mul_assoc]
      _ = indefiniteDiagonal p q R := by rw [hA, hB]
  one_mem' := by simp

variable {p q R} {A : Matrix (p ⊕ q) (p ⊕ q) R}

lemma mem_indefiniteOrthogonalGroup_iff :
    A ∈ indefiniteOrthogonalGroup p q R ↔
      Aᵀ * indefiniteDiagonal p q R * A = indefiniteDiagonal p q R :=
  Iff.rfl

/-- `η Aᵀ η` is a left inverse of every `A ∈ O(p, q)`. -/
lemma indefiniteDiagonal_mul_transpose_mul_indefiniteDiagonal_mul_of_mem_indefiniteOrthogonalGroup
    (hA : A ∈ indefiniteOrthogonalGroup p q R) :
    indefiniteDiagonal p q R * Aᵀ * indefiniteDiagonal p q R * A = 1 := by
  calc indefiniteDiagonal p q R * Aᵀ * indefiniteDiagonal p q R * A
      = indefiniteDiagonal p q R * (Aᵀ * indefiniteDiagonal p q R * A) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [mem_indefiniteOrthogonalGroup_iff.1 hA, indefiniteDiagonal_mul_indefiniteDiagonal]

/-- The inverse of `A ∈ O(p, q)` is `η Aᵀ η`. -/
lemma inv_eq_of_mem_indefiniteOrthogonalGroup (hA : A ∈ indefiniteOrthogonalGroup p q R) :
    A⁻¹ = indefiniteDiagonal p q R * Aᵀ * indefiniteDiagonal p q R :=
  inv_eq_left_inv <|
    indefiniteDiagonal_mul_transpose_mul_indefiniteDiagonal_mul_of_mem_indefiniteOrthogonalGroup hA

/-- The rows of `A ∈ O(p, q)` are `η`-orthonormal as well: `A η Aᵀ = η`. -/
lemma mem_indefiniteOrthogonalGroup_iff' :
    A ∈ indefiniteOrthogonalGroup p q R ↔
      A * indefiniteDiagonal p q R * Aᵀ = indefiniteDiagonal p q R := by
  have key {A : Matrix (p ⊕ q) (p ⊕ q) R}
      (hA : Aᵀ * indefiniteDiagonal p q R * A = indefiniteDiagonal p q R) :
      A * indefiniteDiagonal p q R * Aᵀ = indefiniteDiagonal p q R := by
    have h := mul_eq_one_comm.1
      (indefiniteDiagonal_mul_transpose_mul_indefiniteDiagonal_mul_of_mem_indefiniteOrthogonalGroup
        (A := A) hA)
    calc A * indefiniteDiagonal p q R * Aᵀ
        = A * (indefiniteDiagonal p q R * Aᵀ * indefiniteDiagonal p q R) *
          indefiniteDiagonal p q R := by
          simp only [Matrix.mul_assoc, indefiniteDiagonal_mul_indefiniteDiagonal,
            Matrix.mul_one]
      _ = indefiniteDiagonal p q R := by rw [h, Matrix.one_mul]
  refine ⟨key, fun hA => ?_⟩
  exact mem_indefiniteOrthogonalGroup_iff.2 (by simpa using key (A := Aᵀ) (by simpa using hA))

/-- `O(p, q)` is the group of isometries of the form `⟪x, y⟫ = x ⬝ᵥ η y`. -/
lemma mem_indefiniteOrthogonalGroup_iff_dotProduct :
    A ∈ indefiniteOrthogonalGroup p q R ↔ ∀ x y : p ⊕ q → R,
      (A *ᵥ x) ⬝ᵥ (indefiniteDiagonal p q R *ᵥ (A *ᵥ y)) =
        x ⬝ᵥ (indefiniteDiagonal p q R *ᵥ y) := by
  have hform (x y : p ⊕ q → R) : (A *ᵥ x) ⬝ᵥ (indefiniteDiagonal p q R *ᵥ (A *ᵥ y)) =
      x ⬝ᵥ ((Aᵀ * indefiniteDiagonal p q R * A) *ᵥ y) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Aᵀ, vecMul_transpose]
  refine ⟨fun hA x y => by rw [hform, mem_indefiniteOrthogonalGroup_iff.1 hA], fun h => ?_⟩
  ext i j
  have hij := h (Pi.single i 1) (Pi.single j 1)
  rw [hform] at hij
  simpa [mulVec_single_one] using hij

/-- The columns of `A ∈ O(p, q)` are `η`-orthonormal. -/
lemma col_dotProduct_indefiniteDiagonal_mulVec_col_of_mem_indefiniteOrthogonalGroup
    (hA : A ∈ indefiniteOrthogonalGroup p q R) (i j : p ⊕ q) :
    A.col i ⬝ᵥ (indefiniteDiagonal p q R *ᵥ A.col j) = indefiniteDiagonal p q R i j := by
  simpa [mulVec_single_one] using
    mem_indefiniteOrthogonalGroup_iff_dotProduct.1 hA (Pi.single i 1) (Pi.single j 1)

@[simp]
lemma transpose_mem_indefiniteOrthogonalGroup_iff :
    Aᵀ ∈ indefiniteOrthogonalGroup p q R ↔ A ∈ indefiniteOrthogonalGroup p q R := by
  rw [mem_indefiniteOrthogonalGroup_iff, mem_indefiniteOrthogonalGroup_iff', transpose_transpose]

lemma indefiniteDiagonal_mem_indefiniteOrthogonalGroup :
    indefiniteDiagonal p q R ∈ indefiniteOrthogonalGroup p q R := by
  simp [mem_indefiniteOrthogonalGroup_iff]

@[simp]
lemma neg_mem_indefiniteOrthogonalGroup_iff :
    -A ∈ indefiniteOrthogonalGroup p q R ↔ A ∈ indefiniteOrthogonalGroup p q R := by
  simp [mem_indefiniteOrthogonalGroup_iff]

/-- `det A ^ 2 = 1` on `O(p, q)`: take determinants in `Aᵀ η A = η` and cancel `det η = ±1`. -/
lemma det_mul_self_of_mem_indefiniteOrthogonalGroup
    (hA : A ∈ indefiniteOrthogonalGroup p q R) : A.det * A.det = 1 := by
  have h := congrArg det (mem_indefiniteOrthogonalGroup_iff.1 hA)
  have hη : (indefiniteDiagonal p q R).det * (indefiniteDiagonal p q R).det = 1 := by
    rw [← det_mul, indefiniteDiagonal_mul_indefiniteDiagonal, det_one]
  rw [det_mul, det_mul, det_transpose] at h
  calc A.det * A.det
      = A.det * (indefiniteDiagonal p q R).det * A.det * (indefiniteDiagonal p q R).det := by
        linear_combination (-(A.det * A.det)) * hη
    _ = 1 := by rw [h, hη]

lemma det_eq_one_or_neg_one_of_mem_indefiniteOrthogonalGroup [NoZeroDivisors R]
    (hA : A ∈ indefiniteOrthogonalGroup p q R) : A.det = 1 ∨ A.det = -1 :=
  mul_self_eq_one_iff.1 (det_mul_self_of_mem_indefiniteOrthogonalGroup hA)

namespace IndefiniteOrthogonalGroup

instance : Inv (indefiniteOrthogonalGroup p q R) where
  inv A := ⟨indefiniteDiagonal p q R * (A : Matrix (p ⊕ q) (p ⊕ q) R)ᵀ * indefiniteDiagonal p q R,
    mul_mem (mul_mem indefiniteDiagonal_mem_indefiniteOrthogonalGroup
      (transpose_mem_indefiniteOrthogonalGroup_iff.2 A.2))
      indefiniteDiagonal_mem_indefiniteOrthogonalGroup⟩

@[simp]
lemma coe_inv (A : indefiniteOrthogonalGroup p q R) :
    ((A⁻¹ : indefiniteOrthogonalGroup p q R) : Matrix (p ⊕ q) (p ⊕ q) R) =
      indefiniteDiagonal p q R * (A : Matrix (p ⊕ q) (p ⊕ q) R)ᵀ * indefiniteDiagonal p q R :=
  rfl

instance : Group (indefiniteOrthogonalGroup p q R) where
  inv_mul_cancel A := Subtype.ext <|
    indefiniteDiagonal_mul_transpose_mul_indefiniteDiagonal_mul_of_mem_indefiniteOrthogonalGroup A.2

/-- The group inverse is the matrix inverse. -/
lemma coe_inv' (A : indefiniteOrthogonalGroup p q R) :
    ((A⁻¹ : indefiniteOrthogonalGroup p q R) : Matrix (p ⊕ q) (p ⊕ q) R) =
      (A : Matrix (p ⊕ q) (p ⊕ q) R)⁻¹ :=
  (inv_eq_of_mem_indefiniteOrthogonalGroup A.2).symm

/-- `O(p, q)` acts on `R^{p+q}` by matrix multiplication, as `Matrix.SpecialLinearGroup` does. -/
instance : DistribMulAction (indefiniteOrthogonalGroup p q R) (p ⊕ q → R) where
  smul A v := (A : Matrix (p ⊕ q) (p ⊕ q) R) *ᵥ v
  one_smul := one_mulVec
  mul_smul A B v := (mulVec_mulVec v (A : Matrix (p ⊕ q) (p ⊕ q) R) B).symm
  smul_zero _ := mulVec_zero _
  smul_add _ := mulVec_add _

lemma smul_def (A : indefiniteOrthogonalGroup p q R) (v : p ⊕ q → R) :
    A • v = (A : Matrix (p ⊕ q) (p ⊕ q) R) *ᵥ v :=
  rfl

/-- The action preserves the form `⟪x, y⟫ = x ⬝ᵥ η y`. -/
@[simp]
lemma dotProduct_indefiniteDiagonal_mulVec_smul (A : indefiniteOrthogonalGroup p q R)
    (x y : p ⊕ q → R) :
    (A • x) ⬝ᵥ (indefiniteDiagonal p q R *ᵥ (A • y)) = x ⬝ᵥ (indefiniteDiagonal p q R *ᵥ y) :=
  mem_indefiniteOrthogonalGroup_iff_dotProduct.1 A.2 x y

end IndefiniteOrthogonalGroup

variable (p q R) in
/-- The special indefinite orthogonal group `SO(p, q)`: the elements of `O(p, q)` of
determinant `1`. -/
def specialIndefiniteOrthogonalGroup : Subgroup (indefiniteOrthogonalGroup p q R) :=
  (detMonoidHom.comp (indefiniteOrthogonalGroup p q R).subtype).ker

lemma mem_specialIndefiniteOrthogonalGroup_iff {A : indefiniteOrthogonalGroup p q R} :
    A ∈ specialIndefiniteOrthogonalGroup p q R ↔ (A : Matrix (p ⊕ q) (p ⊕ q) R).det = 1 :=
  Iff.rfl

section BilinForm

variable {V : Type*} [AddCommGroup V] [Module R V] (b : Module.Basis (p ⊕ q) R V)

/-- `O(p, q)` without coordinates: if a bilinear form `B` has Gram matrix `η` in the basis
`b`, a linear map preserves `B` iff its matrix in `b` lies in `O(p, q)`, since
`toMatrix₂ b b (B.compl₁₂ f f) = (toMatrix b b f)ᵀ η (toMatrix b b f)`. -/
lemma _root_.LinearMap.toMatrix_mem_indefiniteOrthogonalGroup_iff
    {B : V →ₗ[R] V →ₗ[R] R} (hB : LinearMap.toMatrix₂ b b B = indefiniteDiagonal p q R)
    (f : V →ₗ[R] V) :
    LinearMap.toMatrix b b f ∈ indefiniteOrthogonalGroup p q R ↔
      ∀ x y, B (f x) (f y) = B x y := by
  rw [mem_indefiniteOrthogonalGroup_iff, ← hB, ← LinearMap.toMatrix₂_compl₁₂,
    (LinearMap.toMatrix₂ b b).injective.eq_iff]
  exact ⟨fun h x y => LinearMap.congr_fun₂ h x y, fun h => LinearMap.ext₂ h⟩

/-- `so' p q` without coordinates: if a bilinear form `B` has Gram matrix `η` in the basis
`b`, a linear map is skew-adjoint for `B` iff its matrix in `b` lies in `so' p q`. -/
lemma _root_.LinearMap.toMatrix_mem_so'_iff
    {B : V →ₗ[R] V →ₗ[R] R} (hB : LinearMap.toMatrix₂ b b B = indefiniteDiagonal p q R)
    (f : V →ₗ[R] V) :
    LinearMap.toMatrix b b f ∈ so' p q R ↔ LinearMap.IsSkewAdjoint B f := by
  have hB' : Matrix.toLinearMap₂ b b (indefiniteDiagonal p q R) = B := by
    rw [← hB, Matrix.toLinearMap₂_toMatrix₂]
  rw [so', mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, ← isAdjointPair_toLinearMap₂ b b, hB', Matrix.toLin_toMatrix, map_neg,
    Matrix.toLin_toMatrix]
  rfl

end BilinForm

section Exponential

variable {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]
  {X : Matrix (p ⊕ q) (p ⊕ q) 𝔸}

open NormedSpace in
/-- The exponential maps `so' p q` into `O(p, q)`: `Xᵀ = η (-X) η⁻¹` for `X ∈ so' p q`, so
`(exp X)ᵀ η exp X = η exp (-X) exp X = η`. -/
lemma exp_mem_indefiniteOrthogonalGroup (hX : X ∈ so' p q 𝔸) :
    exp X ∈ indefiniteOrthogonalGroup p q 𝔸 := by
  have hXt : Xᵀ = indefiniteDiagonal p q 𝔸 * -X * (indefiniteDiagonal p q 𝔸)⁻¹ := by
    rw [inv_indefiniteDiagonal, Matrix.mul_neg, ← mem_so'.1 hX, Matrix.mul_assoc,
      indefiniteDiagonal_mul_indefiniteDiagonal, Matrix.mul_one]
  rw [mem_indefiniteOrthogonalGroup_iff, ← exp_transpose, hXt,
    exp_conj _ _ isUnit_indefiniteDiagonal, exp_neg, inv_indefiniteDiagonal]
  have hu : IsUnit (exp X).det := (isUnit_iff_isUnit_det _).1 (isUnit_exp X)
  simp only [Matrix.mul_assoc, indefiniteDiagonal_mul_indefiniteDiagonal, nonsing_inv_mul _ hu,
    Matrix.mul_one]

end Exponential

section Topology

variable [TopologicalSpace R] [IsTopologicalRing R]

variable (p q R) in
lemma isClosed_indefiniteOrthogonalGroup [T2Space R] :
    IsClosed (indefiniteOrthogonalGroup p q R : Set (Matrix (p ⊕ q) (p ⊕ q) R)) :=
  isClosed_eq ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
    continuous_id) continuous_const

instance : IsTopologicalGroup (indefiniteOrthogonalGroup p q R) where
  continuous_inv := ((continuous_const.matrix_mul
    continuous_subtype_val.matrix_transpose).matrix_mul continuous_const).subtype_mk _

instance [T2Space R] [LocallyCompactSpace R] :
    LocallyCompactSpace (indefiniteOrthogonalGroup p q R) :=
  (isClosed_indefiniteOrthogonalGroup p q R).locallyCompactSpace

instance [SecondCountableTopology R] : SecondCountableTopology (indefiniteOrthogonalGroup p q R) :=
  inferInstanceAs <| SecondCountableTopology
    (indefiniteOrthogonalGroup p q R : Set (Matrix (p ⊕ q) (p ⊕ q) R))

instance [TopologicalSpace.PseudoMetrizableSpace R] :
    TopologicalSpace.PseudoMetrizableSpace (indefiniteOrthogonalGroup p q R) :=
  inferInstanceAs <| TopologicalSpace.PseudoMetrizableSpace
    (indefiniteOrthogonalGroup p q R : Set (Matrix (p ⊕ q) (p ⊕ q) R))

end Topology

variable (p q) in
/-- The identity component `SO₀(p, q)` of `O(p, q)` lies in `SO(p, q)`: `det` is continuous with
values in `{1, -1}`, so `{det = 1}` is clopen. -/
lemma connectedComponentOfOne_le_specialIndefiniteOrthogonalGroup :
    Subgroup.connectedComponentOfOne (indefiniteOrthogonalGroup p q ℝ) ≤
      specialIndefiniteOrthogonalGroup p q ℝ := by
  have hdet : Continuous fun A : indefiniteOrthogonalGroup p q ℝ =>
      (A : Matrix (p ⊕ q) (p ⊕ q) ℝ).det :=
    (continuous_id.matrix_det).comp continuous_subtype_val
  have hclopen : IsClopen {A : indefiniteOrthogonalGroup p q ℝ |
      (A : Matrix (p ⊕ q) (p ⊕ q) ℝ).det = 1} := by
    refine ⟨isClosed_eq hdet continuous_const, ?_⟩
    have : {A : indefiniteOrthogonalGroup p q ℝ | (A : Matrix (p ⊕ q) (p ⊕ q) ℝ).det = 1} =
        {A : indefiniteOrthogonalGroup p q ℝ | (A : Matrix (p ⊕ q) (p ⊕ q) ℝ).det ≠ -1} := by
      ext A
      rcases det_eq_one_or_neg_one_of_mem_indefiniteOrthogonalGroup A.2 with h | h <;>
        simp [h] <;> norm_num
    rw [this]
    exact isOpen_ne_fun hdet continuous_const
  exact fun A hA => hclopen.connectedComponent_subset (by simp) hA

open NormedSpace in
/-- The exponential maps `so' p q` into the identity component `SO₀(p, q)`: `t ↦ exp (t • X)`
is a continuous path in `O(p, q)` from `1` to `exp X`. -/
lemma exp_mem_connectedComponentOfOne {X : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hX : X ∈ so' p q ℝ) :
    (⟨exp X, exp_mem_indefiniteOrthogonalGroup hX⟩ : indefiniteOrthogonalGroup p q ℝ) ∈
      Subgroup.connectedComponentOfOne (indefiniteOrthogonalGroup p q ℝ) := by
  have hmem (t : ℝ) : exp (t • X) ∈ indefiniteOrthogonalGroup p q ℝ :=
    exp_mem_indefiniteOrthogonalGroup (mem_so'.2 (by
      rw [transpose_smul, Matrix.smul_mul, mem_so'.1 hX, Matrix.mul_smul, smul_neg]))
  have hcont : Continuous fun t : ℝ =>
      (⟨exp (t • X), hmem t⟩ : indefiniteOrthogonalGroup p q ℝ) := by
    refine Continuous.subtype_mk ?_ _
    open scoped Matrix.Norms.Operator in
    exact exp_continuous.comp (continuous_id.smul continuous_const)
  exact (isPreconnected_range hcont).subset_connectedComponent ⟨0, by simp⟩ ⟨1, by simp⟩

end Matrix
